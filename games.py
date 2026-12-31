"""Complete small binary games. No entropy estimate is used to prune layouts."""
from itertools import combinations_with_replacement as multisets
from functools import cache

def layouts(k,n):
    # A generator in systematic form is [I_k | A]. Each row of A is
    # nonzero or the corresponding basis element cannot be served twice.
    # Order rows (permute information coordinates and basis columns).
    r = n-k
    for rows in multisets(range(1,1<<r), k):
        # In the parity check [A^T | I_r], choose basis columns greedily
        # by greatest multiplicity outside the current span. For each i,
        # the outside columns are exactly the masks >= 2^i.
        f = [0]*(1<<r)
        for a in rows:
            f[a] += 1
        for j in range(r):
            f[1<<j] += 1
        if any(f[1<<j] < max(f[1<<j:]) for j in range(r)):
            continue
        yield tuple(1<<i for i in range(k)) + tuple(
            sum((a>>j & 1)<<i for i,a in enumerate(rows)) for j in range(r))

def all_xor(G):
    values = [0]
    for g in G:
        values.extend([v^g for v in values])
    return values

def submasks(S):
    u = S
    while True:
        yield u
        if not u:
            return
        u = (u-1)&S

def pair(k,G):
    """Union of spans for advance lists, a spanning complement for online."""
    out = all_xor(G)
    n = len(G)
    V = 1<<k
    full = len(out)-1
    all_targets = (1<<V)-1
    supports = [[] for _ in range(V)]
    for mask,y in enumerate(out):
        supports[y].append(mask)
    online = True
    for masks in reversed(supports):
        hit = 0
        win = False
        for mask in masks:
            residual = full ^ mask
            if residual.bit_count() >= k:
                # row reduction of the residual
                pivots = [0]*k
                for i,g in enumerate(G):
                    if residual>>i & 1:
                        while g:
                            j = g.bit_length()-1
                            if pivots[j]:
                                g ^= pivots[j]
                            else:
                                pivots[j] = g
                                break
                if all(pivots):
                    win = True
                    break
            for sub in submasks(residual):
                hit |= 1<<out[sub]
        if not win:
            online = False
            if hit != all_targets:
                return False,False
    return True,online

# Node = tuple of absolute budgets and tuple of children. Branches
# are tested on the very same residual mask for a proposed current word.
def game(k,G,node):
    n = len(G)
    out = all_xor(G)
    @cache
    def solve(S,v):
        caps,children = v
        def replies(i,left):
            if i == len(caps):
                if all(solve(left,w) for w in children):
                    yield ()
                return
            for a in submasks(left):
                if a.bit_count() <= caps[i]:
                    for t in replies(i+1,left^a):
                        yield (out[a],)+t
        return len(set(replies(0,S))) == (1<<(k*len(caps)))
    return solve((1<<n)-1,node)

def path(*sizes):
    tail = ()
    for b in reversed(sizes):
        v = ((100,)*b,tail)
        tail = (v,)
    return v

def minimum(k,v):
    for n in range(k+1,4*k+1):
        for G in layouts(k,n):
            if game(k,G,v):
                return n,G
    raise ValueError('search limit')

def pair_min(k):
    first = seq = None
    for n in range(k+1,k+(k+1)//2+1):
        seen = 0
        for G in layouts(k,n):
            seen += 1
            a,b = pair(k,G)
            if k <= 4:
                assert a == game(k,G,path(2))
                assert b == game(k,G,path(1,1))
            if a and first is None:
                first = n,G
            if b:
                seq = n,G
                break
        print('k n tested',k,n,seen)
        if seq:
            break
    assert first and seq
    print('k advance sequential',k,first,seq)

if __name__ == '__main__':
    for k in range(1,9):
        pair_min(k)
    for k in (2,3):
        for p in [(3,),(1,2),(2,1),(1,1,1)]:
            print('k path optimum',k,p,minimum(k,path(*p)))
        v = ((100,), (path(1,1), ((2,2),())))
        print('k branching 1 then online pair or capped pair', k,minimum(k,v))
    # Check shortest-tie obstruction.
    G = (2,2,3,4,5)
    assert game(3,G,path(1,1))
    assert 1 not in G and 2^3 == 4^5 == 1
    assert len(set(all_xor((2,4,5)))) == 8 and 4 not in all_xor((2,2,3))
    print('shortest tie verified')
