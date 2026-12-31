"""Finite audit of the direct construction, not a search for rate-optimal types.
Binary dimension two. The adversary first asks one form, then chooses
between a disjoint pair and a singleton with a smaller available core.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

def value(G,word):
    # G consists of two full binary rows. Two output bits per request.
    return sum(((a & row).bit_count() % 2) << (2*j+i)
               for j,a in enumerate(word) for i,row in enumerate(G))

def one(mask):
    return [1<<i for i in range(mask.bit_length()) if mask>>i & 1]

def words(n,w):
    first = [(sum(t),) for t in combinations(one(2**n-1),w)]
    pair, last = [], []
    for a, in first:
        xs = one((2**n-1)^a)
        pair.append([(i,j) for i in xs for j in xs if i!=j])
        last.append([(i,) for i in xs[:-1]])
    return [first], pair, last

def D(W):
    return 4**len(W[0])

def literal(G,node):
    def collision(W):
        return sum(v*v for v in Counter(value(G,x) for x in W).values())
    return Q(D(node[0])*sum(map(collision,node)),len(node)*len(node[0])**2) - 1

def kernel_table(node):
    counts = Counter(tuple(i^j for i,j in zip(x,y,strict=True))
                     for W in node for x in W for y in W)
    # In characteristic two, at most two columns. Distinct nonzero
    # columns are independent. Compute rank on the full padded masks.
    return [(d,c,len(set(d)-{0})) for d,c in counts.items()]

def select(n,nodes):
    rows = range(2**n)
    weights = (2,8,8)
    def combine(data):
        return sum(w*q for w,q in zip(weights,data,strict=True))
    tables = [kernel_table(v) for v in nodes]
    def conditional(G,t):
        v = nodes[t]
        pairs = len(v)*len(v[0])**2
        return Q(D(v[0]),pairs)*sum(
            Q(c,2**((2-len(G))*rank))
            for d,c,rank in tables[t] if value(G,d)==0) - 1

    # Literal contingency tables for every complete core and every
    # first-row prefix. Verify all prefix scores, not just the selected one.
    raw = {G:tuple(literal(G,v) for v in nodes) for G in product(rows,repeat=2)}
    means = {}
    for a in rows:
        means[a] = tuple(sum(raw[a,b][i] for b in rows)/len(rows) for i in range(3))
        assert means[a] == tuple(conditional((a,),i) for i in range(3))
    assert tuple(conditional((),i) for i in range(3)) == tuple(
        sum(m[i] for m in means.values())/len(rows) for i in range(3))
    a = min(rows, key=lambda r:combine(means[r]))
    for b in rows:
        assert raw[a,b] == tuple(conditional((a,b),i) for i in range(3))
    b = min(rows, key=lambda r:combine(raw[a,r]))
    assert combine(raw[a,b]) <= combine(means[a]) <= sum(map(combine,means.values()))/len(rows)
    return (a,b),raw[a,b]

def improve(G,node,keep,score):
    # Sets below track output coverage. Reconstruct actual policies from
    # scratch afterwards using all subset sums of the common shifts.
    d = D(node[0])
    z = set(range(d))
    bases = [
        [w for i,w in enumerate(W) if keep(h,i)] for h,W in enumerate(node)]
    lost = 1-Q(sum(map(len,bases)),len(node)*len(node[0]))
    H = [z-{value(G,w) for w in W} for W in bases]
    holes = Q(sum(map(len,H)),len(node)*d)
    assert holes <= score+2*lost
    shifts = []
    c = 2
    def potential(T,c):
        return sum(min(d,c*len(A)) for A in T)
    while c<d:
        def trial(y):
            return [A & {x^y for x in A} for A in H]
        y = min(z,key=lambda i:(potential(trial(i),c*c),sum(map(len,trial(i))),i))
        T = trial(y)
        for i,A in enumerate(H):
            assert sum(len(trial(s)[i]) for s in z)==len(A)**2
        assert potential(T,c*c) <= potential(H,c)
        shifts.append(y)
        H,c = T,c*c
    good = {h for h,A in enumerate(H) if not A}
    assert 1-Q(len(good),len(H)) <= 2*holes
    policy = {}
    for h,W in enumerate(bases):
        got = set()
        for w in W:
            for sub in range(2**len(shifts)):
                y = value(G,w)
                for j,t in enumerate(shifts):
                    if sub>>j&1:
                        y ^= t
                got.add(y)
                policy[h,y] = (w,sub)
        assert got == z-H[h]
    return shifts,good,policy

def case(n,w,fixed=None):
    nodes = words(n,w)
    if fixed is None:
        G,scores = select(n,nodes)
    else:
        G = fixed
        scores = [literal(G,v) for v in nodes]
    leaf = [improve(G,nodes[i],lambda h,j:True,scores[i]) for i in (1,2)]
    safe = leaf[0][1] & leaf[1][1]
    root = improve(G,nodes[0],lambda h,i:i in safe,scores[0])
    bound = 2*scores[0]+8*(scores[1]+scores[2])
    assert int(not root[1]) <= bound
    if fixed is not None:
        assert bound < 1
    # Build a physical column layout including all shift blocks.
    cols = [(G[0]>>i&1)+2*(G[1]>>i&1) for i in range(n)]
    offsets = []
    for b,(shifts,_,_) in zip((1,2,1),(root,*leaf),strict=True):
        offsets.append(len(cols))
        cols.extend((t>>(2*j))&3 for t in shifts for j in range(b))
    def check(phase,h,y,used):
        pool,good,policy = (root,*leaf)[phase]
        assert h in good
        word,sub = policy[h,y]
        b = len(word)
        for j,row in enumerate(word):
            for i in range(len(pool)):
                if sub>>i&1:
                    row |= 1<<(offsets[phase]+b*i+j)
            assert not used&row and row.bit_count() <= (w if phase==0 else 1)+len(pool)
            used |= row
            val = 0
            for i,g in enumerate(cols):
                if row>>i&1:
                    val ^= g
            assert val == (y>>(2*j))&3
        return word,used
    calls = 0
    if root[1]:
        for y in range(4):
            z,used = check(0,0,y,0)
            h = nodes[0][0].index(z)
            for phase,d in [(1,16),(2,4)]:
                for yy in range(d):
                    check(phase,h,yy,used)
                    calls += 1
    print('n weight rows score safe/all win continuations',
          n,w,G,bound,f'{len(safe)}/{len(nodes[0][0])}',bool(root[1]),calls)
    return calls

if __name__ == '__main__':
    total = sum(case(n,w) for n in (4,5) for w in range(1,n-1))
    # Bigger fixed core with five copies each of 00, 01, 10, 11.
    # Inspect the sufficient bound directly, without matrix search.
    total += case(20,1,(0xaaaaa,0xccccc))
    print('verified adaptive continuations',total)
