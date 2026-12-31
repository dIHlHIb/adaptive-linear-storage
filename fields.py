"""Check small nonbinary games and every rank-one map up to scaling
for the shared-menu examples. No floating-point operations."""
from itertools import combinations_with_replacement, product
from collections import Counter
from math import prod

def field(p,red):
    # Coefficients in increasing degree, X^degree = sum red[i]*X^i.
    n = len(red)
    q = p**n
    def digits(x):
        return tuple((x//p**i)%p for i in range(n))
    def val(c):
        return sum((x%p)*p**i for i,x in enumerate(c))
    def times(a,b):
        c = [0]*(2*n-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        for i in range(n-2,-1,-1):
            for j,u in enumerate(red):
                c[i+j] += c[i+n]*u
        return val(c[:n])
    X = list(map(digits,range(q)))
    add = [[val(x+y for x,y in zip(a,b)) for b in X] for a in X]
    mul = [[times(a,b) for b in X] for a in X]
    assert all(set(row)==set(range(q)) for row in mul[1:])
    return add,mul

def menu(p,red):
    add,mul = field(p,red)
    q = len(add)
    # Unnormalized integer counts.
    weights = Counter({(a,a):1 for a in range(q)})
    weights[1,0] = weights[0,1] = q
    m = 3
    if q == 16:
        weights[0,0] += q
        m = 4
    L = sum(weights.values())
    def check(f,s):
        counts = Counter()
        for z,w in weights.items():
            counts[f(*z)] += w
        # m H_q(counts/L) >= s after clearing denominators and exponentiating
        a = L**(L*m)
        b = q**(s*L) * prod(v**(m*v) for v in counts.values())
        assert a >= b
        return len(counts),a==b
    full = check(lambda x,y:(x,y),2)
    ranks = Counter(check(lambda x,y:add[mul[i][x]][mul[j][y]],1)
                    for i,j in [(1,a) for a in range(q)]+[(0,1)])
    assert min(r for r,eq in ranks)**m == q
    if q == 16:
        assert weights[0,0]*m >= L
    print('q C full(support,tight) rank1(support,tight):number',
          q,m,full,dict(ranks))

def games(p,red,k):
    add,mul = field(p,red)
    q = len(add)
    V = list(product(range(q),repeat=k))
    zero = (0,)*k
    basis = [tuple(int(i==j) for i in range(k)) for j in range(k)]
    # Normalize every extra column to leading one, and permute extras.
    points = [v for v in V if v!=zero and next(x for x in v if x)==1]
    lines = {v: [tuple(mul[t][x] for x in v) for t in range(q)] for v in points}
    whole = (1<<len(V))-1
    bit = {v:1<<i for i,v in enumerate(V)}
    def pair(G):
        spans = [{zero}]
        for g in G:
            extra = []
            for S in spans:
                extra.append({tuple(add[i][j] for i,j in zip(x,y))
                              for x in S for y in lines[g]})
            spans.extend(extra)
        flags = [sum(bit[v] for v in S) for S in spans]
        second = dict.fromkeys(V,0)
        online = set()
        for i,S in enumerate(spans):
            # Complement. All unused cells may be assigned to either side.
            right = flags[-1-i]
            if right == whole:
                online.update(S)
            for x in S:
                second[x] |= right
        return all(t==whole for t in second.values()),len(online)==len(V)
    joint = None
    tested = 0
    # Always possible at 2k by separate bases. No zero column is needed
    # for an uncapped optimum.
    for n in range(k,2*k):
        for extra in combinations_with_replacement(points,n-k):
            tested += 1
            a,b = pair(basis+list(extra))
            assert a or not b
            if a and joint is None:
                joint = n
            if b:
                return q,k,joint,n,tested
    assert pair(basis*2)==(True,True)
    return q,k,joint or 2*k,2*k,tested

if __name__ == '__main__':
    menu(2,(1,1,0,0))
    menu(3,(2,1,0))
    print('q k joint sequential shorter-layout tests')
    for p,red in [(2,(0,)),(3,(0,)),(2,(1,1))]:
        for k in (2,3):
            print(*games(p,red,k))
