"""Enclose C by rational mass tests. Python 3.12, standard library only.
Decimal.ln is correctly rounded to nearest. All subsequent bounds use Fraction.
The calculation is in cells per input symbol, never normalized per request.
"""
from decimal import Decimal, localcontext
from functools import cache
from fractions import Fraction as F
from math import gcd

GRID = 10**14

@cache
def log_box(n):
    assert isinstance(n, int) and n > 0
    if n == 1:
        return F(0), F(0)
    with localcontext() as c:
        c.prec = 55
        x = Decimal(n).ln()
        return F(x.next_minus()), F(x.next_plus())

def sign(terms):
    # Sign of sum a log x with rational a and positive rational x.
    coeff = {}
    for a, x in terms:
        if not a:
            continue
        assert x > 0
        for n, v in ((x.numerator, a), (x.denominator, -a)):
            coeff[n] = coeff.get(n, 0) + v
    lo = hi = F(0)
    for n, a in coeff.items():
        u,v = log_box(n)
        lo += a * (u if a >= 0 else v)
        hi += a * (v if a >= 0 else u)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    if lo == hi == 0:
        return 0
    # Detect exact equality by splitting shared factors (e.g. 9 and 3).
    while True:
        bases = [n for n,a in coeff.items() if n > 1 and a]
        if not bases:
            return 0
        pair = next(((n,m) for n in bases for m in bases
                     if n > m and gcd(n,m) > 1), None)
        if pair is None:
            raise ArithmeticError('undecided sign')
        n,m = pair
        d = gcd(n,m)
        weight = coeff.pop(n)
        for f in (d,n//d):
            coeff[f] = coeff.get(f,0) + weight

def stage(q, b, reserve, allowance=None):
    # Unnormalised mass t is the total number of occupied cells per source
    # symbol. Maximize entropy on the truncated interval for this m.
    D = b*(q-1)
    def enough(i):
        m = F(i, GRID)
        if m <= reserve:
            return False
        t0 = m*D/(1+D)
        t = min(t0, m-reserve)
        if allowance is not None:
            t = min(t, b*allowance)
        if t == t0:
            return sign([(m, 1+D), (-b, q)]) >= 0
        return sign([(m,m), (t-m,m-t), (-t,t/D), (-b,q)]) >= 0
    lo = int(reserve*GRID)
    hi = lo + GRID
    while not enough(hi):
        hi = 2*hi-lo
    while hi-lo > 1:
        mid = (hi+lo)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return F(lo, GRID), F(hi, GRID)

def cost(q, path, C=None, caps=None):
    # At a fixed global C we may compute a requirement > C (a rejection).
    lo = hi = F(0)
    if caps is None:
        caps = (None,)*len(path)
    for b,rho in reversed(list(zip(path,caps,strict=True))):
        a = C*rho if rho is not None else None
        new_lo = stage(q,b,lo,a)
        new_hi = stage(q,b,hi,a) if hi != lo else new_lo
        lo,hi = new_lo[0], new_hi[1]
    return lo,hi

def capped_pair(seq):
    path = (1,1) if seq else (2,)
    caps = (F(1,8),)*len(path)
    left,right = F(1),F(3)
    for _ in range(31):
        mid = (left+right)/2
        l,h = cost(2,path,mid,caps)
        if h < mid:
            right = mid
        elif l > mid:
            left = mid
        else:
            break
    assert cost(2,path,left,caps)[0] > left
    assert cost(2,path,right,caps)[1] < right
    print('binary cap 1/8', path, left,right, 'approx',float(left),float(right))

def show(pair):
    return ' '.join(f'{int(x)}.{int(x*GRID)%GRID:014d}' for x in pair)

if __name__ == '__main__':
    paths = ((2,), (1,1), (3,), (1,2), (2,1), (1,1,1), (4,), (2,2))
    print('q path lower upper')
    for q in (2,3,4,5,27,256):
        vals = {p:cost(q,p) for p in paths}
        for p in (paths if q in (2,3) else paths[:2]):
            print(q,p,show(vals[p]))
        for p in paths:
            for i,b in enumerate(p):
                for a in range(1,b):
                    p2 = p[:i]+(a,b-a)+p[i+1:]
                    if p2 in vals:
                        assert vals[p][1] < vals[p2][0]
        if q == 2:
            l,h = vals[(2,)]
            a,b = vals[(1,1)]
            print('binary gap',show((a-h,b-l)))
    # Independent check of a binding cap on both requests.
    capped_pair(False)
    capped_pair(True)
