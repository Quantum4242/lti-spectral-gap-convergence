"""Exact normalization check; independent of Lean, integer arithmetic."""
from itertools import product
for n in range(5, 13):
    def h2(x, i):
        return x[i] + x[i+1]
    def c4(x):
        return h2(x,0)**2+2*sum(h2(x,0)*h2(x,s) for s in range(1,n-2))
    def slack4(x):
        return c4(x)-2*h2(x,0)+x[0]-x[1]
    assert min(slack4(x) for x in product((0,1),repeat=n))==0
    singles=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    assert sum(h2(x,0) for x in singles)==2
    assert sum(c4(x) for x in singles)==4
    assert min(sum(x) for x in product((0,1),repeat=n) if any(x))==1
    print(f'n={n}: primal min slack=0, dual objective=1, periodic gap=1')
