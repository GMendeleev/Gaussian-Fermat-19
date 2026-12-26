"""Exact finite checks, Python 3.9+, no dependencies. Run with assertions on."""
from math import gcd,isqrt,comb
from fractions import Fraction
if not __debug__: raise SystemExit("Remove -O; assertions are required")
p,q=19,1217
for n in [p,q]:
    assert all(n%d for d in range(2,isqrt(n)+1))
H={pow(x,p,q) for x in range(1,q)}
assert H=={x for x in range(1,q) if pow(x,64,q)==1}
assert len(H)==64 and not any((1+x)%q in H for x in H)
assert pow(19,64,q)==76 and 19 not in H
print("H size 64, consecutive pairs 0, 19^64 mod 1217 = 76")
B=[Fraction(1)]
for r in range(1,17):B.append(-sum(comb(r+1,j)*B[j] for j in range(r))/(r+1))
print("Even Bernoulli numbers:",*[str(b) for b in B[2::2]])
assert all(b.numerator%19 for b in B[2::2])
J=[j for j in range(1,38) if gcd(76,j)==1][:-1]
assert len(J)==17 and len({pow(4,k,q) for k in range(76)})==76 and pow(4,76,q)==1
D={pow(4,4*j,q):j for j in range(19)}
def entry(a,b):
    u=(2-pow(4,a*b,q)-pow(4,-a*b,q))%q
    return D[pow(u,64,q)]
A=[[entry(a,b) for a in J] for b in J]
def inverse(M):
    n=len(M)
    T=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    d=1
    for i in range(n):
        k=next(k for k in range(i,n) if T[k][i])
        if i!=k:
            T[i],T[k]=T[k],T[i]; d=-d
        t=T[i][i];d=d*t%p
        T[i]=[x*pow(t,-1,p)%p for x in T[i]]
        for j in range(n):
            if i!=j:T[j]=[(x-T[j][i]*y)%p for x,y in zip(T[j],T[i])]
    return d,[r[n:] for r in T]
det,C=inverse(A)
assert det==17
assert all(sum(x*y for x,y in zip(r,c))%19==(i==j)
           for i,r in enumerate(A) for j,c in enumerate(zip(*C)))
print("J =",J)
print("Determinant mod 19 =",det,"; all 289 inverse entries checked")
