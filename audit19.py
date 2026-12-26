"""Alternative finite checks with SymPy. Run with assertions enabled."""
import sympy as s
if not __debug__: raise SystemExit("Assertions required")
q=1217
X=s.Symbol('X')
assert s.isprime(q) and s.n_order(4,q)==76
f=s.Poly(X**64-1,X,modulus=q)
assert f.gcd(s.Poly((X+1)**64-1,X,modulus=q)).degree()==0
assert f.eval(19)==75
assert all(s.bernoulli(k).p%19 for k in range(2,18,2))
# Evaluate 2-z^a-z^-a with the trace recurrence in z+z^-1.
def row(b):
    y=(4**b+4**(76-b))%q
    c=[2,y]
    for k in range(2,36): c.append((y*c[-1]-c[-2])%q)
    return [s.discrete_log(q,pow(2-c[a],64,q),256,order=19,prime_order=True)
            if pow(2-c[a],64,q)!=1 else 0 for a in range(1,36,2) if a!=19]
D=s.Matrix([row(b) for b in range(1,36,2) if b!=19]).det(method='bareiss')
assert D%19==17
print("SymPy",s.__version__,"polynomial gcd = 1; f(19) = 75; Bernoulli checks passed")
print("Exact determinant of least nonnegative representatives =",D,"residue =",D%19)
