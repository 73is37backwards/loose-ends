"""Independent finite tests of the telescoping Gini inequality."""
from fractions import Fraction as Q
import math
import random

rng = random.Random(261223)
exact = 0
for _ in range(5000):
    y = [Q(rng.randint(1, 150), rng.randint(1, 50))
         for _ in range(rng.randint(1, 30))]
    A = B = V = Rsum = xsum = Q(0)
    for t in y:
        A += t
        B += t*t
        R = A/B
        Vnew = Q(2, 9)*A**3/B**2
        assert R+Vnew-V <= Q(3, 2)/t
        V = Vnew
        Rsum += R
        xsum += 1/t
        assert Rsum+V <= Q(3, 2)*xsum
        exact += 1

tests = 0
for _ in range(3000):
    u = rng.uniform(.03, 5)
    v = u+rng.uniform(.02, 6)
    d = v-u
    C = math.exp((math.log1p(v)-math.log1p(u))/d)
    K = 1/((v+1)*C**u)
    y = [math.exp(rng.uniform(-3, 3)) for _ in range(rng.randint(1, 30))]
    A = B = Rsum = xsum = V = 0.
    for t in y:
        A += t**u
        B += t**v
        R = math.exp((math.log(A)-math.log(B))/d)
        Vnew = K*A*R**(u+1)
        rhs = C/t
        assert R+Vnew-V <= rhs+1e-8*max(1,rhs), (u,v,A,B,t)
        V = Vnew
        Rsum += R
        xsum += 1/t
        assert Rsum+V <= C*xsum+1e-8*max(1,C*xsum)
        tests += 1

diagonal = 0
for _ in range(1000):
    u = rng.uniform(.01, 6)
    C = math.exp(1/(u+1))
    y = [math.exp(rng.uniform(-4, 4)) for _ in range(rng.randint(1, 50))]
    S = L = Rsum = xsum = 0.
    for t in y:
        S += t**u
        L += t**u*math.log(t)
        Rsum += math.exp(-L/S)
        xsum += 1/t
        assert Rsum <= C*xsum+1e-9*max(1,C*xsum)
        diagonal += 1

# Negative control: a smaller proposed constant fails on a harmonic prefix.
# For u=1, v=2 use integer exact power sums, then sum rationally.
lower = 0.
denom = 0.
for n in range(1, 100000):
    lower += 3/(2*n+1)
    denom += 1/n
assert lower/denom > 1.4
assert lower/denom < 1.5
print("exact rational steps:", exact)
print("general floating off-diagonal steps:", tests)
print("floating diagonal prefixes:", diagonal)
print("negative control: 1.4 fails; harmonic prefix ratio", lower/denom)
