"""Independent exact integer bounds on the convergent mean series."""
from math import gcd


def bounds(Q, T, D):
    lower = upper = 0
    for q in range(2, Q + 1):
        phi = sum(gcd(q, r) == 1 for r in range(q))
        num = D * phi
        for t in range(1, T + 1):
            den = q*q*(q*t)*(q*t+1)
            lower += num // den
            upper += (num+den-1) // den
        # 1/(T+1) <= sum_{t>T} [t(t+1/q)]^{-1} <= 1/T.
        lower += num // (q**4*(T+1))
        den = q**4*T
        upper += (num+den-1) // den
    # Sum over q>Q is at most 2 sum q^{-3} <= Q^{-2}.
    upper += (D+Q*Q-1) // (Q*Q)
    return lower, upper

for Q, T, D in [(400, 200, 10**12), (1000, 1000, 10**15)]:
    L,U = bounds(Q,T,D)
    print(Q,T,D,L,U)
    assert U*100000 < 14387*D
    if Q == 400:
        assert U == 143868736128
print('PASS')
