"""Exhaustive check of the finite range in Zelinsky's Conjecture 56."""
from math import gcd

N = 441
tau = [0] * (N + 1)
for d in range(1, N + 1):
    for k in range(d, N + 1, d):
        tau[k] += 1
T, A = [0], [0]
for k in range(1, N + 1):
    T.append(T[-1] + (k % tau[k] == 0))
    A.append(A[-1] + (gcd(k, tau[k]) == 1))

for n in range(4, N + 1):
    assert T[n] < A[n], n
for a, b in [(4,7), (8,11), (12,17), (18,55), (56,227), (228,441)]:
    assert T[b] < A[a]
    print(a,b,T[b],A[a])
print("Minimum gap:", min(A[n] - T[n] for n in range(4, N + 1)))
print("All 438 cases passed.")
