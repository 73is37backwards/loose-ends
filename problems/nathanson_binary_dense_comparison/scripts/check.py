#!/usr/bin/env python3
"""Independent finite diagnostics for Nathanson's binary-form fringe construction.

All arithmetic and cardinalities below are exact.  A residue-compressed bitset
represents each integer set as q congruence classes of quotient positions, so
even the deliberately large fringes used in the proof can be checked directly.
The random search is seeded and is only a way to find concrete witnesses; their
properties are subsequently checked by exact enumeration.  These checks do
not prove any universal or asymptotic assertion.
"""
from functools import lru_cache
from itertools import product
from math import gcd
from random import Random


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def residues_image(X, Y, u, v, q):
    return {(u*x+v*y) % q for x in X for y in Y}


def ends_images(L, R, u, v, neg, q):
    if neg:
        return (residues_image(L, R, u, v, q),
                residues_image(R, L, u, v, q))
    return (residues_image(L, L, u, v, q),
            residues_image(R, R, u, v, q))


def graph_witness(f, g, q, rng):
    u, v = f
    a, b = g
    slope = (-a*pow(b, -1, q)) % q
    inverse = pow(slope, -1, q)
    require((u*b-v*a) % q != 0 and (u*a-v*b) % q != 0,
            "nonproportional distinct absolute coefficients")
    for attempt in range(1, 20001):
        bits = [rng.randrange(2) for _ in range(q)]
        B = {x for x in range(1, q)
             if bits[x] and not bits[slope*x % q]
             and not bits[inverse*x % q]}
        require(0 not in residues_image(B, B, a, b, q),
                "retained graph independence")
        if len(residues_image(B, B, u, v, q)) == q:
            # Mutant: adding the loop at residue zero destroys the avoidance.
            require(0 in residues_image(B | {0}, B | {0}, a, b, q),
                    "reject zero-loop mutation")
            return B, attempt
    raise AssertionError("bounded witness search exhausted")


def opposite_sign_witness(f, fneg, q, rng):
    u, v = f
    Fq = set(range(q))
    if fneg:
        return {1}, Fq, 1
    slope = (-u*pow(v, -1, q)) % q
    for attempt in range(1, 20001):
        L = {x for x in range(q) if rng.randrange(2)}
        R = Fq - {slope*x % q for x in L}
        require(0 not in residues_image(L, R, u, v, q),
                "cross-image neglects zero")
        if (len(residues_image(L, L, u, v, q)) == q
                and len(residues_image(R, R, u, v, q)) == q):
            return L, R, attempt
    raise AssertionError("bounded opposite-sign search exhausted")


def append_interval(residue_intervals, lo, hi, allowed, q):
    if lo > hi:
        return
    for r in allowed:
        first = max(0, -(-(lo-r)//q))
        last = (hi-r)//q
        if first <= last:
            residue_intervals[r].append((first, last))


def merge_intervals(v):
    out = []
    for lo, hi in sorted(v):
        if out and lo <= out[-1][1]+1:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return tuple(out)


def reflected(blocks, N, q):
    out = [[] for _ in range(q)]
    for r, intervals in enumerate(blocks):
        rr = (N-r) % q
        kmax = (N-r)//q
        out[rr].extend((kmax-hi, kmax-lo) for lo, hi in intervals)
    return tuple(merge_intervals(v) for v in out)


@lru_cache(maxsize=None)
def weighted_interval_mask(nx, ny, u, v):
    """Bit t is one iff t=u*i+v*j, 0<=i<nx, 0<=j<ny."""
    require(nx > 0 and ny > 0 and u > 0 and v > 0, "positive step/size")
    if nx > ny:
        return weighted_interval_mask(ny, nx, v, u)
    progress = ((1 << (v*ny))-1)//((1 << v)-1)
    mask = 0
    for i in range(nx):
        mask |= progress << (u*i)
    return mask


def weighted_residue_masks(X, Y, u, v, q):
    out = [0]*q
    for r, xlists in enumerate(X):
        for s, ylists in enumerate(Y):
            base = u*r+v*s
            dest = base % q
            shift = base // q
            for xl, xh in xlists:
                for yl, yh in ylists:
                    mask = weighted_interval_mask(xh-xl+1, yh-yl+1, u, v)
                    out[dest] |= mask << (shift+u*xl+v*yl)
    return out


def interval_mask(lo, hi, r, q):
    first = max(0, -(-(lo-r)//q))
    last = (hi-r)//q
    return ((1 << (last-first+1))-1) << first if first <= last else 0


def contains_all(mask, lo, hi, q):
    return all((bits & want) == want for r,bits in enumerate(mask)
               for want in [interval_mask(lo, hi, r, q)])


def count_missing(mask, lo, hi, q):
    return sum((want & ~bits).bit_count() for r,bits in enumerate(mask)
               for want in [interval_mask(lo, hi, r, q)])


def simple_fringe(S, q, K):
    X = [[] for _ in range(q)]
    append_interval(X, 0, K, S, q)
    return tuple(merge_intervals(v) for v in X)


def check_lift(f, g, fn, gn, q, L, R):
    u, v = f
    a, b = g
    S = u+v
    require(S == a+b and gcd(u,v) == gcd(a,b) == 1, "equal normalized span")
    all_r = set(range(q))
    fimages = ends_images(L, R, u, v, fn, q)
    gimages = ends_images(L, R, a, b, gn, q)
    require(fimages == (all_r, all_r), "both good fringe spectra full")
    require(any(I != all_r for I in gimages), "bad fringe omissions")
    # These are the conservative constants of the proof.  The integer
    # fringes are deliberately enlarged until at least M bad holes exceed B0.
    D = q*(u*v+S)
    B0 = 2*(2*D+S+u*v+1)
    M = B0+D+S+1
    K = q*M-1
    C = K+1
    T = 4*u*v+3
    J = C+T+S+u*v+1
    N = 2*J+1
    require(u <= M-1 and v <= M-1 and D <= S*K, "size hypotheses")
    require(S*C+T <= S*J-u*v, "middle overlap")
    F_left = simple_fringe(L, q, K)
    F_right = simple_fringe(R, q, K)
    # Check every position of the guaranteed lift interval by exact bitsets.
    for X,Y in ((F_left,F_right),(F_right,F_left)) if fn else ((F_left,F_left),(F_right,F_right)):
        lifted = weighted_residue_masks(X,Y,u,v,q)
        require(contains_all(lifted,D,S*K-D,q), "lifted modular window")
    strips = [[] for _ in range(q)]
    append_interval(strips, C, J, all_r, q)
    strip_image = weighted_residue_masks(strips,strips,u,v,q)
    require(contains_all(strip_image,S*C+u*v,S*J-u*v,q),
            "complete-strip lift")
    # Choose the entire middle present; the two prescribed end fringes are
    # disjoint.  This is a concrete witness, not a random-event calculation.
    A = [[] for _ in range(q)]
    append_interval(A, 0, K, L, q)
    append_interval(A, C, N-C, all_r, q)
    actual_R = {(N-r)%q for r in R}
    append_interval(A, N-K, N, actual_R, q)
    A = tuple(merge_intervals(x) for x in A)
    Ar = reflected(A,N,q)
    fmask = weighted_residue_masks(A,Ar if fn else A,u,v,q)
    gmask = weighted_residue_masks(A,Ar if gn else A,a,b,q)
    # Check the "middle survives" event for this deterministic completion.
    require(contains_all(fmask,S*J-u*v,S*N-(S*J-u*v),q),
            "complete middle in normalized f-image")
    fholes = count_missing(fmask,0,S*N,q)
    gholes = count_missing(gmask,0,S*N,q)
    require(fholes <= B0, "good holes bound")
    require(gholes >= M, "bad holes lower bound")
    # The omitted residue in the appropriate end remains absent for all
    # t<=K in that end.  Check those M slots explicitly via residue masks.
    for end, img in enumerate(gimages):
        if img == all_r:
            continue
        z = min(all_r-img)
        if end == 0:
            omitted = interval_mask(0,K,z,q)
            require((gmask[z] & omitted) == 0, "actual lower missing residue")
            require(omitted.bit_count() == M, "M lower omissions")
        else:
            rz = (S*N-z)%q
            omitted = interval_mask(S*N-K,S*N,rz,q)
            require((gmask[rz] & omitted) == 0, "actual upper missing residue")
            require(omitted.bit_count() == M, "M upper omissions")
    require(sum(x.bit_count() for x in fmask) == S*N+1-fholes,
            "f normalized mask cardinality")
    require(sum(x.bit_count() for x in gmask) == S*N+1-gholes,
            "g normalized mask cardinality")
    require(fholes < gholes, "strict desired comparison")
    return K,N,fholes,gholes


def check_small_signed():
    count = 0
    forms = [(1,1),(2,1),(3,2),(4,1),(5,2)]
    for N in range(8):
        for mask in range(1 << (N+1)):
            A = {x for x in range(N+1) if (mask >> x) & 1}
            for (u,v),neg in product(forms,(False,True)):
                literal = {u*x+(-v if neg else v)*y for x in A for y in A}
                second = {N-y for y in A} if neg else A
                normalized = {u*x+v*y for x in A for y in second}
                require(normalized == {t+(v*N if neg else 0) for t in literal},
                        "exact literal-to-normalized shift")
                count += 1
    return count


if __name__ == "__main__":
    rng = Random(20261222)
    q = 31
    pairs = [((4,1),(3,2)),((6,1),(5,2)),((6,1),(4,3)),
             ((5,2),(4,3)),((7,1),(5,3))]
    cases = 0
    largest_K = largest_N = 0
    totals = [0,0]
    for f,g in pairs:
        for F,G in ((f,g),(g,f)):
            B,attempt = graph_witness(F,G,q,rng)
            print(f"q={q}, F={F}, G={G}: B={len(B)}, attempts={attempt}")
            for fn,gn in product((False,True),repeat=2):
                K,N,fh,gh = check_lift(F,G,fn,gn,q,B,B)
                largest_K=max(largest_K,K)
                largest_N=max(largest_N,N)
                totals[0]+=fh;totals[1]+=gh
                cases+=1
    opposite = 0
    for F in ((1,1),(2,1),(3,2),(5,2)):
        for fn in (False,True):
            L,R,attempt = opposite_sign_witness(F,fn,q,rng)
            K,N,fh,gh=check_lift(F,F,fn,not fn,q,L,R)
            largest_K=max(largest_K,K)
            largest_N=max(largest_N,N)
            totals[0]+=fh;totals[1]+=gh
            opposite+=1
            print(f"opposite signs {F}, fneg={fn}: |L|={len(L)}, |R|={len(R)}, attempts={attempt}, holes={fh}/{gh}")
    print(f"Exact lifted comparisons: {cases} distinct-magnitude/sign cases + {opposite} opposite-sign cases")
    print(f"Largest K={largest_K}, N={largest_N}; aggregate good/bad holes={totals[0]}/{totals[1]}")
    print(f"Exact signed-to-normalized checks: {check_small_signed()}")
    print("All checks passed (finite diagnostic, not asymptotic verification).")
