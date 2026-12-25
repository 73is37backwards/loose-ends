"""Exact minimum full families for the S3 rule with a SAT solver.

python3 site/tests/minima_sat.py N K [cadical|kissat]
Asks for a full family of at most K triangles on N points. Expected: "12 24" is SAT, "12 23" is UNSAT.
"""
import shutil, subprocess, sys
from itertools import combinations

def clash(s, t):
    c = set(s) & set(t)
    if len(c) != 1: return False
    a, b = (x for x in s if x not in c); p, q = (x for x in t if x not in c)
    return (a < p < b) != (a < q < b)

def ask(n, k, solver):
    T = list(combinations(range(n), 3)); m = len(T)
    N = [[j for j in range(m) if clash(T[i], T[j])] for i in range(m)]
    cl = [[-i - 1, -j - 1] for i in range(m) for j in N[i] if j < i] + [[i + 1] + [j + 1 for j in N[i]] for i in range(m)]
    v, prev = m, None                                   # sequential counter: at most k
    for i in range(m):
        cur = [v + 1 + j for j in range(k + 1)]; v += k + 1; cl.append([-i - 1, cur[0]])
        if prev:
            for j in range(k + 1):
                cl.append([-prev[j], cur[j]])
                if j: cl.append([-i - 1, -prev[j - 1], cur[j]])
        cl.append([-cur[k]]); prev = cur
    cnf = f"p cnf {v} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
    r = subprocess.run([solver, "-q"], input=cnf, text=True, capture_output=True)
    if r.returncode == 20: return None
    assert r.returncode == 10, r.stderr
    on = {int(x) for l in r.stdout.splitlines() if l[:1] == "v" for x in l.split()[1:]}
    F = {i for i in range(m) if i + 1 in on}
    assert len(F) <= k and all((i in F) != any(j in F for j in N[i]) for i in range(m))
    return [T[i] for i in sorted(F)]

if __name__ == "__main__":
    n, k = int(sys.argv[1]), int(sys.argv[2]); solver = sys.argv[3] if len(sys.argv) > 3 else "cadical"
    if not shutil.which(solver): sys.exit(f"{solver} is not installed")
    F = ask(n, k, solver); print("UNSAT" if F is None else f"SAT {len(F)} {F}")
