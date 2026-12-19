# Bipartite even-cycle saturation (Xu–He–Lu, Conjecture 6.2)

Source: Yiduo Xu, Zhen He and Mei Lu, [*Partite saturation number of cycles*](https://doi.org/10.1016/j.disc.2025.114802), Discrete Mathematics 349 (2026), 114802; [preprint](https://arxiv.org/abs/2410.11194), 2024.

A spanning subgraph of $K_{m,n}$ is $C_{2\ell}$-saturated if it contains no $2\ell$-cycle, but adding any missing cross-edge creates one. The conjecture asserts that the minimum edge count is $m+n+\ell^2-3\ell+1$ for every $\ell\ge4$ and $m,n\ge\ell+2$.

**Status: disproved on paper (📝).** [Analytic proof](paper.pdf), internally audited and supported by reproducible checks. Not externally refereed or formalized in Lean. This refutes the proposed formula, not the general problem of determining the exact saturation number.

## Results

- The conjectured equality is false for **every** admissible triple. A two-block family gives $\operatorname{sat}(K_{m,n},C_{2\ell})\le m+n+\ell^2-2\ell-\lfloor\ell^2/4\rfloor$.
- The flower-snark construction gives $\operatorname{sat}(K_{m,n},C_{2\ell})\le m+n+\frac32\ell+25$ for $\ell\ge40$. The additive term has optimal **linear order uniformly over hosts**: at $m=n=\ell+2$, it is at least $(2\ell-4)/23$ for $\ell\ge7$.
- For each fixed $\ell$, $\operatorname{sat}(K_{m,n},C_{2\ell})=m+n+c_\ell$ for $m,n$ beyond an explicit threshold of order $\ell^2$. The proof reduces the eventual constant to one finite host. The manuscript also gives a logarithmic additive lower bound for all hosts.
- The [companion ring construction](ring.pdf) gives $\operatorname{sat}(K_{m,n},C_{2\ell})=m+n+\Theta(\log\ell)$ uniformly for $m,n\ge4\ell$. This determines the order of the eventual constant $c_\ell$, without claiming its leading constant.

## Proof sketch

1. The two-block core is not Hamiltonian because one balanced block has no usable exit in a Hamilton cycle. Each missing edge provides the spanning path or the slightly shorter path needed for the appropriate leaves.
2. In the linear construction, each vertex of a flower snark is replaced by a complete bipartite cell with two terminals. A cycle of the forbidden length would project to a Hamilton cycle of the snark. The snark's Hamilton paths and vertex-deletion Hamilton cycles instead supply a path for every missing edge. No greedy completion is needed.
3. Saturation bounds the lengths of degree-two chains in the 2-core. In a nearly balanced host the small number of vertices a witnessing path can omit forces linearly many core edges above the connected-graph baseline. For fixed $\ell$ and large hosts, the bounded core forces leaves in both parts; deleting or cloning them gives stabilization.

## Lean

No Lean formalization is claimed. The three Python checkers supplement the general proofs; the finite test cases are not used in the theorem.

## Scripts

| Script | What it checks | Result |
|---|---|---|
| [verify.py](scripts/verify.py) | Exhaustive path tests for the elementary constructions in 33 small hosts; --wrong mutates the edge set | [2,085 missing pairs covered; no forbidden cycle](scripts/verification.txt). Both edge mutations rejected |
| [verify_linear.py](scripts/verify_linear.py) | Every prescribed missing-edge path at $\ell=40,55,56$; Hamilton data on the two flower snarks used | [8,209 witnesses passed](scripts/verification-linear.txt). Nonexistence of a forbidden cycle in the large hosts is proved in the manuscript, not by exhaustive search |
| [verify_ring.py](scripts/verify_ring.py) | Local path enumeration and length DP for all missing pairs in four large-host cases | [24,934,939 missing pairs covered](scripts/verification-ring.txt), counting interchangeable leaves with their multiplicities |

Run the scripts with regular Python 3 (do not use -O); they use the standard library. Run LaTeX twice to build the [main source](paper.tex) and [companion source](ring.tex).

## Prior and independent work

Xu, He and Lu posed Conjecture 6.2 in 2024 and published it in 2026. Their paper credits Dudek and Wojda for the earlier question on even cycles. The two-block core is the known Moon–Moser extremal graph $H_{a,b}$ as described by [Ferrara, Jacobson and Powell](https://doi.org/10.1016/j.disc.2011.08.029). The flower-snark argument uses the Hamilton properties in [Clark–Entringer](https://doi.org/10.1007/BF02023582) and Fiorini (see [Steffen, Theorem 2.2](https://dml.cz/handle/10338.dmlcz/136800)). This is saturation in a **bipartite host**, not ordinary cycle saturation.

Searches on 13 December 2026 by paper title, DOI, arXiv identifier, conjecture number and the bipartite saturation formulation found the original article and [MathDB entry](https://mathdb.com/p/365312/complete-bipartite-even-cycle-partite-saturation-conjecture), but no earlier resolution in the indexed literature and research repositories checked. This is not an absolute priority claim. GPT-6.3 Astra agents assisted with the discoveries, proof writing, audit and checks.
