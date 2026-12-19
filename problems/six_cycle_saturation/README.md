# The exact saturation number of the six-cycle

**Status: open.** No exact formula is claimed. This is ordinary graph saturation with host \(K_n\), not [partite saturation](../xu_he_lu_cycle_saturation).

For a positive integer \(n\), determine the minimum number \(\operatorname{sat}(n,C_6)\) of edges of a simple graph \(G\) on \(n\) vertices such that \(G\) has no six-cycle, but adding any missing edge creates one. Cycles need not be induced. For \(n\ge 2\) every such graph is connected: an edge joining two components lies in no cycle. Equivalently, adjacent vertices admit no simple five-edge path between them and every nonadjacent pair does.

## Published and independent work

- Yongxin Lan, Yongtang Shi, Yiqiao Wang and Junxue Zhang, [*The saturation number of \(C_6\)*](https://doi.org/10.1016/j.disc.2025.114504), Discrete Mathematics 348 (2025), 114504; [arXiv:2108.03910v3](https://arxiv.org/abs/2108.03910v3). For \(n\ge9\), their lower bound is \(\lceil 4n/3-2\rceil\). For \(n=3t,3t+1,3t+2\), their constructions have \(4t,4t+1,4t+3\) edges, respectively. Thus two, one and two edge counts, respectively, may improve their upper candidate. The exceptional value at 11 is in the next reference.
- Alexander Richard Towell, [*Finding Every Smallest C6-Saturated Graph*](https://metafunctor.com/post/finding-every-smallest-c6-saturated-graph/), October 2026, links the archived enumeration and reports the exact values 14, 16, 17, 19, 20 at orders 11 through 15. The order-11 minimum is smaller than the general construction; its isomorphism class is [House of Graphs 58088](https://houseofgraphs.org/graphs/58088). These finite results are not new here.
- Initial priority screen, 19 December 2026: searched the exact problem name, variants, journal identifier and interval, including preprint and research repository searches. No exact general solution surfaced. This is not a claim of exhaustive coverage or of priority for the local lemmas below.

## First structural reduction

See [Long degree-two paths](long_threads.md) for a proof that we can reduce any saturated graph to at most 142 proper four-edge threads while preserving \(3e-4n\), residue modulo three and saturation. There are also at most two proper five-edge threads and at most one proper six-edge thread. The number of shorter threads is not bounded by this argument. The principal next step is to bound the defect of the remaining core, not to repeat the published census.

## Reproduction

[The filter](scripts/filter.cpp) takes graph6 graphs on 1–62 vertices without a size-extension prefix. It searches simple five-edge paths for each root, rejects a graph if any such path closes to a six-cycle, and requires such a path for every missing edge. With nauty [geng](https://pallini.di.uniroma1.it/):

    c++ -std=c++17 -O3 -o /tmp/c6-filter scripts/filter.cpp
    geng -c 11 10:15 | /tmp/c6-filter

Columns are order, size, number inspected, number accepted, and one representative if accepted. This run reproduces Towell's unique 14-edge minimum. The run is a cross-check, not a proof of new values. The finite reasoning and the hand proof do not depend on Lean, and no Lean formalization is claimed. [An independent control](scripts/check_witness.py) verifies the witness, its pumpability condition, and deliberately invalid variants.
