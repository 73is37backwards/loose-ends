# Results

[← Back to the project](README.md)

The complete index of problems in `loose-ends`. Open a problem for the precise statement, earlier work, and the scope of what was verified. **Paper**, **Lean**, and **Scripts** link directly to the available files.

## All results

| Status | Problem | Result | Files |
| :--- | :--- | :--- | :--- |
| ✅ Proved | [Bošković–Keszegh Question 4.1](problems/boskovic_keszegh_oriented_saturation) | For every fixed oriented pattern with an arc, the deficit eventually exceeds $n\lfloor\sqrt n\rfloor$ | [Paper](problems/boskovic_keszegh_oriented_saturation/paper.pdf) · [Lean](problems/boskovic_keszegh_oriented_saturation/lean) |
| ✅ Proved | [Bošković–Keszegh: edge-ordered diamond saturation](problems/edge_ordered_diamond_d0) | All four minimum/every-insertion saturation and semisaturation functions are asymptotic to n log n / log log n | [Paper](problems/edge_ordered_diamond_d0/paper.pdf) · [Lean](problems/edge_ordered_diamond_d0/lean/main.lean) |
| ✅ Proved | [Bošković–Keszegh: the six central-minimum diamonds](problems/edge_ordered_diamond_family) | Complete growth classification; three exact 2n−3 minimum-insertion counts | [Paper](problems/edge_ordered_diamond_family/paper.pdf) · [Lean](problems/edge_ordered_diamond_family/lean/main.lean) |
| ✅ Proved | [Double occurrence words of index two](problems/dow_recurrence_index) | True: the count of index-2 words is 7n³/3 − 6n² − 7n/3 + 10. Also a formula for index 3 | [Paper](problems/dow_recurrence_index/paper.pdf) · [Lean](problems/dow_recurrence_index/lean) · [Scripts](problems/dow_recurrence_index/scripts) |
| ✅ Proved | [Ivan–Jaffe: fork plus an isolated point](problems/ivan_jaffe_fork_isolate) | Exact induced saturation number $n+2$ for every $n\ge2$ | [Paper](problems/ivan_jaffe_fork_isolate/paper.pdf) · [Lean](problems/ivan_jaffe_fork_isolate/lean) |
| ✅ Proved | [Nearly-Ramsey triangles](problems/dfpp_nearly_ramsey_triangles) | Conjecture 4.1: exactly four isolated shapes and the family with a diameter | [Paper](problems/dfpp_nearly_ramsey_triangles/paper.pdf) · [Lean](problems/dfpp_nearly_ramsey_triangles/lean) · [Scripts](problems/dfpp_nearly_ramsey_triangles/scripts) |
| ✅ Proved | [O’Neill–Spiro: convex geometric matching saturation](problems/oneill_spiro_matching) | Conjecture 1: the proposed family is the unique minimum up to rotation for r ≥ 3 and n ≥ 2r⁵ | [Paper](problems/oneill_spiro_matching/paper.pdf) · [Lean](problems/oneill_spiro_matching/lean/main.lean) |
| ✅ Proved | [Recursive-line Zarankiewicz number at 14 by 4](problems/zarankiewicz_rl_14x4) | Exact value 37; stabilization starts at 15 rows | [Paper](problems/zarankiewicz_rl_14x4/paper.pdf) · [Lean](problems/zarankiewicz_rl_14x4/lean/main.lean) · [Scripts](problems/zarankiewicz_rl_14x4/scripts) |
| ✅ Proved | [Rivera's kth-roots conjecture](problems/rivera_kth_roots) | True for every k. Also proved independently by A. Curtis | [Paper](problems/rivera_kth_roots/paper.pdf) · [Lean](problems/rivera_kth_roots/lean) · [Scripts](problems/rivera_kth_roots/scripts) |
| ❌ Refuted | [Damásdi–Dong–Scheucher–Zeng: transitive path saturation](problems/ddzs_transitive_saturation) | Problem 24: strict separation from the maximum avoiding order for all path orders k, ℓ ≥ 5 | [Paper](problems/ddzs_transitive_saturation/paper.pdf) · [Lean](problems/ddzs_transitive_saturation/lean/main.lean) · [Scripts](problems/ddzs_transitive_saturation/scripts) |
| ❌ Refuted | [O’Neill–Spiro Question 1](problems/oneill_spiro_diagonal) | Neither shared-chord pattern has saturation number asymptotic to $n^2/6$ | [Paper](problems/oneill_spiro_diagonal/paper.pdf) · [Lean](problems/oneill_spiro_diagonal/lean) |
| ❌ Refuted | [O’Neill–Spiro: convex geometric S₃ saturation](problems/oneill_spiro_s3) | Conjecture 2 is false: the saturation number has linear order | [Paper](problems/oneill_spiro_s3/paper.pdf) · [Lean](problems/oneill_spiro_s3/lean/main.lean) · [Scripts](problems/oneill_spiro_s3/scripts/verify.py) |
| ❌ Refuted | [TxGraffiti Conjecture 3](problems/txgraffiti_0003) | False in every degree divisible by 3 | [Lean](problems/txgraffiti_0003/lean) · [Scripts](problems/txgraffiti_0003/scripts) |
| 📝 Paper | [Erdős #176](problems/erdos_0176) | Proportional case resolved negatively in the [Davis collection](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/paired-scales/); our quadratic Gram bounds at smaller thresholds are separate | [Paper](problems/erdos_0176/paper.pdf) · [Scripts](problems/erdos_0176/scripts) |
| 📝 Paper | [Xu–He–Lu: bipartite even-cycle saturation](problems/xu_he_lu_cycle_saturation) | Conjecture 6.2 false for all parameters; optimal linear worst-host excess and logarithmic large-host excess | [Paper](problems/xu_he_lu_cycle_saturation/paper.pdf) · [Ring](problems/xu_he_lu_cycle_saturation/ring.pdf) · [Scripts](problems/xu_he_lu_cycle_saturation/scripts) |
| 🧩 Partial | [Erdős #727](problems/erdos_0727) | The cases k = 2 and k = 3 | [Paper](problems/erdos_0727/paper.pdf) · [Lean](problems/erdos_0727/lean) · [Scripts](problems/erdos_0727/scripts) |
| 🧩 Partial | [Erdős #835](problems/erdos_0835) | Exponential gap for partial colorings (paper), signed gap and two-point reduction (Lean). First open k = 16 | [Gap](problems/erdos_0835/stability.pdf) · [Repair](problems/erdos_0835/repair.pdf) · [Symmetries](problems/erdos_0835/symmetries.pdf) · [Paper](problems/erdos_0835/paper.pdf) · [Lean](problems/erdos_0835/lean) · [Scripts](problems/erdos_0835/scripts) |

### Status key

- **✅ Proved:** the statement is true and the proof is checked in Lean.
- **❌ Refuted:** the disproof is checked in Lean.
- **📝 Paper:** a written proof with computer checks, not yet in Lean.
- **🧩 Partial:** a checked result that does not settle the whole problem.
- **🚧 In progress:** a proof sketch or unfinished write-up.

Statuses describe the result recorded here, not necessarily every version of the original problem. For attribution and verification details, see the individual problem pages.
