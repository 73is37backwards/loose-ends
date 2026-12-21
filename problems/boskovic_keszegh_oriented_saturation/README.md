# Bošković–Keszegh Question 4.1: a universal upper bound for oriented saturation

[Vladimir Bošković and Balázs Keszegh, *Saturation and semisaturation of oriented graphs*](https://arxiv.org/abs/2610.18600v1), 13 October 2026, [Question 4.1](https://arxiv.org/html/2610.18600v1#S4).

**Status:** Proved and checked in Lean 4.

## Statement and results

An oriented graph has no loops or oppositely directed arcs on the same pair. A host is $F$-saturated if it contains no (not necessarily induced) copy of $F$, and adding either legal direction on any unoccupied pair creates one. Let $\operatorname{sat}_{\rightarrow}(n,F)$ be the minimum number of arcs in an $n$-vertex $F$-saturated host.

For every fixed forbidden oriented graph $F$ with $h$ vertices and at least one arc, there is a threshold $N(F)$ such that for every $n\ge N(F)$,

$$\operatorname{sat}_{\rightarrow}(n,F)+
  \left\lfloor\frac{n}{20(h+1)}\right\rfloor^2
  < \binom n2.$$

In particular, for each fixed $F$ and sufficiently large $n$,

$$\operatorname{sat}_{\rightarrow}(n,F)+n\lfloor\sqrt n\rfloor
  < \binom n2.$$

The first saving is quadratic with a coefficient depending on $h$. In the second inequality the saving depends only on $n$, while its threshold can still depend on $F$. No optimality or common threshold is claimed. Without an arc in $F$, there is no $F$-free host on $n\ge h$ vertices.

## Proof sketch

1. Measure the minimum batch size needed to assemble $F$ by starting from one vertex and adding groups that have only one possible neighbor among the old vertices.
2. Sample a table of short, tournament-labelled rows. Every choice of large lists for the positions, with any fixed label, has many injective hits. The expected number of small certificates for a forbidden row-vertex incidence pattern is bounded independently of $n$. Deleting one row per occurring certificate preserves a hit in every choice of lists.
3. Put the indicated arcs on each surviving row. Two rows share at most one vertex, so their orientations do not conflict. A copy of $F$ would trace out bags that can be peeled in order: each removed bag shares at most one vertex with the union of the other bags. Reversing this order would assemble $F$ in smaller batches than its defining minimum, a contradiction.
4. In any extension with too few missing pairs, repeatedly prune vertices of low in- or outdegree. At most a bounded multiple of the degree cutoff is removed per round. Place the initial vertex in the deepest surviving set and assemble $F$ outward. The large lists of appropriate neighbors of the current anchor let the rows supply all the arcs within each new group.
5. A maximal $F$-free extension of the seed is saturated, and the previous step forces it to leave more than the claimed number of pairs unoccupied.

## Lean

The main theorems are in namespace `OriSat`:

```lean
theorem universal {h : ℕ} (F : Arcs h) (ho : Oriented F) (ha : F.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Arcs n, Saturated F H ∧
      H.card + (n / (20*(h+1)))^2 < n.choose 2

theorem uniform_deficit {h : ℕ} (F : Arcs h) (ho : Oriented F) (ha : F.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Arcs n, Saturated F H ∧
      H.card + n * n.sqrt < n.choose 2
```

The finite-table principle is proved as `OriSat.seed_principle`, not assumed in the main theorems. The Lean proof uses finite weighted counts for the random-table argument.

| File | Contents |
|---|---|
| [counts.lean](lean/counts.lean) | Finite counts for labelled boxes and sparse certificates, and simultaneous thinning |
| [deterministic.lean](lean/deterministic.lean) | The oriented saturation model, assemblies, the seed-to-host transfer, and the arc deficit |
| [main.lean](lean/main.lean) | The seed existence interface and both unconditional bounds |

From the repository root, with the pinned Lean and Mathlib version 4.36.0:

```bash
lake exe cache get
lake build problems.boskovic_keszegh_oriented_saturation.lean.main
lake env lean .github/axioms.lean
```

## Scripts

No external search script is needed. The seed construction is checked by the Lean development.

## Prior and independent work

[Jacobson and Tennenhouse (2012)](https://combinatorialpress.com/jcmcc-articles/volume-080/oriented-graph-saturation/) developed oriented graph saturation, proved existence of saturated hosts for sufficiently large $n$, and gave a strict bound below $\binom n2$. [Bošković and Keszegh](https://arxiv.org/html/2610.18600v1#S4) studied the range of saturation and semisaturation functions and asked for a nontrivial universal upper bound, mentioning a linear saving for a class of patterns as a possible first step. The present result supplies the explicit savings above; it makes no claim to a best possible universal theorem. A December 2026 search by arXiv identifier, title and terms for a uniform deficit found no earlier proof of these bounds in the sources searched. This is not a priority guarantee.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
