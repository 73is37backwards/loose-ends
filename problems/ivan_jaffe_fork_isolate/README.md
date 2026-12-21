# Ivan–Jaffe: exact induced saturation for a fork and an isolated point

[Maria-Romina Ivan and Sean Jaffe, *The Bounded-Linear Dichotomy Holds for All 4 Point Posets*](https://arxiv.org/abs/2610.06527v1), 5 October 2026, [Section 5](https://arxiv.org/html/2610.06527v1#S5).

**Status:** Proved for every $n\ge 2$ and checked in Lean 4.

## Statement and result

Order the subsets of $[n]$ by inclusion. The four-point poset $\widehat{\mathcal V}$ has a bottom $b$ below two incomparable points $p,q$, and a point $z$ incomparable to all three. A family is induced-$\widehat{\mathcal V}$-saturated if it contains no four sets with exactly these relations but adding any missing subset produces such a copy.

Ivan and Jaffe gave a saturated family of size $n+2$ and asked whether it is smallest. **The exact minimum is $n+2$ for every $n\ge 2$.** More generally, if $L\subseteq H$ and $|H\setminus L|\ge 2$, the minimum in the Boolean interval $[L,H]$ is $|H\setminus L|+2$. This answers the specific question about $\widehat{\mathcal V}$, not Conjecture 10 about arbitrary posets.

## Proof sketch

1. The empty set, the full set and the $n$ coatoms form the known example of size $n+2$. A missing set has at least two absent coordinates and one present coordinate: the coatoms omitting the two absent coordinates are above it, and the coatom omitting the present coordinate is incomparable to it and to both others.
2. If a proper interior set is comparable to the entire family, split there into two saturated Boolean intervals and argue by induction. With no such separator, a nonempty member cannot lie below two members of a three-element antichain.
3. Build a chain from a minimal nonempty member $M$ to the full set, choosing each cover to give one witness per newly added coordinate. Where a step adds at least two coordinates, choose each witness minimal nonempty and leave the upper endpoint of the step unassigned.
4. For a coordinate of $M$, take a witness that omits that coordinate and retains all other marked coordinates of the current minimal member. If it coincides with an assigned witness, move to that minimal member and drop the corresponding mark. The coordinate of the preceding move is retained, so each collision moves to a strictly later step of size at least two. The unassigned upper endpoints pay for all lost marks. Together with $\emptyset$ and $M$, this gives at least $n+2$ members.

## Lean

The two exact statements in the namespace `VHat` are:

```lean
theorem fork_isolate_exact (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k : ℕ | ∃ F : Finset (Finset (Fin n)),
        Sat ∅ Finset.univ F ∧ F.card = k} (n + 2)

theorem exact_interval {L H : Finset α} (lh : L ≤ H)
    (dim : 2 ≤ H.card - L.card) :
    IsLeast {k : ℕ | ∃ F : Finset (Finset α), Sat L H F ∧ F.card = k}
      (H.card - L.card + 2)
```

Here the interval theorem is polymorphic in a type $α$ with decidable equality. The definition of `Sat` checks interval membership, the absence of any quartet satisfying all six defining relations, and the creation of a forbidden quartet after every allowed insertion. Each `IsLeast` includes both existence and the universal lower bound. No numerical search or external unproved lemma is used. The axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| File | Contents |
|---|---|
| [basic.lean](lean/basic.lean) | Incomparability, the induced poset, saturation, and the roles of a newly inserted set |
| [structure.lean](lean/structure.lean) | The three-element antichain restriction and deletion witnesses for minimal members |
| [good_child.lean](lean/good_child.lean) | Existence of a cover with a witness for every new coordinate |
| [pack_defs.lean](lean/pack_defs.lean) | The data and invariants for assignments along the chain |
| [pack.lean](lean/pack.lean) | Construction of the chain assignments and unassigned upper endpoints |
| [tokens.lean](lean/tokens.lean) | Strictly increasing collision levels and the inseparable lower bound |
| [split.lean](lean/split.lean) | Endpoint membership, separator splitting, and dimension induction |
| [upper.lean](lean/upper.lean) | Verification and exact cardinality of the coatom construction |
| [main.lean](lean/main.lean) | Universal lower bound and both exact minimum theorems |

From the repository root, with the pinned Lean and Mathlib version 4.36.0:

```bash
lake exe cache get
lake build problems.ivan_jaffe_fork_isolate.lean.main
lake env lean .github/axioms.lean
```

## Scripts

No standalone search or verification script is required. The proof is checked entirely in Lean.

## Prior and independent work

[Ferrara et al.](https://doi.org/10.1016/j.disc.2017.06.010) introduced induced saturation for subposets of the Boolean lattice. Ivan and Jaffe's Theorem 9 proves $n/2+2\le\operatorname{sat}^*(n,\widehat{\mathcal V})\le n+2$ for $n\ge 2$. Their Lemmas 2 and 5 give the deletion-witness and antichain ingredients, and their proof provides the separator reduction and the coatom construction. In Section 5, they identify overlap between the witness families as the obstacle and suggest compensating by counting other sets. The new argument makes the compensation injective: successive overlaps are charged to strictly later steps of a chain.

A December 2026 search by arXiv identifier, title and terms for the forbidden poset found no earlier proof of the exact value. This is not a priority guarantee.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
