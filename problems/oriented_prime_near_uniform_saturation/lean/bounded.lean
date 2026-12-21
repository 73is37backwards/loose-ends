module

public import problems.oriented_prime_near_uniform_saturation.lean.main

@[expose] public section

open scoped BigOperators
namespace OrientedBlowup

def NearUniformEventuallyBounded {I : Type*} [Fintype I] (Q : I → I → Prop) (w : I → ℕ) : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧ GeneralWeightedLiteralSat B Q w ∧ (arcs B).card ≤ K

theorem near_uniform_unequal_bounded_iff {I : Type*} [Fintype I] [DecidableEq I] {Q : I → I → Prop}
    {w : I → ℕ} {u M : ℕ} (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (hu : 0 < u) (lo : ∀ i, u ≤ w i) (hi : ∀ i, w i ≤ M) (gap : M < 2*u)
    (hm : ∃ i, w i = M) (diff : ∃ i j, w i ≠ w j) :
    NearUniformEventuallyBounded Q w ↔ NearUniformLight Q w := by
  classical
  constructor
  · intro H
    obtain ⟨K,N,H⟩ := H
    obtain ⟨B,hB,sat,cnt⟩ := H (N+2*K+2) (by omega)
    have hsize : 2*(arcs B).card+2 ≤ Fintype.card (Fin (N+2*K+2)) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨a,b,ab,ha,hb⟩ := two_isolates_of_large (A := B) hsize
    obtain ⟨h,s,lt,weights,vt,_⟩ :=
      near_uniform_unequal_core hB hQ hp hq hu lo hi gap hm diff sat ab ha hb
    exact ⟨h,s,lt,weights,vt⟩
  · rintro ⟨h,s,lt,weights,vt⟩
    let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j,hj⟩ := exists_ne h
    have rhs : s ≤ M := (weights j hj) ▸ hi j
    have gap' : s < 2*w h := by have a := lo h; omega
    have normalize : w = oneLightWeight h s (w h) := by
      funext i
      by_cases eq : i = h
      · subst i; simp [oneLightWeight]
      · simp [oneLightWeight,eq,weights i eq]
    let E := nearUniformLightCost (Fintype.card I) (w h) s
    refine ⟨E,max (Fintype.card I*s) (2*E),fun n hN => ?_⟩
    obtain ⟨B,hB,sat,cnt⟩ := (near_uniform_unequal_exact_at_order hQ hp hq (hu.trans_le (lo h))
      lt gap' vt n ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)).1
    exact ⟨B,hB,normalize.symm ▸ sat,cnt.le⟩
#print axioms near_uniform_unequal_bounded_iff
end OrientedBlowup
