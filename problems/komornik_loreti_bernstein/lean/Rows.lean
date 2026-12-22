module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Determinants whose rows are increments of curves

If a determinant is nonnegative for all rows taken from given sets `R i`, then it is nonnegative
for rows that are increments of curves with derivatives in the cones over the sets `R i`.
-/

@[expose] public section

namespace KomornikLoreti

open Set Matrix

variable {r : ℕ}

/-- Every linear functional that is nonnegative on `R` is nonnegative at `v`. -/
def InHull (R : Set (Fin r → ℝ)) (v : Fin r → ℝ) : Prop :=
  ∀ l : (Fin r → ℝ) →ₗ[ℝ] ℝ, (∀ u ∈ R, 0 ≤ l u) → 0 ≤ l v

lemma InHull.of_mem {R : Set (Fin r → ℝ)} {v : Fin r → ℝ} (h : v ∈ R) : InHull R v :=
  fun _ hl => hl v h

lemma InHull.smul {R : Set (Fin r → ℝ)} {v : Fin r → ℝ} (h : InHull R v) {c : ℝ} (hc : 0 ≤ c) :
    InHull R (c • v) := fun l hl => by
  rw [map_smul]
  exact mul_nonneg hc (h l hl)

/-- A determinant is nonnegative if it is nonnegative for all rows in the sets `R i` and its rows
lie in their hulls. -/
lemma det_nonneg_of_inHull (R : Fin r → Set (Fin r → ℝ)) (v : Matrix (Fin r) (Fin r) ℝ)
    (hR : ∀ u : Matrix (Fin r) (Fin r) ℝ, (∀ i, u i ∈ R i) → 0 ≤ u.det)
    (hv : ∀ i, InHull (R i) (v i)) : 0 ≤ v.det := by
  suffices H : ∀ T : Finset (Fin r), ∀ u : Matrix (Fin r) (Fin r) ℝ,
      (∀ i ∈ T, u i = v i) → (∀ i ∉ T, u i ∈ R i) → 0 ≤ u.det from
    H Finset.univ v (fun _ _ => rfl) (fun i hi => absurd (Finset.mem_univ i) hi)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun u _ h => hR u fun i => h i (Finset.notMem_empty i)
  | insert k T hk ih =>
    intro u h1 h2
    have key := hv k ((Matrix.detRowAlternating (R := ℝ) (n := Fin r)).toMultilinearMap.toLinearMap
      u k) (fun w hw => by
        change 0 ≤ (Matrix.updateRow u k w).det
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · have : i ≠ k := fun h => hk (h ▸ hi)
          rw [Matrix.updateRow_ne this]
          exact h1 i (Finset.mem_insert_of_mem hi)
        · by_cases h : i = k
          · subst h
            rwa [Matrix.updateRow_self]
          · rw [Matrix.updateRow_ne h]
            exact h2 i (by simp [h, hi]))
    change 0 ≤ (Matrix.updateRow u k (v k)).det at key
    rwa [← h1 k (Finset.mem_insert_self k T), Matrix.updateRow_eq_self] at key

/-- A continuous function with nonnegative derivative outside a finite set is monotone. -/
lemma le_of_hasDerivAt_nonneg_off_finite {f : ℝ → ℝ} (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → ∃ d, 0 ≤ d ∧ HasDerivAt f d x) : f a ≤ f b := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc ?_ ?_ (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab) hab
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, -, h⟩ := hd x hx (Finset.notMem_empty x)
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, h0, h⟩ := hd x hx (Finset.notMem_empty x)
      rwa [h.deriv]
  | insert s S hs ih =>
    by_cases h : s ∈ Ioo a b
    · refine (ih h.1.le (hc.mono (Icc_subset_Icc_right h.2.le)) fun x hx hxS => ?_).trans
        (ih h.2.le (hc.mono (Icc_subset_Icc_left h.1.le)) fun x hx hxS => ?_)
      · exact hd x ⟨hx.1, hx.2.trans h.2⟩ (by simp [hx.2.ne, hxS])
      · exact hd x ⟨h.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxS])
    · refine ih hab hc fun x hx hxS => hd x hx ?_
      have : x ≠ s := fun e => h (e ▸ hx)
      simp [this, hxS]

/-- The increment of a curve whose derivative lies in the cone over `R` outside a finite set. -/
lemma InHull.increment {R : Set (Fin r → ℝ)} {ψ : ℝ → Fin r → ℝ} (S : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn ψ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → ∃ w : ℝ, 0 ≤ w ∧ ∃ u ∈ R, HasDerivAt ψ (w • u) x) :
    InHull R (ψ b - ψ a) := by
  intro l hl
  rw [map_sub, sub_nonneg]
  refine le_of_hasDerivAt_nonneg_off_finite (f := fun x => l (ψ x)) S hab
    (l.continuous_of_finiteDimensional.comp_continuousOn hc) fun x hx hxS => ?_
  obtain ⟨w, hw, u, hu, h⟩ := hd x hx hxS
  refine ⟨l (w • u), ?_, ?_⟩
  · rw [map_smul]
    exact mul_nonneg hw (hl u hu)
  · exact ((LinearMap.toContinuousLinearMap l).hasFDerivAt (x := ψ x)).comp_hasDerivAt x h

end KomornikLoreti
