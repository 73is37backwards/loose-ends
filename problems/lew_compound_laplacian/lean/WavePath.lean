module

public import problems.lew_compound_laplacian.lean.OccupationPath
public import problems.lew_compound_laplacian.lean.LewPinning

@[expose] public section

namespace LewEnergy

open Lew.Pinning
open scoped BigOperators

noncomputable section

/-- The probability and joint probability actually used by the reveal tree, on any
finite wavefunction (including zero). -/
theorem wave_moments {α ι : Type*} [Fintype α] [DecidableEq ι] (X : α → ι → Bool) (f : α → ℝ) :
    let μ := fun a ↦ (f a)^2 / (Wave.wgt f).mass
    let Y := fun a i ↦ if X a i then (1:ℝ) else 0
    firstMoment Finset.univ μ Y = (Wave.law X).p f ∧
      jointMoment Finset.univ μ Y = (Wave.law X).q f := by
  dsimp only
  constructor
  · funext i
    change (∑ a, ((f a)^2/(Wave.wgt f).mass)*(if X a i then 1 else 0)) = (∑ a, if X a i=true then (f a)^2 else 0)/(Wave.wgt f).mass
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun a _ ↦ by cases X a i <;> simp)
  · funext i j
    change (∑ a, ((f a)^2/(Wave.wgt f).mass)*(if X a i then 1 else 0)*(if X a j then 1 else 0)) = (∑ a, if X a i=true then (if X a j=true then (f a)^2 else 0) else 0)/(Wave.wgt f).mass
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun a _ ↦ by cases X a i <;> cases X a j <;> simp)

/-- The reveal-tree potential is indexed by the conditioning vertex first, while `q`
is entered in the opposite order. The equality is literal after using symmetry. -/
theorem waveD {α ι : Type*} [Fintype α] [DecidableEq ι] (X : α → ι → Bool) (f : α → ℝ) (U : Finset ι) :
    let p := (Wave.law X).p f
    let q := (Wave.law X).q f
    (∑ i ∈ U, ∑ j ∈ U.erase i, (q i j-p i*p j)^2/(p i*(1-p i))) = D (Wave.law X) f U := by
  dsimp only
  have hq := (wave_moments X f).2
  have hs (i j : ι) : (Wave.law X).q f i j = (Wave.law X).q f j i := by
    rw [← hq]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_right_comm _ _ _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((_ - (Wave.law X).p f j*(Wave.law X).p f i)^2/((Wave.law X).p f i*(1-(Wave.law X).p f i)))
  rw [hs i j, mul_comm ((Wave.law X).p f i) ((Wave.law X).p f j)]

/-- Concrete path estimate for the actual reveal law. The only amplitude-specific
premise is the normalized off-diagonal density row bound. There are no conditional
probability, joint-probability, simplex, covariance or positive-mass assumptions. -/
theorem wave_path {α ι : Type*} [Fintype α] [LinearOrder ι] (X : α → ι → Bool) (f : α → ℝ)
    (U : Finset ι) (A : ι → ι → Prop) [DecidableRel A] (τ k : ℝ) (z : ι → ι → ℝ)
    (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i) (hzs : ∀ i j, z i j=z j i)
    (ht : 0 < τ) (hT : τ ≤ 1/4) (hk : 0 ≤ k)
    (hbudget : ∀ a, f a ≠ 0 → (∑ i ∈ U, if X a i=false then (1:ℝ) else 0) ≤ k)
    (hcar : ∀ i ∈ U, (∑ j ∈ U.erase i, (z i j)^2) ≤ (Wave.law X).p f i*(1-(Wave.law X).p f i)) :
    τ * (∑ i ∈ U, ∑ j ∈ U, if A i j then (2*z i j-(Wave.law X).q f i j) else 0) ≤
      2*(k+D (Wave.law X) f U+8*τ^3*k^2) := by
  classical
  by_cases hm : (Wave.wgt f).mass=0
  · have hp0 (i : ι) : (Wave.law X).p f i = 0 := by simp [Wave.law, Weight.occ, hm]
    have hq0 (i j : ι) : (Wave.law X).q f i j = 0 := by simp [Wave.law, Weight.pair, hm]
    have he (i : ι) (hi : i ∈ U) (j : ι) (hj : j ∈ U) : (if A i j then 2*z i j-(Wave.law X).q f i j else 0)=0 := by
      by_cases ha : A i j
      · have hij : j ≠ i := fun h ↦ hirr i (h ▸ ha)
        have hsq := Finset.single_le_sum (f := fun a ↦ (z i a)^2) (fun a _ ↦ sq_nonneg (z i a)) (Finset.mem_erase.mpr ⟨hij,hj⟩)
        have hh := hcar i hi
        rw [hp0 i] at hh
        simp [ha, hq0]
        nlinarith only [hsq, hh, sq_nonneg (z i j)]
      · simp [ha]
    have he0 : (∑ i ∈ U, ∑ j ∈ U, if A i j then 2*z i j - (Wave.law X).q f i j else 0)=0 :=
      Finset.sum_eq_zero (fun i hi ↦ Finset.sum_eq_zero (he i hi))
    rw [he0, mul_zero]
    have := d_nonneg (Wave.law X) f U
    positivity
  · let μ := fun a ↦ (f a)^2/(Wave.wgt f).mass
    let Y := fun a i ↦ if X a i then (1:ℝ) else 0
    have H := wave_moments X f
    have h1 : ∑ a, μ a = 1 := by
      change ∑ a, (f a)^2/(Wave.wgt f).mass = 1
      rw [← Finset.sum_div]
      exact div_self hm
    have hy (a : α) (i : ι) : 0 ≤ Y a i ∧ Y a i ≤ 1 := by cases h : X a i <;> simp [Y,h]
    have hbudget' (a : α) (ha : μ a ≠ 0) : (∑ i ∈ U, (1-Y a i)) ≤ k := by
      have hf : f a ≠ 0 := by intro hf; exact ha (by simp [μ,hf])
      convert hbudget a hf using 1
      exact Finset.sum_congr rfl (fun i _ ↦ by cases h : X a i <;> simp [Y,h])
    have h := occupation_path Finset.univ U μ Y A τ k z hirr hsym hzs ht hT hk
      (fun a _ ↦ div_nonneg (sq_nonneg _) (Weight.mass_nonneg _)) h1 (fun a _ i ↦ hy a i)
      (fun a _ ↦ hbudget' a) (fun i hi ↦ by rw [H.1]; exact hcar i hi)
    dsimp only at h
    rw [show firstMoment Finset.univ μ Y = (Wave.law X).p f from H.1,
      show jointMoment Finset.univ μ Y = (Wave.law X).q f from H.2, waveD X f U] at h
    exact h

end
end LewEnergy

#print axioms LewEnergy.wave_moments
#print axioms LewEnergy.waveD
#print axioms LewEnergy.wave_path
