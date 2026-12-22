module


public import problems.tenenbaum_dyadic_occupancy_continuity.lean.GridEnergy
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FejerKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open scoped BigOperators
open MeasureTheory Set
namespace Occupancy
noncomputable section
theorem cos_pair_sum (P : Finset ℕ) (ω:PrimeBits P) (θ:ℝ) :
    (∑ σ:P→Fin 3, ∑ τ:P→Fin 3, Real.cos (θ*(signedShift P ω σ-signedShift P ω τ))) =
      (Fintype.card (P→Fin 3):ℝ)^2*ratioChar P ω θ^2 := by
  let M : ℝ := Fintype.card (P→Fin 3)
  have H := ratioChar_expansion P ω θ
  have He : (∑ σ:P→Fin 3, Complex.exp ((θ*signedShift P ω σ:ℝ)*Complex.I)) =
      (M:ℂ)*(ratioChar P ω θ:ℂ) := by
    have hcard : Fintype.card (P→Fin 3)≠0 := Fintype.card_ne_zero
    have H' := (eq_div_iff (by exact_mod_cast hcard : (Fintype.card (P→Fin 3):ℂ)≠0)).mp H
    simpa [M,mul_comm] using H'.symm
  have Hr := congrArg Complex.reCLM He
  have Hi := congrArg Complex.imCLM He
  rw [map_sum] at Hr Hi
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one] at Hr Hi
  calc
    _ = ∑ σ:P→Fin 3, (Real.cos (θ*signedShift P ω σ) *
      (∑ τ:P→Fin 3,Real.cos (θ*signedShift P ω τ)) +
      Real.sin (θ*signedShift P ω σ) *
      (∑ τ:P→Fin 3,Real.sin (θ*signedShift P ω τ))) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      simp only [mul_sub, Real.cos_sub]
    _ = (∑ σ:P→Fin 3, Real.cos (θ*signedShift P ω σ))^2 +
      (∑ σ:P→Fin 3, Real.sin (θ*signedShift P ω σ))^2 := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      ring
    _ = _ := by rw [Hr,Hi]; dsimp [M]; ring

theorem fejer_pair_energy_le (P:Finset ℕ) (ω:PrimeBits P) (T:ℝ) (hT:0 < T) :
    (∑ σ:P→Fin 3,∑ τ:P→Fin 3, fejerKernel T (signedShift P ω σ-signedShift P ω τ)) ≤
      (Fintype.card (P→Fin 3):ℝ)^2*(∫ θ in Icc (-T) T,ratioChar P ω θ^2) := by
  let W : ℝ→ℝ := fun θ => 1-|θ|/T
  let c := signedShift P ω
  let M : ℝ := Fintype.card (P→Fin 3)
  let f : (P→Fin 3) → (P→Fin 3) → ℝ → ℝ := fun σ τ θ=>W θ*Real.cos (θ*(c σ-c τ))
  have hf (σ τ : P→Fin 3) : Continuous (f σ τ) := by unfold f W; fun_prop
  have he : (∑ σ:P→Fin 3,∑ τ:P→Fin 3, fejerKernel T (c σ-c τ)) =
      ∫ θ in Icc (-T) T, ∑ σ:P→Fin 3,∑ τ:P→Fin 3,f σ τ θ := by
    change (∑ σ:P→Fin 3,∑ τ:P→Fin 3,∫ θ in Icc (-T) T,f σ τ θ) = _
    -- linearity over both finite sums
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro σ _
      rw [integral_finsetSum]
      exact fun τ _ => (hf σ τ).integrableOn_Icc
    · intro σ _
      exact (continuous_finsetSum _ (fun τ _ => hf σ τ)).integrableOn_Icc
  have hc : Continuous (ratioChar P ω) := by
    unfold ratioChar
    apply continuous_finsetProd
    intro i _
    by_cases h : chosen ω i <;> simp only [h,ite_true,ite_false,primeWeight] <;> fun_prop
  change (∑ σ:P→Fin 3,∑ τ:P→Fin 3, fejerKernel T (c σ-c τ)) ≤ M^2*_
  rw [he]
  have hpoint (θ:ℝ) :
      (∑ σ:P→Fin 3,∑ τ:P→Fin 3,f σ τ θ) = M^2*(W θ*ratioChar P ω θ^2) := by
    unfold f
    simp only [← Finset.mul_sum]
    rw [show (∑ σ:P→Fin 3,∑ τ:P→Fin 3,Real.cos (θ*(c σ-c τ))) =
      M^2*ratioChar P ω θ^2 from cos_pair_sum P ω θ]
    ring
  simp only [hpoint]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply setIntegral_mono_on
    ((by unfold W; fun_prop : Continuous (fun θ=>W θ*ratioChar P ω θ^2)).integrableOn_Icc)
    (hc.pow 2).integrableOn_Icc measurableSet_Icc
  intro θ hθ
  apply mul_le_of_le_one_left (sq_nonneg _)
  unfold W
  exact sub_le_self _ (div_nonneg (abs_nonneg _) hT.le)

theorem ratio_length_energy (P:Finset ℕ) (ω:PrimeBits P) (η:ℝ) (hη:0 < η)
    (hp:∀ i:P,1 ≤ i.val) :
    1 ≤ 4*ratioLength P ω η*(∫ θ in Icc (-(1/η)) (1/η),ratioChar P ω θ^2) := by
  let M : ℝ := Fintype.card (P→Fin 3)
  have hM : 0 < M^2 := by dsimp [M]; positivity
  have hfinite : volume (centerCover (signedShift P ω) η)≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (ratioSet_bounded P ω η hp))
  have hT : 0 < (1:ℝ)/η := by positivity
  have H := grid_kernel_bound η hη (signedShift P ω) (fejerKernel (1/η)) hfinite
    (fejer_nonneg _ hT) (fejer_close η hη)
  change M^2 ≤ 4*ratioLength P ω η* _ at H
  have H' := fejer_pair_energy_le P ω (1/η) hT
  have H'' := H.trans (mul_le_mul_of_nonneg_left H' (by unfold ratioLength; positivity))
  apply le_of_mul_le_mul_left _ hM
  dsimp [M] at *
  nlinarith
end
end Occupancy

