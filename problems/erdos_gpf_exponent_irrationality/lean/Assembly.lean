module

public import problems.erdos_gpf_exponent_irrationality.lean.Carry
public import problems.erdos_gpf_exponent_irrationality.lean.TailMean
public import problems.erdos_gpf_exponent_irrationality.lean.ResidueBridge

@[expose] public section

namespace ErdosGPF

open Finset Filter
open scoped Topology

theorem residueSum_coeff (M r X : ℕ) :
    residueSum (fun k => (coeff k:ℝ)) M r X = (coeffSumAP M r X:ℝ) := by
  simp [residueSum,coeffSumAP]

theorem residueSum_support (M r X : ℕ) :
    residueSum (positiveIndicator coeff) M r X = (supportAP M r X:ℝ) := by
  classical
  unfold residueSum positiveIndicator supportAP
  have he : (range (X+1)).filter (fun k => k%M=r ∧ 0<coeff k) =
      ((range (X+1)).filter (fun k => k%M=r)).filter (fun k => coeff k ≠ 0) := by
    ext k
    simp [Nat.pos_iff_ne_zero,and_assoc]
  rw [he,card_filter]
  push_cast
  apply sum_congr rfl
  intro k hk
  by_cases h : coeff k = 0 <;> simp [h]

theorem doubleCount_le_nonunit_residue (X : ℕ) :
    (doubleCount X:ℝ) ≤ residueSum (nonunitIndicator coeff) 1 0 X := by
  classical
  unfold doubleCount residueSum nonunitIndicator
  simp only [Nat.mod_one,Finset.filter_true]
  rw [card_filter]
  push_cast
  apply sum_le_sum
  intro k hk
  by_cases h : 2 ≤ coeff k
  · have hn : coeff k ≠ 1 := by omega
    simp [h,hn]
  · simp [h]
    positivity

set_option maxHeartbeats 1000000 in
/-- Assemble the exact series, its tail means and its positive nonunit
density into the periodic-carry criterion. -/
theorem shifted_gpf_irrational_of_distribution (t : ℕ) (ht : 2 ≤ t)
    (hmean : ∀ M r : ℕ, 0<M → r<M →
      Tendsto (fun X : ℕ => (coeffSumAP M r X:ℝ)/X) atTop (𝓝 ((M:ℝ)⁻¹)))
    (hsupport : ∀ M r : ℕ, 0<M → r<M →
      ∀ᶠ X : ℕ in atTop, (751/1000:ℝ)/(M:ℝ) ≤ (supportAP M r X:ℝ)/X)
    (hdouble : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop, ε≤(doubleCount X:ℝ)/X) :
    Irrational (series t) := by
  have ht' : 1<t := by omega
  apply irrational_of_tail_carry coeff t (series t) (tail t)
    (fun m => (prefixInteger t m:ℤ)) ht (tail_pos ht')
    (tail_rec ht') ?_ ?_ ?_ ?_
  · intro m
    have H := series_tail_split ht' m
    push_cast
    linarith
  · intro M hM s
    apply tailMean_of_coeffMean t M s ht' hM
    intro r
    have H := hmean M (r%M) hM (Nat.mod_lt r hM)
    have H' : Tendsto (fun X : ℕ => residueSum (fun k => (coeff k:ℝ)) M (r%M) X/(X:ℝ))
        atTop (𝓝 ((1:ℝ)/(M:ℝ))) := by simpa [residueSum_coeff,one_div] using H
    simpa only [progSum] using progMean_of_residueMean (fun k => (coeff k:ℝ)) M r hM 1 H'
  · intro M hM s
    refine ⟨1/2000,by norm_num,?_⟩
    have H := hsupport M (s%M) hM (Nat.mod_lt s hM)
    have H' : ∀ᶠ X : ℕ in atTop, (751/1000:ℝ)/(M:ℝ) ≤
        residueSum (positiveIndicator coeff) M (s%M) X/(X:ℝ) := by simpa [residueSum_support] using H
    simpa only [progSum,apAverage] using progLower_of_residueLower (positiveIndicator coeff) M s hM (751/1000) (3/4+1/2000) (by norm_num) H'
  · obtain ⟨ε,hε,H⟩ := hdouble
    refine ⟨ε/2, by positivity,?_⟩
    have H' : ∀ᶠ X : ℕ in atTop, ε/((1:ℕ):ℝ)≤
        residueSum (nonunitIndicator coeff) 1 (0%1) X/(X:ℝ) := by
      filter_upwards [H] with X hX
      simp only [Nat.zero_mod,Nat.cast_one,div_one]
      exact hX.trans (div_le_div_of_nonneg_right (doubleCount_le_nonunit_residue X) (by positivity))
    simpa only [progSum,apAverage] using progLower_of_residueLower (nonunitIndicator coeff) 1 0 (by decide) ε (ε/2) (by linarith) H'

end ErdosGPF
