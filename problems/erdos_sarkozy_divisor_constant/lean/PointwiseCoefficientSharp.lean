module
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseThresholdSharp
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

/-- The matching upper families rule out every larger uniform coefficient.
The counterexample can be chosen at every sufficiently large natural cutoff. -/
theorem pointwise_coefficient_sharp_from_upper {δ:ℝ} (h:PointwiseUpper δ) :
    ∀ b:ℝ,1/4<b→∀ R:ℝ,∀ᶠ n:ℕ in atTop,∃ A:Set ℕ,A⊆↑(Icc 1 n) ∧
      R<H A n ∧ log (D A (dilate δ n):ℝ)<b*(log (H A n))^2 := by
  intro b hb R
  have hbpos : 0<b := by linarith
  let η:=min (1/4) ((4*b-1)/(16*b+4))
  have hNum : 0<4*b-1 := by linarith
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1/4 := min_le_left _ _
  have hg : η*(16*b+4)≤4*b-1 := by
    have H := min_le_right (1/4) ((4*b-1)/(16*b+4))
    exact (le_div_iff₀ (by positivity)).mp H
  have hη2 : 1+η<b*(2-η)^2 := by
    have H := mul_nonneg hη.le (show 0≤12*b+3 by positivity)
    have J := mul_nonneg hbpos.le (sq_nonneg η)
    nlinarith
  let C:=max R 2
  have hC : 1<C := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_right _ _)
  have hlogC : 0<log C := log_pos hC
  have hCη : 0<2-η := by linarith
  have hTh : 0<(log C/(2-η)+1)^2 := sq_pos_of_pos (by positivity)
  filter_upwards [h 1 (by norm_num) η hη,ell_top.eventually_gt_atTop ((log C/(2-η)+1)^2)] with n hn hLarge
  obtain ⟨A,hsub,hH,hD⟩:=hn
  have hL : 0<ell n := hTh.trans hLarge
  have hs : 0<sqrt (ell n) := sqrt_pos.2 hL
  have hratio : 2-η<log (H A n)/sqrt (ell n) := by
    have H := (abs_lt.mp hH).1
    norm_num at H
    linarith
  have hmass := (lt_div_iff₀ hs).mp hratio
  have hS : log C/(2-η)+1<sqrt (ell n) := by
    by_contra! hbad
    have H:=pow_le_pow_left₀ (sqrt_nonneg (ell n)) hbad 2
    rw [sq_sqrt hL.le] at H
    exact (not_le_of_gt hLarge) H
  have hlog : log C<log (H A n) := by
    have H:=mul_lt_mul_of_pos_left hS hCη
    have he : (2-η)*(log C/(2-η)+1)=log C+(2-η) := by field_simp
    rw [he] at H
    linarith
  have hHp : 0<H A n := by
    by_contra! hHp
    have hz : H A n=0 := le_antisymm hHp (H_nonneg A n)
    rw [hz,log_zero] at hlog
    linarith
  have hHC : C<H A n := (log_lt_log_iff (by linarith) hHp).mp hlog
  have hsq : ((2-η)*sqrt (ell n))^2≤(log (H A n))^2 :=
    pow_le_pow_left₀ (mul_nonneg hCη.le hs.le) hmass.le _
  rw [mul_pow,sq_sqrt hL.le] at hsq
  have hupper := (div_le_iff₀ hL).mp hD
  have hstrict := mul_lt_mul_of_pos_right hη2 hL
  have hfin := mul_le_mul_of_nonneg_left hsq hbpos.le
  refine ⟨A,hsub,(le_max_left _ _).trans_lt hHC,?_⟩
  norm_num at hupper
  nlinarith

theorem no_larger_pointwise_lower {δ b:ℝ} (h:PointwiseUpper δ) (hb:1/4<b) :
    ¬PointwiseLower δ b := by
  intro H
  obtain ⟨c,hc1,hc2⟩:=exists_between hb
  obtain ⟨R,hR,hN⟩:=H c hc2
  have hfail:=pointwise_coefficient_sharp_from_upper h c hc1 R
  obtain ⟨n,hn,⟨A,hsub,hA,hD⟩⟩:= (eventually_ge_atTop (2:ℕ)).and hfail |>.exists
  exact (not_lt_of_ge (hN n A hn hA)) hD

#print axioms pointwise_coefficient_sharp_from_upper
#print axioms no_larger_pointwise_lower
end ErdosSarkozySharp
