module
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseScalar
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem dilate_one (n:ℕ) : dilate 1 n=n^2 := by
  unfold dilate
  norm_num [Real.rpow_two,←Nat.cast_pow]

theorem real_square_lower {c:ℝ} (h:PointwiseLower 1 c) :
    ∀ b<c,∃ R:ℝ,1<R ∧ ∀ x:ℝ,2≤x→∀ A:Set ℕ,R<H A ⌊x⌋₊→
      b*(log (H A ⌊x⌋₊))^2≤log (D A ⌊x^2⌋₊:ℝ) := by
  intro b hb
  obtain ⟨R,hR,hbound⟩:=h b hb
  refine ⟨R,hR,?_⟩
  intro x hx A hH
  have hn : 2≤⌊x⌋₊ := Nat.le_floor (by norm_num;exact hx)
  have hd := hbound ⌊x⌋₊ A hn hH
  rw [dilate_one] at hd
  have hfloor : ⌊x⌋₊^2≤⌊x^2⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _
  have hDpos : 0<D A (⌊x⌋₊^2) := by
    classical
    let T:=(Icc 1 ⌊x⌋₊).filter (·∈A)
    have hT : T.Nonempty := by
      by_contra! hT
      have hz : T=∅ := hT
      have hzero : H A ⌊x⌋₊=0 := by unfold H; change (∑ a∈T,(1:ℝ)/a)=0; simp [hz]
      linarith
    obtain ⟨a,ha⟩:=hT
    have H := mem_filter.mp ha
    have hm := mem_Icc.mp H.1
    have ha_d : a∈a.divisors.filter (·∈A) := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,H.2⟩
    have hda : 0<d A a := Finset.card_pos.mpr ⟨a,ha_d⟩
    have hal : a≤⌊x⌋₊^2 := hm.2.trans (by nlinarith)
    exact hda.trans_le (d_le_D hm.1 hal)
  have hDmono := D_mono A hfloor
  exact hd.trans (log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast hDmono))

/-- Part IV, Problem 2 (also 1993 Problem 12), real cutoff form. -/
theorem partIV_problem2_from_quarter (h:PointwiseLower 1 (1/4)) :
    ∀ ω:ℝ,0<ω→∃ R:ℝ,1<R ∧ ∀ x:ℝ,2≤x→∀ A:Set ℕ,R<H A ⌊x⌋₊→
      (H A ⌊x⌋₊)^ω < (D A ⌊x^2⌋₊:ℝ) := by
  intro ω hω
  obtain ⟨R,hR,hb⟩:=real_square_lower h (1/8) (by norm_num)
  let S:=max R (exp (8*ω+1))
  refine ⟨S,hR.trans_le (le_max_left _ _),?_⟩
  intro x hx A hH
  have hH1 : 1<H A ⌊x⌋₊ := hR.trans (lt_of_le_of_lt (le_max_left _ _) hH)
  have hHp : 0<H A ⌊x⌋₊ := by linarith
  have hL : 8*ω+1<log (H A ⌊x⌋₊) := by
    have H := log_lt_log (exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hH)
    rwa [log_exp] at H
  have hlog := hb x hx A (lt_of_le_of_lt (le_max_left _ _) hH)
  have hstrict : ω*log (H A ⌊x⌋₊)<log (D A ⌊x^2⌋₊:ℝ) := by
    have hP : 0<log (H A ⌊x⌋₊) := log_pos hH1
    nlinarith [mul_pos (show 0<log (H A ⌊x⌋₊)-8*ω by linarith) hP]
  have hD : 0<(D A ⌊x^2⌋₊:ℝ) := by
    by_contra! hD
    have hz : (D A ⌊x^2⌋₊:ℝ)=0 := le_antisymm hD (by positivity)
    rw [hz,log_zero] at hstrict
    nlinarith [mul_pos hω (log_pos hH1)]
  rw [Real.rpow_def_of_pos hHp,←Real.exp_log hD]
  exact exp_lt_exp.mpr (by simpa [mul_comm] using hstrict)

/-- Sharp sufficient first-order constant in Part IV, Problem 1. -/
theorem partIV_problem1_sufficient_from_quarter (h:PointwiseLower 1 (1/4)) :
    ∀ Ω>0,∀ ε>0,∀ᶠ x:ℝ in atTop,∀ A:Set ℕ,
      (2*sqrt Ω+ε)*sqrt (log (log x))≤log (H A ⌊x⌋₊)→
        (log x)^Ω < (D A ⌊x^2⌋₊:ℝ) := by
  intro Ω hΩ ε hε
  let C:=2*sqrt Ω+ε
  have hC : 0<C := by dsimp [C]; positivity
  have hC2 : 4*Ω<C^2 := by
    dsimp [C]
    have hSQ := sq_sqrt hΩ.le
    have hs := sqrt_pos.2 hΩ
    nlinarith [mul_pos hs hε,sq_pos_of_pos hε]
  have hb0 : Ω/C^2<1/4 := (div_lt_iff₀ (sq_pos_of_pos hC)).mpr (by linarith)
  obtain ⟨b,hbpos,hb⟩ := exists_between hb0
  have hb' : 0<b := lt_trans (div_pos hΩ (sq_pos_of_pos hC)) hbpos
  have hBC : Ω<b*C^2 := (div_lt_iff₀ (sq_pos_of_pos hC)).mp hbpos
  obtain ⟨R,hR,hRbound⟩ := real_square_lower h b hb
  have hL := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL0 : 0<(log R/C+1)^2 := sq_pos_of_pos (by have := log_pos hR; positivity)
  filter_upwards [eventually_ge_atTop (2:ℝ),hL.eventually_gt_atTop ((log R/C+1)^2)] with x hx hLarge
  intro A hH
  change (log R/C+1)^2<log (log x) at hLarge
  have hLL : 0<log (log x) := hL0.trans hLarge
  have hS : log R/C+1<sqrt (log (log x)) := by
    by_contra! hbad
    have H := pow_le_pow_left₀ (sqrt_nonneg (log (log x))) hbad 2
    rw [sq_sqrt hLL.le] at H
    exact (not_le_of_gt hLarge) H
  have hlogR : log R<log (H A ⌊x⌋₊) := by
    have H := mul_lt_mul_of_pos_left hS hC
    have hEq : C*(log R/C+1)=log R+C := by field_simp
    rw [hEq] at H
    linarith
  have hHp : 0<H A ⌊x⌋₊ := by
    by_contra! hHp
    have hz : H A ⌊x⌋₊=0 := le_antisymm hHp (H_nonneg A _)
    rw [hz,log_zero] at hlogR
    linarith [log_pos hR]
  have hHR : R<H A ⌊x⌋₊ := (log_lt_log_iff (by linarith : 0<R) hHp).mp hlogR
  have hBound := hRbound x hx A hHR
  have hHsq : (C*sqrt (log (log x)))^2≤(log (H A ⌊x⌋₊))^2 := pow_le_pow_left₀ (by positivity) hH _
  rw [mul_pow,sq_sqrt hLL.le] at hHsq
  have hstrict : Ω*log (log x)<log (D A ⌊x^2⌋₊:ℝ) := by
    have HH := mul_lt_mul_of_pos_right hBC hLL
    have H := mul_le_mul_of_nonneg_left hHsq hb'.le
    nlinarith
  have hD : 0<(D A ⌊x^2⌋₊:ℝ) := by
    by_contra! hD
    have hz : (D A ⌊x^2⌋₊:ℝ)=0 := le_antisymm hD (by positivity)
    rw [hz,log_zero] at hstrict
    nlinarith [mul_pos hΩ hLL]
  rw [Real.rpow_def_of_pos (log_pos (by linarith : 1<x)),←Real.exp_log hD]
  exact exp_lt_exp.mpr (by simpa [mul_comm] using hstrict)

#print axioms partIV_problem2_from_quarter
#print axioms partIV_problem1_sufficient_from_quarter
end ErdosSarkozySharp
