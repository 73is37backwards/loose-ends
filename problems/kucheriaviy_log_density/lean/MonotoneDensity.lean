module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology

namespace Kucheriaviy

/-- Finite telescoping bounds for a sequence with monotone increments. -/
theorem increment_bounds (S O : ℕ → ℝ)
    (hstep : ∀ n, S (n+1)-S n=O (n+1)) (hmono : Monotone O)
    (i k : ℕ) :
    (k : ℝ)*O i ≤ S (i+k)-S i ∧ S (i+k)-S i ≤ (k : ℝ)*O (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep' := hstep (i+k)
    have hmo : O i ≤ O (i+k+1) := hmono (by omega)
    have hmo' : O (i+k) ≤ O (i+k+1) := hmono (by omega)
    have hmul := mul_le_mul_of_nonneg_left hmo' (show 0≤(k:ℝ) by positivity)
    rw [Nat.cast_succ, Nat.add_succ]
    constructor <;> nlinarith [ih.1,ih.2]

noncomputable def floorRatio (b : ℝ) (n : ℕ) : ℕ := ⌊b*(n:ℝ)⌋₊

noncomputable def secant (S : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  let m := floorRatio b n
  ((S m/(m:ℝ)^3)*((m:ℝ)/(n:ℝ))^3-S n/(n:ℝ)^3) /
    ((m:ℝ)/(n:ℝ)-1)

theorem floorRatio_limit {b : ℝ} (hb : 0≤b) :
    Tendsto (fun n : ℕ => (floorRatio b n : ℝ)/(n:ℝ)) atTop (𝓝 b) := by
  exact (tendsto_nat_floor_mul_div_atTop hb).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)

theorem floorRatio_atTop {b : ℝ} (hb : 0<b) :
    Tendsto (floorRatio b) atTop atTop :=
  tendsto_nat_floor_mul_atTop b hb

/-- A fixed-ratio secant of a cubic-growth sequence has this explicit limit. -/
theorem secant_limit (S : ℕ→ℝ) {c b : ℝ}
    (hS : Tendsto (fun n : ℕ => S n/(n:ℝ)^3) atTop (𝓝 c))
    (hb : 0<b) (hb1 : b≠1) :
    Tendsto (secant S b) atTop (𝓝 (c*(b^2+b+1))) := by
  have hm := hS.comp (floorRatio_atTop hb)
  have hr := floorRatio_limit hb.le
  have hf := ((hm.mul (hr.pow 3)).sub hS).div
      (hr.sub tendsto_const_nhds) (sub_ne_zero.mpr hb1)
  have he : (c*b^3-c)/(b-1) = c*(b^2+b+1) := by
    apply (div_eq_iff (sub_ne_zero.mpr hb1)).2
    ring
  rw [←he]
  exact hf

theorem secant_eq (S : ℕ→ℝ) (b : ℝ) (n : ℕ)
    (hn : 0<n) (hm : 0<floorRatio b n) (hne : floorRatio b n≠n) :
    secant S b n =
      (S (floorRatio b n)-S n)/(((floorRatio b n : ℝ)-(n:ℝ))*(n:ℝ)^2) := by
  let m := floorRatio b n
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hne' : (m:ℝ)-(n:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hdiv : ((m:ℝ)/(n:ℝ)-1)≠0 := by
    intro h
    apply hne'
    have h' : (m:ℝ)/(n:ℝ)=1 := by linarith
    have := (div_eq_iff hn').1 h'
    linarith
  change ((S m/(m:ℝ)^3)*((m:ℝ)/(n:ℝ))^3-S n/(n:ℝ)^3) /
    ((m:ℝ)/(n:ℝ)-1) = (S m-S n)/(((m:ℝ)-(n:ℝ))*(n:ℝ)^2)
  field_simp [hn',hm',hne',hdiv]

/-- Secants to a preceding index bound the monotone increment from below. -/
theorem secant_lower (S O : ℕ→ℝ)
    (hstep : ∀ n, S (n+1)-S n=O (n+1)) (hmono : Monotone O)
    {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    ∀ᶠ n : ℕ in atTop, secant S b n ≤ O n/(n:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (floorRatio_atTop hb).eventually (eventually_gt_atTop (0:ℕ)),
    (tendsto_order.1 (floorRatio_limit hb.le)).2 1 hb1] with n hn hm hr
  let m := floorRatio b n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hmn' : (m:ℝ)<(n:ℝ) := by
    have h := (div_lt_iff₀ hn').1 hr
    simpa using h
  have hmn : m<n := by exact_mod_cast hmn'
  rw [secant_eq S b n hn hm hmn.ne]
  have hbnd := (increment_bounds S O hstep hmono m (n-m)).2
  rw [Nat.add_sub_of_le hmn.le,Nat.cast_sub hmn.le] at hbnd
  have hpos : 0<(n:ℝ)-(m:ℝ) := sub_pos.mpr hmn'
  have he : (S m-S n)/(((m:ℝ)-(n:ℝ))*(n:ℝ)^2) =
      ((S n-S m)/((n:ℝ)-(m:ℝ)))/(n:ℝ)^2 := by
    field_simp [hn'.ne',hpos.ne',sub_ne_zero.mpr hmn'.ne]
    ring
  change (S m-S n)/(((m:ℝ)-(n:ℝ))*(n:ℝ)^2) ≤ O n/(n:ℝ)^2
  rw [he]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hpos).2 (by simpa [mul_comm] using hbnd))
    (by positivity)

/-- Secants to a following index bound the monotone increment from above. -/
theorem secant_upper (S O : ℕ→ℝ)
    (hstep : ∀ n, S (n+1)-S n=O (n+1)) (hmono : Monotone O)
    {b : ℝ} (hb : 1<b) :
    ∀ᶠ n : ℕ in atTop, O n/(n:ℝ)^2 ≤ secant S b n := by
  have hb0 : 0<b := by linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (floorRatio_atTop hb0).eventually (eventually_gt_atTop (0:ℕ)),
    (tendsto_order.1 (floorRatio_limit hb0.le)).1 1 hb] with n hn hm hr
  let m := floorRatio b n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hnm' : (n:ℝ)<(m:ℝ) := by
    have h := (lt_div_iff₀ hn').1 hr
    simpa using h
  have hnm : n<m := by exact_mod_cast hnm'
  rw [secant_eq S b n hn hm hnm.ne.symm]
  have hbnd := (increment_bounds S O hstep hmono n (m-n)).1
  rw [Nat.add_sub_of_le hnm.le,Nat.cast_sub hnm.le] at hbnd
  have hpos : 0<(m:ℝ)-(n:ℝ) := sub_pos.mpr hnm'
  have he : (S m-S n)/(((m:ℝ)-(n:ℝ))*(n:ℝ)^2) =
      ((S m-S n)/((m:ℝ)-(n:ℝ)))/(n:ℝ)^2 := by
    field_simp [hn'.ne',hpos.ne']
  change O n/(n:ℝ)^2 ≤ (S m-S n)/(((m:ℝ)-(n:ℝ))*(n:ℝ)^2)
  rw [he]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hpos).2 (by simpa [mul_comm] using hbnd))
    (by positivity)

/-- Discrete monotone-density theorem, cubic case. -/
theorem monotone_density_cubic (S O : ℕ→ℝ) {c : ℝ} (hc : 0<c)
    (hstep : ∀ n, S (n+1)-S n=O (n+1)) (hmono : Monotone O)
    (hS : Tendsto (fun n : ℕ => S n/(n:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => O n/(n:ℝ)^2) atTop (𝓝 (3*c)) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let a : ℝ := min (1/2) ((3*c-l)/(6*(c+1)))
    have ha : 0<a := by dsimp [a]; exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ha1 : a≤1/2 := min_le_left _ _
    have ham : a≤(3*c-l)/(6*(c+1)) := min_le_right _ _
    have ham' := (le_div_iff₀ (show 0<6*(c+1) by positivity)).1 ham
    have hb : 0<1-a := by linarith
    have hlim : l < c*((1-a)^2+(1-a)+1) := by
      have hca : 0≤c*a^2 := by positivity
      have hca' : 0≤c*a := by positivity
      nlinarith
    filter_upwards [
      (tendsto_order.1 (secant_limit S hS hb (by linarith))).1 l hlim,
      secant_lower S O hstep hmono hb (by linarith : 1-a<1)] with n hn hsec
    exact hn.trans_le hsec
  · intro u hu
    let a : ℝ := min (1/2) ((u-3*c)/(8*(c+1)))
    have ha : 0<a := by dsimp [a]; exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ha1 : a≤1/2 := min_le_left _ _
    have ham : a≤(u-3*c)/(8*(c+1)) := min_le_right _ _
    have ham' := (le_div_iff₀ (show 0<8*(c+1) by positivity)).1 ham
    have hb : 1<1+a := by linarith
    have hlim : c*((1+a)^2+(1+a)+1) < u := by
      have hasq : a^2≤a := by nlinarith [mul_nonneg ha.le (show 0≤1-a by linarith)]
      have hcasq := mul_le_mul_of_nonneg_left hasq hc.le
      nlinarith
    filter_upwards [
      (tendsto_order.1 (secant_limit S hS (by linarith : 0<1+a) hb.ne.symm)).2 u hlim,
      secant_upper S O hstep hmono hb] with n hn hsec
    exact hsec.trans_lt hn

end Kucheriaviy
