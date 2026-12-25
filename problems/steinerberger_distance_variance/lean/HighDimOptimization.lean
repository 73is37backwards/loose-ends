module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DistanceVariance.HighDimProfile
open Real Set Filter MeasureTheory
open scoped Topology

/-- Truncation constant for the exponential radial profile. -/
def Z (L : ℝ) : ℝ := 1 - exp (-L)
def eta (L : ℝ) : ℝ := 1 - L / (exp L - 1)
def varianceT (L : ℝ) : ℝ := 1 - L^2 * exp L / (exp L - 1)^2
def profile (L : ℝ) : ℝ := -log (Z L) - eta L + varianceT L
def bracket (L : ℝ) : ℝ := L * (exp L + 1) / (exp L - 1) - 3

private lemma exp_sub_one_pos {L : ℝ} (h : 0 < L) : 0 < exp L - 1 := by
  exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr h)

private lemma Z_pos {L : ℝ} (h : 0 < L) : 0 < Z L := by
  exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr h))

lemma profile_simplify (L : ℝ) :
    profile L = -log (Z L) + L/(exp L-1) - L^2*exp L/(exp L-1)^2 := by
  unfold profile eta varianceT; ring

lemma hasDerivAt_bracket {L : ℝ} (hL : 0 < L) :
    HasDerivAt bracket ((exp L^2 - 1 - 2*L*exp L)/(exp L-1)^2) L := by
  have hex := hasDerivAt_exp L
  have hden := hex.sub_const 1
  have hnum := (hasDerivAt_id L).mul (hex.add_const 1)
  have H := (hnum.div hden (exp_sub_one_pos hL).ne').sub_const 3
  convert H using 1
  · rfl
  · change (exp L^2-1-2*L*exp L)/(exp L-1)^2 =
      ((1*(exp L+1)+L*exp L)*(exp L-1)-L*(exp L+1)*exp L)/(exp L-1)^2
    ring

lemma deriv_bracket_pos {L : ℝ} (hL : 0 < L) : 0 < deriv bracket L := by
  rw [(hasDerivAt_bracket hL).deriv]
  apply div_pos _ (sq_pos_of_pos (exp_sub_one_pos hL))
  have H := (Real.self_lt_sinh_iff).mpr hL
  rw [Real.sinh_eq, Real.exp_neg] at H
  have H' : 2*L*exp L < exp L^2-1 := by
    have H'' := mul_lt_mul_of_pos_right H (exp_pos L)
    field_simp [(exp_pos L).ne'] at H''
    nlinarith
  linarith

lemma bracket_cont : ContinuousOn bracket (Ioi 0) := by
  intro L h
  exact (hasDerivAt_bracket h).continuousAt.continuousWithinAt

lemma bracket_strictMono : StrictMonoOn bracket (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) bracket_cont fun _ h ↦
    deriv_bracket_pos (interior_subset h)

lemma bracket_one_neg : bracket 1 < 0 := by
  have H : 2 < exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
  unfold bracket
  apply sub_neg.mpr
  rw [div_lt_iff₀ (by linarith : 0 < exp 1-1)]
  linarith

lemma bracket_three_pos : 0 < bracket 3 := by
  unfold bracket
  apply sub_pos.mpr
  rw [lt_div_iff₀ (exp_sub_one_pos (by norm_num : (0:ℝ)<3))]
  linarith

lemma bracket_has_root : ∃! L : ℝ, 0 < L ∧ bracket L = 0 := by
  have hsubset : Icc (1:ℝ) 3 ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hc := bracket_cont.mono hsubset
  have H := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 3) hc
  obtain ⟨L,hL,hzero⟩ := H (show (0:ℝ) ∈ Icc (bracket 1) (bracket 3) from ⟨bracket_one_neg.le,bracket_three_pos.le⟩)
  refine ⟨L, ⟨hsubset hL, hzero⟩, ?_⟩
  intro t ht
  exact bracket_strictMono.injOn ht.1 (hsubset hL) (ht.2.trans hzero.symm)

lemma tanh_half (L : ℝ) : tanh (L/2) = (exp L-1)/(exp L+1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have H : exp L = exp (L/2)*exp (L/2) := by rw [← Real.exp_add]; congr 1; ring
  rw [H]
  field_simp [(exp_pos (L/2)).ne']

lemma bracket_zero_iff {L : ℝ} (hL : 0 < L) :
    bracket L = 0 ↔ L = 3*tanh (L/2) := by
  rw [tanh_half, bracket, sub_eq_zero, div_eq_iff (exp_sub_one_pos hL).ne']
  have hp : exp L+1 ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hp]

theorem positive_root_unique : ∃! L : ℝ, 0 < L ∧ L = 3*tanh (L/2) := by
  obtain ⟨L,hL,hu⟩ := bracket_has_root
  refine ⟨L, ⟨hL.1,(bracket_zero_iff hL.1).mp hL.2⟩,
    fun x hx ↦ hu x ⟨hx.1,(bracket_zero_iff hx.1).mpr hx.2⟩⟩

lemma hasDerivAt_profile {L : ℝ} (hL : 0 < L) :
    HasDerivAt profile (L*exp L/(exp L-1)^2 * bracket L) L := by
  have hex := hasDerivAt_exp L
  have hne := (exp_sub_one_pos hL).ne'
  have hZ : HasDerivAt Z (exp (-L)) L := by
    have H := ((hasDerivAt_exp (-L)).comp L (hasDerivAt_id L).neg).const_sub 1
    convert H using 1
    · rfl
    · ring
  have Hlog := (hZ.log (Z_pos hL).ne').neg
  have Hlin := (hasDerivAt_id L).div (hex.sub_const 1) hne
  have Hquad := (((hasDerivAt_id L).pow 2).mul hex).div ((hex.sub_const 1).pow 2) (pow_ne_zero _ hne)
  have H := (Hlog.add Hlin).sub Hquad
  convert H using 1
  · funext x; exact profile_simplify x
  · change L*exp L/(exp L-1)^2*bracket L =
      -(exp (-L)/Z L) + (1*(exp L-1)-L*exp L)/(exp L-1)^2 -
        (((2*L^(2-1)*1*exp L+L^2*exp L)*(exp L-1)^2 -
            L^2*exp L*(2*(exp L-1)^(2-1)*exp L))/((exp L-1)^2)^2)
    simp only [bracket, Real.exp_neg, Z]
    have Hp := (exp_pos L).ne'
    have hz : 1 - (exp L)⁻¹ ≠ 0 := by
      intro h; apply hne; field_simp [Hp] at h; linarith
    field_simp [Hp,hne,hz]
    ring

lemma profile_cont : ContinuousOn profile (Ioi 0) := fun _ h ↦
  (hasDerivAt_profile h).continuousAt.continuousWithinAt

lemma profile_strictAnti {L : ℝ} (hL : 0<L) (hroot : bracket L = 0) :
    StrictAntiOn profile (Ioc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact profile_cont.mono (fun _ hx ↦ hx.1)
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_profile hx.1).deriv]
    have hb : bracket x < 0 := by rw [← hroot]; exact bracket_strictMono hx.1 hL hx.2
    exact mul_neg_of_pos_of_neg (div_pos (mul_pos hx.1 (exp_pos x)) (sq_pos_of_pos (exp_sub_one_pos hx.1))) hb

lemma profile_strictMono {L : ℝ} (hL : 0<L) (hroot : bracket L = 0) :
    StrictMonoOn profile (Ici L) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact profile_cont.mono (fun _ hx ↦ hL.trans_le hx)
  · intro x hx
    rw [interior_Ici] at hx
    have hx' := hL.trans hx
    rw [(hasDerivAt_profile hx').deriv]
    have hb : 0 < bracket x := by rw [← hroot]; exact bracket_strictMono hL hx' hx
    exact mul_pos (div_pos (mul_pos hx' (exp_pos x)) (sq_pos_of_pos (exp_sub_one_pos hx'))) hb

theorem profile_strict_min {L : ℝ} (hL : 0<L) (hroot : L = 3*tanh (L/2)) :
    ∀ x:ℝ, 0<x → x≠L → profile L < profile x := by
  have hr := (bracket_zero_iff hL).mpr hroot
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact profile_strictAnti hL hr ⟨hx,hlt.le⟩ ⟨hL,le_rfl⟩ hlt
  · exact profile_strictMono hL hr le_rfl hgt.le hgt

#print axioms positive_root_unique
#print axioms profile_strict_min

lemma profile_exp_neg (L : ℝ) (hL : 0 < L) :
    profile L = -log (Z L) + (L*exp (-L))/Z L - (L^2*exp (-L))/(Z L)^2 := by
  rw [profile_simplify, Z, Real.exp_neg]
  have he := (exp_pos L).ne'
  have hn := (exp_sub_one_pos hL).ne'
  have hz : (1 - (exp L)⁻¹) ≠ 0 := by
    intro h; apply hn; field_simp [he] at h; linarith
  field_simp [he,hn,hz]

/-- At the ball endpoint, the profile continuously extends to zero. -/
theorem profile_tendsto_zero : Tendsto profile atTop (𝓝 0) := by
  have hZ : Tendsto Z atTop (𝓝 1) := by
    change Tendsto (fun x : ℝ ↦ 1-exp (-x)) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hlog : Tendsto (fun x ↦ -log (Z x)) atTop (𝓝 0) := by
    simpa using ((Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hZ).neg
  have h1 : Tendsto (fun x ↦ (x*exp (-x))/Z x) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ ↦ x*exp (-x)) / Z) atTop (𝓝 0)
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div hZ one_ne_zero
  have h2 : Tendsto (fun x ↦ (x^2*exp (-x))/(Z x)^2) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ ↦ x^2*exp (-x)) / fun x ↦ Z x ^ 2) atTop (𝓝 0)
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div (hZ.pow 2) (pow_ne_zero _ one_ne_zero)
  have H := (hlog.add h1).sub h2
  simp only [add_zero, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (profile_exp_neg x hx).symm

theorem profile_min_below_ball {p : ℝ} (hp : 0<p) (hroot : p = 3*tanh (p/2)) :
    profile p < 0 := by
  have hr := (bracket_zero_iff hp).mpr hroot
  have hmono := profile_strictMono hp hr
  have h1 : profile p < profile (p+1) := hmono le_rfl (by linarith : p≤p+1) (by linarith)
  have h2 : profile (p+1) ≤ 0 := by
    apply ge_of_tendsto profile_tendsto_zero
    filter_upwards [eventually_ge_atTop (p+1)] with x hx
    exact hmono.monotoneOn (by linarith : p≤p+1) (by linarith : p≤x) hx
  exact h1.trans_le h2

/-- A positive gap outside every neighborhood of the unique minimum, uniformly on
the entire positive axis; in particular this separation controls arbitrarily large L. -/
theorem profile_separated_min {p : ℝ} (hp : 0<p) (hroot : p = 3*tanh (p/2)) :
    ∀ ε > 0, ∃ c > 0, ∀ y > 0, ε ≤ |y-p| → profile p+c ≤ profile y := by
  intro ε he
  let l := max (p-ε) (p/2)
  let r := p+ε
  have hl : 0<l := (half_pos hp).trans_le (le_max_right _ _)
  have hlp : l<p := max_lt (by linarith) (by linarith)
  have hrp : p<r := by dsimp [r]; linarith
  have hr : 0<r := hp.trans hrp
  have ha := profile_strict_min hp hroot l hl (ne_of_lt hlp)
  have hb := profile_strict_min hp hroot r hr (ne_of_gt hrp)
  let c := min (profile l-profile p) (profile r-profile p)
  refine ⟨c, lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), ?_⟩
  intro y hy hd
  have hzero := (bracket_zero_iff hp).mpr hroot
  rcases le_abs.mp hd with hleft | hright
  · have hre : r≤y := by dsimp [r]; linarith
    have H := (profile_strictMono hp hzero).monotoneOn hrp.le (hrp.le.trans hre) hre
    linarith [show c≤profile r-profile p from min_le_right _ _]
  · have hle : y≤l := by
      exact (show y≤p-ε by linarith).trans (le_max_left _ _)
    have H := (profile_strictAnti hp hzero).antitoneOn ⟨hy, hle.trans hlp.le⟩ ⟨hl,hlp.le⟩ hle
    linarith [show c≤profile l-profile p from min_le_left _ _]

#print axioms profile_min_below_ball
#print axioms profile_separated_min

/-- Exact normalization of the truncated exponential density on [0,L]. -/
theorem truncExp_integral (L : ℝ) : (∫ t in (0:ℝ)..L, exp (-t)) = Z L := by
  have H (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -exp (-x)) (exp (-t)) t := by
    have H := ((hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg
    convert H using 1
    · rfl
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ H x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ exp (-x))).intervalIntegrable _ _)]
  simp [Z]
  ring

theorem truncExp_first_raw (L : ℝ) :
    (∫ t in (0:ℝ)..L, t*exp (-t)) = 1-(L+1)*exp (-L) := by
  have H (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -(x+1)*exp (-x)) (t*exp (-t)) t := by
    have h := (((hasDerivAt_id t).add_const 1).neg).mul ((hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    convert h using 1
    · rfl
    · change t*exp (-t) = (-1)*exp (-t) + (-(t+1))*(exp (-t)*(-1))
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ H x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ x*exp (-x))).intervalIntegrable _ _)]
  simp
  ring

theorem truncExp_second_raw (L : ℝ) :
    (∫ t in (0:ℝ)..L, t^2*exp (-t)) = 2-(L^2+2*L+2)*exp (-L) := by
  have H (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -(x^2+2*x+2)*exp (-x)) (t^2*exp (-t)) t := by
    have hpoly := (((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul 2)).add_const 2
    have h := hpoly.neg.mul ((hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    convert h using 1
    · rfl
    · change t^2*exp (-t) =
        -(2*t^(2-1)*1+2*1)*exp (-t) + (-(t^2+2*t+2))*(exp (-t)*(-1))
      norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ H x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ x^2*exp (-x))).intervalIntegrable _ _)]
  simp
  ring

def truncMoment (k : ℕ) (L : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..L, t^k * exp (-t))/Z L

theorem truncMoment_one {L : ℝ} (hL : 0 < L) :
    truncMoment 1 L = eta L := by
  unfold truncMoment eta
  simp only [pow_one]
  rw [truncExp_first_raw, Z, Real.exp_neg]
  have he := (exp_pos L).ne'
  have hn := (exp_sub_one_pos hL).ne'
  have hz : (1 - (exp L)⁻¹) ≠ 0 := by
    intro h; apply hn; field_simp [he] at h; linarith
  field_simp [he,hn,hz]
  ring

theorem truncMoment_variance {L : ℝ} (hL : 0 < L) :
    truncMoment 2 L - (truncMoment 1 L)^2 = varianceT L := by
  rw [truncMoment_one hL, truncMoment, truncExp_second_raw, eta, varianceT, Z, Real.exp_neg]
  have he := (exp_pos L).ne'
  have hn := (exp_sub_one_pos hL).ne'
  have hz : (1 - (exp L)⁻¹) ≠ 0 := by
    intro h; apply hn; field_simp [he] at h; linarith
  field_simp [he,hn,hz]
  ring

/-- The profile is literally minus log-normalization minus mean plus variance of
the normalized truncated exponential density. -/
theorem profile_integral_moments {L : ℝ} (hL : 0<L) :
    profile L = -log (Z L) - truncMoment 1 L +
      (truncMoment 2 L-(truncMoment 1 L)^2) := by
  rw [truncMoment_variance hL, truncMoment_one hL]
  rfl

#print axioms truncExp_integral
#print axioms profile_integral_moments

/-- Stable minimization under uniform errors on a domain. Separation from the minimum,
including as the parameter tends to infinity, is required, not just pointwise uniqueness. -/
theorem uniform_minimizers_tendsto
    {g : ℕ → ℝ → ℝ} {profile : ℝ → ℝ} {err x : ℕ → ℝ} {δ p : ℝ}
    (hp : δ ≤ p)
    (hx : ∀ᶠ n in atTop, δ ≤ x n)
    (hmin : ∀ᶠ n in atTop, g n (x n) ≤ g n p)
    (hglobal : ∀ y, δ ≤ y → profile p ≤ profile y)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ y ≥ δ, ε ≤ |y-p| → profile p+c ≤ profile y)
    (herror : ∀ᶠ n in atTop, ∀ y ≥ δ, |g n y - profile y| ≤ err n)
    (hlim : Tendsto err atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 p) ∧ Tendsto (fun n ↦ g n (x n)) atTop (𝓝 (profile p)) := by
  have H : ∀ᶠ n in atTop, profile p ≤ profile (x n) ∧
      profile (x n) ≤ profile p + 2*err n := by
    filter_upwards [hx,hmin,herror] with n hn hm he
    have H₁ := abs_le.mp (he (x n) hn)
    have H₂ := abs_le.mp (he p hp)
    exact ⟨hglobal _ hn, by linarith⟩
  have h2 : Tendsto (fun n ↦ 2*err n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  constructor
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨c,hc,hgap⟩ := hsep ε hε
    filter_upwards [H,hx,(tendsto_order.1 h2).2 c hc] with n hn hdom he
    rw [Real.dist_eq]
    by_contra! hbad
    have hh := hgap (x n) hdom hbad
    linarith [hn.2]
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [H,hx,herror,hmin,(tendsto_order.1 hlim).2 ε hε] with n hn hdom herr hmin' he
    rw [Real.dist_eq, abs_lt]
    have Hx := abs_le.mp (herr (x n) hdom)
    have Hp := abs_le.mp (herr p hp)
    constructor <;> linarith [hn.1]

/-- The order-d^{-3} uniform remainder for V converts to an order-d^{-1} uniform
remainder for the d²-scaled coefficient and therefore controls genuine optimizers.
The expansion and eventual lower bound on the radii profile are explicit hypotheses. -/
theorem variance_uniform_argmin
    {V : ℕ → ℝ → ℝ} {profile : ℝ → ℝ} {x : ℕ → ℝ}
    {δ p C : ℝ} (hp : δ ≤ p)
    (hx : ∀ᶠ n in atTop, δ ≤ x n)
    (hmin : ∀ᶠ n in atTop, V n (x n) ≤ V n p)
    (hglobal : ∀ y, δ ≤ y → profile p ≤ profile y)
    (hsep : ∀ ε>0, ∃ c>0, ∀ y ≥ δ, ε ≤ |y-p| → profile p+c ≤ profile y)
    (hexp : ∀ᶠ n in atTop, ∀ y ≥ δ,
      |V n y - 1/(2*(n:ℝ)) - ((7:ℝ)/16+profile y)/(n:ℝ)^2| ≤ C/(n:ℝ)^3) :
    Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun n : ℕ ↦ (n:ℝ)^2 * (V n (x n)-1/(2*(n:ℝ))))
        atTop (𝓝 ((7:ℝ)/16+profile p)) := by
  let g (n : ℕ) (y : ℝ) := (n:ℝ)^2*(V n y-1/(2*(n:ℝ))) - 7/16
  let err (n : ℕ) := C/(n:ℝ)
  have he : Tendsto err atTop (𝓝 0) := by
    unfold err
    simp only [div_eq_mul_inv]
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hevent : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hm : ∀ᶠ n in atTop, g n (x n) ≤ g n p := by
    filter_upwards [hmin] with n hn
    dsimp [g]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hn _) (sq_nonneg _)) _
  have hb : ∀ᶠ n in atTop, ∀ y ≥ δ, |g n y-profile y| ≤ err n := by
    filter_upwards [hevent,hexp] with n hn he
    intro y hy
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hs : g n y-profile y = (n:ℝ)^2*(V n y-1/(2*(n:ℝ))-((7:ℝ)/16+profile y)/(n:ℝ)^2) := by
      unfold g; field_simp [hn'.ne']; ring
    rw [hs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (n:ℝ)^2*(C/(n:ℝ)^3) := mul_le_mul_of_nonneg_left (he y hy) (sq_nonneg _)
      _ = err n := by unfold err; field_simp [hn'.ne']
  obtain ⟨ha,hv⟩ := uniform_minimizers_tendsto hp hx hm hglobal hsep hb he
  refine ⟨ha,?_⟩
  have hv' := (tendsto_const_nhds (x := (7:ℝ)/16)).add hv
  convert hv' using 1
  funext n
  dsimp [g]
  ring

#print axioms variance_uniform_argmin

/-- Conditional conclusion for actual optimizing radii: the only analytic inputs
not proved in this theorem are the eventual lower bound, minimization property,
and uniform asymptotic expansion stated as hypotheses. There is no boundedness
above assumption on the moving profile L_d. -/
theorem actual_optimizer_limit_from_uniform_expansion
    {V : ℕ → ℝ → ℝ} {x : ℕ → ℝ} {δ p C : ℝ}
    (hδ : 0<δ) (hp : δ≤p) (hroot : p=3*tanh (p/2))
    (hx : ∀ᶠ n in atTop, δ≤x n)
    (hmin : ∀ᶠ n in atTop, V n (x n)≤V n p)
    (hexp : ∀ᶠ n in atTop, ∀ y≥δ,
      |V n y-1/(2*(n:ℝ))-((7:ℝ)/16+profile y)/(n:ℝ)^2|≤C/(n:ℝ)^3) :
    Tendsto x atTop (𝓝 p) ∧ Tendsto
      (fun n : ℕ ↦ (n:ℝ)^2*(V n (x n)-1/(2*(n:ℝ))))
      atTop (𝓝 ((7:ℝ)/16+profile p)) := by
  have hp0 := hδ.trans_le hp
  apply variance_uniform_argmin hp hx hmin _ _ hexp
  · intro y hy
    by_cases h : y=p
    · simp [h]
    · exact (profile_strict_min hp0 hroot y (hδ.trans_le hy) h).le
  · intro ε he
    obtain ⟨c,hc,H⟩ := profile_separated_min hp0 hroot ε he
    exact ⟨c,hc,fun y hy ↦ H y (hδ.trans_le hy)⟩

#print axioms actual_optimizer_limit_from_uniform_expansion
/-- The moment comparison in paper §5 implies a strictly positive lower bound on
all optimizing profile lengths. The bound is uniform as the dimension tends to infinity. -/
theorem profile_length_lower_bound {L d C : ℝ} (hL : 0<L) (hd : 0<d)
    (h : exp (-2*log (exp L-1)/d) ≤ 1+C/d) :
    log (1+exp (-C/2)) ≤ L := by
  have H := (Real.add_one_le_exp (-2*log (exp L-1)/d)).trans h
  have H1 : -C/2 ≤ log (exp L-1) := by
    have H2 : (-2*log (exp L-1))/d ≤ C/d := by linarith
    have H3 := (div_le_div_iff_of_pos_right hd).mp H2
    linarith
  have hpos : 0<exp L-1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hL)
  have he := Real.exp_monotone H1
  rw [Real.exp_log hpos] at he
  have H2 : 1 + exp (-C/2) ≤ exp L := by linarith
  have H3 := Real.log_le_log (by positivity : 0<1+exp (-C/2)) H2
  rwa [Real.log_exp] at H3

/-- The exact rpow form of the same lower-radius estimate in the manuscript. -/
theorem profile_length_lower_bound_rpow {L d C : ℝ} (hL : 0<L) (hd : 0<d)
    (h : (exp L-1) ^ ((-2:ℝ)/d) ≤ 1+C/d) :
    log (1+exp (-C/2)) ≤ L := by
  apply profile_length_lower_bound hL hd
  have hpos : 0<exp L-1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hL)
  rw [Real.rpow_def_of_pos hpos] at h
  convert h using 2; ring

/-- Choose a positive domain cutoff that also contains the fixed optimizer p. -/
theorem eventually_profile_length_cutoff {x : ℕ → ℝ} {C p : ℝ} (hp : 0<p)
    (hx : ∀ᶠ n in atTop, 0<x n)
    (hm : ∀ᶠ n in atTop, (exp (x n)-1)^((-2:ℝ)/(n:ℝ)) ≤ 1+C/(n:ℝ)) :
    ∃ δ > 0, δ≤p ∧ ∀ᶠ n in atTop, δ≤x n := by
  let δ := min p (log (1+exp (-C/2)))
  have hlog : 0<log (1+exp (-C/2)) := Real.log_pos (by linarith [Real.exp_pos (-C/2)])
  refine ⟨δ, lt_min hp hlog, min_le_left _ _, ?_⟩
  filter_upwards [hx,hm,eventually_gt_atTop (0:ℕ)] with n hn hm' hn'
  have hn'' : 0<(n:ℝ) := by exact_mod_cast hn'
  exact (min_le_right _ _).trans (profile_length_lower_bound_rpow hn hn'' hm')

#print axioms eventually_profile_length_cutoff

end DistanceVariance.HighDimProfile

