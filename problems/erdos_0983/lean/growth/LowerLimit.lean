module
public import problems.erdos_0983.lean.growth.LowerScalar
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- For any target exponent below 1/4, the fixed parameters have simultaneous
strict counting and random-subset margins whenever the critical ratio exceeds 1. -/
theorem lower_parameter_choice {a gam : ℝ} (ha : 0<a) (ha' : a<1/4) (hgam : 1<gam) :
    ∃ lam η ε : ℝ, 0<lam ∧ 0<η ∧ η<1 ∧ 0<ε ∧
      ε+lam/(2*gam)<1 ∧ ε+((1+η)/lam+ε)+lam*a<1 := by
  let η := min (1/2:ℝ) (min ((gam-1)/2) ((1/(4*a)-1)/2))
  have hg : 0<gam := by linarith
  have ha4 : 0<4*a := by positivity
  have hη : 0<η := by
    apply lt_min (by norm_num)
    apply lt_min (by linarith)
    have H := (lt_div_iff₀ ha4).mpr (show (1:ℝ)* (4*a)<1 by linarith)
    linarith
  have hη1 : η<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηgam : η≤(gam-1)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηa : η≤(1/(4*a)-1)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let lam := 2*(1+η)
  have hlam : 0<lam := by dsimp [lam]; positivity
  have H1 : lam/(2*gam)<1 := by
    apply (div_lt_iff₀ (by positivity : 0<2*gam)).mpr
    dsimp [lam]
    linarith
  have H2 : (1+η)/lam+lam*a<1 := by
    have H : (1+η)/lam=1/2 := by dsimp [lam]; field_simp [show 1+η≠0 by linarith]
    rw [H]
    have J := (le_div_iff₀ ha4).mp (show 2*η+1≤1/(4*a) by linarith only [hηa])
    dsimp [lam]
    nlinarith only [J,mul_pos ha hη]
  let ε := min ((1-lam/(2*gam))/2) ((1-((1+η)/lam+lam*a))/4)
  have hε : 0<ε := lt_min (by linarith) (by linarith)
  have hε1 : ε≤(1-lam/(2*gam))/2 := min_le_left _ _
  have hε2 : ε≤(1-((1+η)/lam+lam*a))/4 := min_le_right _ _
  exact ⟨lam,η,ε,hlam,hη,hη1,hε,by linarith,by linarith⟩

/-- The floor in the radius is harmless: strict integer lower bound yields
a strictly larger logarithmic scale than the target exponent. -/
theorem lower_radius_strict_log {a X S : ℝ} {F : ℕ} (_hx : 0<X)
    (hF : lowerRadius a X S<F) :
    a*S^2/X < log (F:ℝ) := by
  have H := Nat.lt_floor_add_one (exp (a*S^2/X))
  have HR : ((lowerRadius a X S:ℕ):ℝ)+1≤(F:ℝ) := by exact_mod_cast hF
  have H' : exp (a*S^2/X)<(F:ℝ) := H.trans_le HR
  exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (a*S^2/X)])).mpr H'

/-- The normalized logarithmic lower bound, stated without a liminf convention. -/
theorem lower_radius_normalized_eventual {S : ℕ→ℝ} {F : ℕ→ℕ} {a : ℝ}
    (hSt : Tendsto S atTop atTop)
    (hF : ∀ᶠ n in atTop, lowerRadius a (X n) (S n)<F n) :
    ∀ᶠ n in atTop, a < log (F n:ℝ)/H S n := by
  filter_upwards [hF,X_tendsto.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0] with n hn hx hs
  have J := lower_radius_strict_log hx hn
  apply (lt_div_iff₀ (show 0<H S n by dsimp [H]; positivity)).mpr
  dsimp [H]
  simpa only [mul_div_assoc] using J

#print axioms lower_parameter_choice
#print axioms lower_radius_normalized_eventual
end Erdos983Intermediate.Growth
