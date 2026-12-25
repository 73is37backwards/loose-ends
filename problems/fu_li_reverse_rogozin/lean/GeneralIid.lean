module

public import problems.fu_li_reverse_rogozin.lean.LiftNoMode
public import problems.fu_li_reverse_rogozin.lean.ReverseRogozinMain
public import problems.fu_li_reverse_rogozin.lean.ALLogConcave

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory
open scoped ENNReal

/-- Sharp one-dimensional reverse Rogozin for arbitrary normalized log-concave
densities and n=m+1 independent identical inputs. No smoothness, attained mode,
strict positivity, bounded support or analytic premise is assumed. The density
form is intrinsic: every density domination constant C for the output law is
at least gammaPeak(m) times every input density value, hence times its essential
supremum. The exact constant is attained by one-sided exponential inputs. -/
theorem reverse_rogozin_iid_general (m:ℕ) {f:ℝ→ℝ} (hf:Measurable f)
    (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1) (hLC:LogConcave f)
    {C:ℝ} (hC:0≤C)
    (hdom:convCopies (densityMeasure f) m≤ENNReal.ofReal C • volume) :
    ∀ x, f x*gammaPeak m≤C :=
  lift_iid_no_mode m (fun d _C hC hbound=>reverse_rogozin_iid d m hC hbound) hf hn hi h1 hLC hC hdom

theorem reverse_rogozin_iid_measure (m:ℕ) {f:ℝ→ℝ} (hf:Measurable f)
    (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1) (hLC:LogConcave f)
    {C:ℝ} (hC:0≤C)
    (hdom:convCopies (densityMeasure f) m≤ENNReal.ofReal C • volume) :
    densityMeasure f≤ENNReal.ofReal (C/gammaPeak m) • volume := by
  apply density_domination_of_bound
  intro x
  exact (le_div_iff₀ (gammaPeak_pos m)).mpr (reverse_rogozin_iid_general m hf hn hi h1 hLC hC hdom x)

theorem gammaPeak_formula (m:ℕ) :
    gammaPeak m = (m:ℝ)^m * Real.exp (-(m:ℝ))/(m.factorial:ℝ) := by
  simp [gammaPeak,gamma]

/-- Every positive input peak occurs among exponential witnesses, for which the
exact gamma constant is a valid global upper bound of the output density. -/
theorem reverse_rogozin_iid_exponential_sharp (m:ℕ) {M:ℝ} (hM:0<M) :
    (densityMeasure (signedGamma 0 (1/M))≤ENNReal.ofReal M • volume) ∧
      signedGamma 0 (1/M) 0=M ∧
      convCopies (signedGammaLaw 0 (1/M)) m≤ENNReal.ofReal (M*gammaPeak m) • volume := by
  have ha:0<1/M := one_div_pos.mpr hM
  have hpk:gammaPeak 0=1 := by norm_num [gammaPeak,gamma]
  have hb (x:ℝ) : signedGamma 0 (1/M) x≤M := by
    have H:=signedGamma_bound 0 (1/M) x
    rwa [abs_of_pos ha,hpk,one_div_div,div_one] at H
  refine ⟨density_domination_of_bound hb,?_,?_⟩
  · rw [signedGamma_zero_pos ha]; norm_num
  · have H := convCopies_exp_peak m ha
    rw [H.1]
    apply density_domination_of_bound
    intro x
    have HH:=H.2.1 x
    rwa [div_div_eq_mul_div,div_one,mul_comm] at HH

end ReverseRogozin
#print axioms ReverseRogozin.reverse_rogozin_iid_general
#print axioms ReverseRogozin.reverse_rogozin_iid_measure
#print axioms ReverseRogozin.reverse_rogozin_iid_exponential_sharp
