module

public import problems.erdos_erdelyi_markov_gap.lean.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace MarkovGap

open Set Metric Complex
open scoped ComplexConjugate

noncomputable section

theorem positive_center {y:ℝ} (hy:0<y) (hy1:y<1) :
    ∃ w0:ℂ, w0≠0 ∧ joukowski w0=(y:ℂ)*I ∧ ‖w0‖<Real.exp (-3*y/8) := by
  let s := Real.sqrt (1+y^2)
  let t := (y+s)⁻¹
  have hs : s^2=1+y^2 := Real.sq_sqrt (by positivity)
  have hs1 : 1≤s := by
    dsimp [s]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg y])
  have ht : 0<t := by dsimp [t]; positivity
  have hsplus : 0<y+s := by positivity
  have he : t⁻¹-t=2*y := by
    dsimp [t]
    rw [inv_inv]
    field_simp
    nlinarith
  have hlog : Real.log (1+y) ≥ y/(1+y) := by
    have H := Real.log_le_sub_one_of_pos (show 0<(1+y)⁻¹ by positivity)
    rw [Real.log_inv] at H
    have heq : 1-(1+y)⁻¹=y/(1+y) := by field_simp; ring
    linarith
  have hlog' : Real.log (y+s) ≥ y/2 := by
    have hh := Real.log_le_log (show 0<1+y by positivity) (show 1+y≤y+s by linarith)
    have hfrac : y/2≤y/(1+y) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hte : t < Real.exp (-3*y/8) := by
    rw [← Real.exp_log ht]
    apply Real.exp_lt_exp.mpr
    dsimp [t]
    rw [Real.log_inv]
    linarith
  let w0 : ℂ := -I*(t:ℂ)
  have hw0 : w0≠0 := by
    dsimp [w0]; exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr ht.ne')
  have hwn : ‖w0‖=t := by
    simp [w0,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  refine ⟨w0,hw0,?_,hwn ▸ hte⟩
  have hI : I^2 = -(1:ℂ) := Complex.I_sq
  have htc : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht.ne'
  have hec : ((t:ℂ)⁻¹-(t:ℂ))=2*(y:ℂ) := by exact_mod_cast he
  unfold joukowski
  dsimp [w0]
  have hinv : (-I*(t:ℂ))⁻¹=I*(t:ℂ)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    calc
      (-I*(t:ℂ))*(I*(t:ℂ)⁻¹) = -(I^2)*((t:ℂ)*(t:ℂ)⁻¹) := by ring
      _ = 1 := by rw [hI,mul_inv_cancel₀ htc]; norm_num
  rw [hinv]
  calc
    _ = ((t:ℂ)⁻¹-(t:ℂ))*I/2 := by ring
    _ = (y:ℂ)*I := by rw [hec]; ring

theorem negative_center {y:ℝ} (hy:0<y) (hy1:y<1) :
    ∃ w0:ℂ, w0≠0 ∧ joukowski w0=-(y:ℂ)*I ∧ ‖w0‖<Real.exp (-3*y/8) := by
  obtain ⟨w0,hw0,hj,hn⟩ := positive_center hy hy1
  refine ⟨-w0,neg_ne_zero.mpr hw0,?_,by simpa using hn⟩
  have he : joukowski (-w0)=-(joukowski w0) := by unfold joukowski; rw [inv_neg]; ring
  rw [he,hj]
  ring

theorem center_circle {y r:ℝ} (hy:0<y) (hy1:y<1) (hr:0<r)
    {z0:ℂ} (hz0:z0=(y:ℂ)*I ∨ z0=-(y:ℂ)*I) :
    ∃ w0:ℂ, ∃ d:ℝ, 0<d ∧ ‖w0‖+d<1 ∧
      ∀ w:ℂ, ‖w-w0‖=d →
        w≠0 ∧ ‖w‖≤Real.exp (-3*y/8) ∧ ‖joukowski w-z0‖≤r*y/32 := by
  obtain ⟨w0,hw0,hj,hn⟩ : ∃ w0:ℂ, w0≠0 ∧ joukowski w0=z0 ∧
      ‖w0‖<Real.exp (-3*y/8) := by
    rcases hz0 with rfl|rfl
    · exact positive_center hy hy1
    · exact negative_center hy hy1
  have hExp : Real.exp (-3*y/8)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : ContinuousAt joukowski w0 :=
    (continuousAt_id.add (continuousAt_inv₀ hw0)).div_const _
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp hc (r*y/32) (by positivity)
  let d := min (ε/2) (min (‖w0‖/2) ((Real.exp (-3*y/8)-‖w0‖)/2))
  have hd : 0<d := by
    dsimp [d]
    apply lt_min (by positivity)
    exact lt_min (by positivity [norm_pos_iff.mpr hw0]) (by linarith)
  have hdε : d≤ε/2 := min_le_left _ _
  have hdw : d≤‖w0‖/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d≤(Real.exp (-3*y/8)-‖w0‖)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨w0,d,hd,by linarith,?_⟩
  intro w hw
  have hne : w≠0 := by
    intro he
    rw [he,zero_sub,norm_neg] at hw
    linarith [norm_pos_iff.mpr hw0]
  have hnorm : ‖w‖≤Real.exp (-3*y/8) := by
    have H := norm_add_le (w-w0) w0
    rw [sub_add_cancel,hw] at H
    linarith
  have hdist : dist w w0<ε := by rw [dist_eq,hw]; linarith
  have hh := hclose hdist
  rw [dist_eq,hj] at hh
  exact ⟨hne,hnorm,hh.le⟩

end
end MarkovGap
