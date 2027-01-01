module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

@[expose] public section

namespace MarkovGap

open Set Metric Complex Bornology
open scoped ComplexConjugate

noncomputable section

def blaschke (w0 w : ℂ) : ℂ := (w-w0)/(1-conj w0*w)

theorem blaschke_squared_difference (w0 w : ℂ) :
    ‖1-conj w0*w‖^2 - ‖w-w0‖^2 = (1-‖w0‖^2)*(1-‖w‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem blaschke_denom_ne {w0 w : ℂ} (h0:‖w0‖<1) (hw:‖w‖≤1) :
    1-conj w0*w ≠ 0 := by
  intro h
  have he : conj w0*w=1 := by exact (sub_eq_zero.mp h).symm
  have hn := congrArg norm he
  rw [norm_mul,Complex.norm_conj,norm_one] at hn
  have hlt : ‖w0‖*‖w‖<1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt h0
  linarith

theorem blaschke_unit {w0 w : ℂ} (h0 : ‖w0‖<1) (hw:‖w‖=1) :
    ‖blaschke w0 w‖=1 := by
  have h := blaschke_squared_difference w0 w
  rw [hw] at h
  have he : ‖w-w0‖=‖1-conj w0*w‖ := by
    nlinarith [norm_nonneg (w-w0),norm_nonneg (1-conj w0*w)]
  rw [blaschke,norm_div,he,div_self (norm_ne_zero_iff.mpr (blaschke_denom_ne h0 hw.le))]

theorem blaschke_inside {w0 w : ℂ} (h0 : ‖w0‖<1) (hw:‖w‖<1) :
    ‖blaschke w0 w‖<1 := by
  have h := blaschke_squared_difference w0 w
  have hp : 0 < (1-‖w0‖^2)*(1-‖w‖^2) := by
    apply mul_pos <;> nlinarith [norm_nonneg w0,norm_nonneg w]
  have hlt : ‖w-w0‖ < ‖1-conj w0*w‖ := by
    by_contra! hh
    nlinarith [norm_nonneg (w-w0),norm_nonneg (1-conj w0*w)]
  rw [blaschke,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (blaschke_denom_ne h0 hw.le))).mpr hlt

theorem blaschke_inner_lower {w0 w : ℂ} (h0 : ‖w0‖<1)
    (hw : ‖w‖≤1) {d:ℝ} (hd:0<d) (hdw : ‖w-w0‖=d) :
    d/2 ≤ ‖blaschke w0 w‖ := by
  have hden : 0<‖1-conj w0*w‖ := norm_pos_iff.mpr (blaschke_denom_ne h0 hw)
  have hle : ‖1-conj w0*w‖≤2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖conj w0*w‖ := norm_sub_le _ _
      _ = 1+‖w0‖*‖w‖ := by rw [norm_one,norm_mul,Complex.norm_conj]
      _ ≤ 2 := by nlinarith [mul_le_of_le_one_right (norm_nonneg w0) hw]
  rw [blaschke,norm_div,hdw]
  exact div_le_div_of_nonneg_left hd.le hden hle

theorem blaschke_uniform_circle {w0 : ℂ} (h0 : ‖w0‖<1)
    {a:ℝ} (ha0:0<a) (ha1:a<1) :
    ∃ q:ℝ, 0<q ∧ q<1 ∧ ∀ w:ℂ, ‖w‖=a → ‖blaschke w0 w‖≤q := by
  let S := sphere (0:ℂ) a
  have hc : IsCompact S := isCompact_sphere _ _
  have hn : S.Nonempty := ⟨(a:ℂ),by simp [S,ha0.le]⟩
  have hcont : ContinuousOn (fun w:ℂ=>‖blaschke w0 w‖) S := by
    apply ContinuousOn.norm
    unfold blaschke
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro w hw
    exact blaschke_denom_ne h0 (by
      have hh : ‖w‖=a := by simpa [S,mem_sphere,dist_zero_right] using hw
      rw [hh]; exact ha1.le)
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn hn hcont
  have hw' : ‖w‖=a := by simpa [S,mem_sphere,dist_zero_right] using hw
  have hlt := blaschke_inside h0 (hw' ▸ ha1)
  let q := (1+‖blaschke w0 w‖)/2
  have hq : 0<q := by dsimp [q]; positivity
  have hq' : q<1 := by dsimp [q]; linarith
  refine ⟨q,hq,hq',?_⟩
  intro z hz
  have hz' : z∈S := by simpa [S,mem_sphere,dist_zero_right] using hz
  exact (hmax hz').trans (by dsimp [q]; linarith)

/-- A small-circle damping bound propagates to the whole outside annulus by
the complex maximum modulus principle applied to the Blaschke quotient. -/
theorem blaschke_propagate {F : Polynomial ℂ} {w0 : ℂ}
    (h0 : ‖w0‖<1) {d:ℝ} (hd:0<d) (k:ℕ)
    (houter : ∀ w:ℂ, ‖w‖=1 → ‖F.eval w‖≤1)
    (hinner : ∀ w:ℂ, ‖w-w0‖=d → ‖F.eval w‖≤(d/2)^k)
    {w:ℂ} (hw:‖w‖<1) (hwd:d<‖w-w0‖) :
    ‖F.eval w‖ ≤ ‖blaschke w0 w‖^k := by
  let U := ball (0:ℂ) 1 ∩ (closedBall w0 d)ᶜ
  have hcl : closure U ⊆ closedBall (0:ℂ) 1 ∩ (ball w0 d)ᶜ := by
    apply closure_minimal
    · intro z hz
      have hz1 : z∈ball (0:ℂ) 1 := hz.1
      have hz2 : z∉closedBall w0 d := hz.2
      exact ⟨ball_subset_closedBall hz1,fun hz' => hz2 (ball_subset_closedBall hz')⟩
    · exact isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hout (z:ℂ) (hz:z∈closure U) : ‖z‖≤1 := by
    have hh := (hcl hz).1
    simpa [mem_closedBall,dist_zero_right] using hh
  have hin (z:ℂ) (hz:z∈closure U) : d≤‖z-w0‖ := by
    have hh := (hcl hz).2
    simpa [mem_ball,dist_eq] using hh
  have hn (z:ℂ) (hz:z∈closure U) : z≠w0 := by
    intro he
    have hh := hin z hz
    rw [he,sub_self,norm_zero] at hh
    linarith
  have hb (z:ℂ) (hz:z∈closure U) : blaschke w0 z≠0 :=
    div_ne_zero (sub_ne_zero.mpr (hn z hz)) (blaschke_denom_ne h0 (hout z hz))
  let G := fun z:ℂ => F.eval z/(blaschke w0 z)^k
  have hdG : DifferentiableOn ℂ G (closure U) := by
    intro z hz
    have hb' : DifferentiableAt ℂ (blaschke w0) z := by
      unfold blaschke
      have hdDen : DifferentiableAt ℂ (fun z:ℂ => 1-conj w0*z) z := by fun_prop
      exact (differentiableAt_id.sub_const _).div hdDen
        (blaschke_denom_ne h0 (hout z hz))
    exact (F.differentiableAt.div (hb'.pow k) (pow_ne_zero _ (hb z hz))).differentiableWithinAt
  have hfront : ∀ z∈frontier U, ‖G z‖≤1 := by
    intro z hz
    have hzc : z∈closure U := frontier_subset_closure hz
    have hsplit : z∈frontier (ball (0:ℂ) 1) ∪ frontier ((closedBall w0 d)ᶜ) :=
      by
        rcases frontier_inter_subset _ _ hz with h|h
        · exact Or.inl h.1
        · exact Or.inr h.2
    have hF : ‖F.eval z‖ ≤ ‖blaschke w0 z‖^k := by
      rcases hsplit with hz'|hz'
      · have hh := frontier_ball_subset_sphere hz'
        have he : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hh
        rw [blaschke_unit h0 he,one_pow]
        exact houter z he
      · rw [frontier_compl] at hz'
        have hh := frontier_closedBall_subset_sphere hz'
        have he : ‖z-w0‖=d := by simpa [mem_sphere,dist_eq] using hh
        exact (hinner z he).trans (pow_le_pow_left₀ (by positivity)
          (blaschke_inner_lower h0 (hout z hzc) hd he) _)
    have hpos : 0<‖blaschke w0 z‖^k := by positivity [norm_pos_iff.mpr (hb z hzc)]
    unfold G
    rw [norm_div,norm_pow]
    exact (div_le_one hpos).mpr hF
  have hbU : IsBounded U := isBounded_ball.subset (show U ⊆ ball (0:ℂ) 1 from inter_subset_left)
  have hwU : w∈U := by
    constructor
    · simpa [mem_ball,dist_zero_right] using hw
    · simpa [mem_closedBall,dist_eq] using hwd
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le hbU hdG.diffContOnCl hfront
    (subset_closure hwU)
  unfold G at H
  rw [norm_div,norm_pow] at H
  exact (div_le_one (by positivity [norm_pos_iff.mpr (hb w (subset_closure hwU))])).mp H

/-- A fixed exponentially small inner circle forces an exponentially
small norm on a fixed outer circle, with constants independent of F and n. -/
theorem blaschke_damping {w0 : ℂ} (h0 : ‖w0‖<1) {d δ : ℝ}
    (hd:0<d) (hd1:‖w0‖+d<1) (hδ:0<δ) :
    ∃ a q lam : ℝ, 0<a ∧ a<1 ∧ 0<q ∧ q<1 ∧ 0<lam ∧
      ∀ (F:Polynomial ℂ) (n:ℕ),
        (∀ w:ℂ, ‖w‖=1 → ‖F.eval w‖≤1) →
        (∀ w:ℂ, ‖w-w0‖=d → ‖F.eval w‖≤Real.exp (-(δ*(n:ℝ)))) →
        ∀ w:ℂ, ‖w‖=a → ‖F.eval w‖≤q^(Nat.floor (lam*(n:ℝ))) := by
  let a := (1+‖w0‖+d)/2
  have ha0 : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; linarith
  obtain ⟨q,hq0,hq1,hq⟩ := blaschke_uniform_circle h0 ha0 ha1
  have hb0 : 0<d/2 := by positivity
  have hb1 : d/2<1 := by linarith [norm_nonneg w0]
  have hl : 0 < -Real.log (d/2) := neg_pos.mpr (Real.log_neg hb0 hb1)
  let lam := δ/(-Real.log (d/2))
  have hlam : 0<lam := div_pos hδ hl
  refine ⟨a,q,lam,ha0,ha1,hq0,hq1,hlam,?_⟩
  intro F n houter hinner w hw
  have hk : (Nat.floor (lam*(n:ℝ)):ℝ) ≤ lam*(n:ℝ) :=
    Nat.floor_le (by positivity)
  have he : Real.exp (-(δ*(n:ℝ))) ≤ (d/2)^(Nat.floor (lam*(n:ℝ))) := by
    rw [← Real.rpow_natCast]
    rw [Real.rpow_def_of_pos hb0]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hk (Real.log_neg hb0 hb1).le
    have heq : Real.log (d/2)*(lam*(n:ℝ))=-(δ*(n:ℝ)) := by
      dsimp [lam]
      field_simp [ne_of_gt hl, show Real.log (d/2) ≠ 0 from (Real.log_neg hb0 hb1).ne]
    rw [heq] at hh
    simpa [mul_comm] using hh
  have hwd : d < ‖w-w0‖ := by
    have hh := norm_add_le (w-w0) w0
    rw [sub_add_cancel,hw] at hh
    dsimp [a] at hh
    linarith
  have hf := blaschke_propagate h0 hd (Nat.floor (lam*(n:ℝ))) houter
    (fun z hz => (hinner z hz).trans he) (hw ▸ ha1) hwd
  exact hf.trans (pow_le_pow_left₀ (norm_nonneg _) (hq w hw) _)

end
end MarkovGap
