module

public import problems.fu_li_reverse_rogozin.lean.ScoreODE

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

/-- Adding an affine term to the log density does not change either
the second or third derivative. -/
lemma ell_exp_mul_deriv {h : ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    {c:ℝ} (hc:0<c) (k:ℝ) {x:ℝ} (hx:0<x) :
    deriv (ell (fun t ↦ c*Real.exp (k*t)*h t)) x=k+deriv (ell h) x := by
  have H := ((hasDerivAt_const x (Real.log c)).add
    ((hasDerivAt_id x).const_mul k)).add (posSmooth_hasDeriv (ell_smooth hh hp) hx)
  have he : ell (fun t ↦ c*Real.exp (k*t)*h t) =ᶠ[𝓝 x]
      fun t ↦ Real.log c + k*t+ell h t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    unfold ell
    rw [Real.log_mul (mul_ne_zero hc.ne' (Real.exp_ne_zero _)) (hp t ht).ne',
        Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
  have H' := (H.congr_of_eventuallyEq he).deriv
  simpa only [zero_add,mul_one] using H'

lemma ell_exp_mul_deriv2 {h : ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    {c:ℝ} (hc:0<c) (k:ℝ) {x:ℝ} (hx:0<x) :
    deriv (deriv (ell (fun t ↦ c*Real.exp (k*t)*h t))) x=
      deriv (deriv (ell h)) x := by
  have he : deriv (ell (fun t ↦ c*Real.exp (k*t)*h t)) =ᶠ[𝓝 x]
      fun t ↦ k+deriv (ell h) t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact ell_exp_mul_deriv hh hp hc k ht
  have H := ((hasDerivAt_const x k).add
    (posSmooth_hasDeriv (posSmooth_deriv (ell_smooth hh hp)) hx)).congr_of_eventuallyEq he
  simpa only [zero_add] using H.deriv

lemma ell_exp_mul_deriv3 {h : ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    {c:ℝ} (hc:0<c) (k:ℝ) {x:ℝ} (hx:0<x) :
    deriv (deriv (deriv (ell (fun t ↦ c*Real.exp (k*t)*h t)))) x=
      deriv (deriv (deriv (ell h))) x := by
  have he : deriv (deriv (ell (fun t ↦ c*Real.exp (k*t)*h t))) =ᶠ[𝓝 x]
      deriv (deriv (ell h)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact ell_exp_mul_deriv2 hh hp hc k ht
  exact he.deriv_eq

lemma hypoCore_step_ell_deriv2 (a b : ℝ) (L:List ℝ) (ha:0<a) (hb:0<b)
    (hL:∀ c∈L,0<c) {x:ℝ} (hx:0<x) :
    deriv (deriv (ell (hypoCore (a::b::L)))) x=
      deriv (scoreP (fun t ↦ Real.exp (t/a)*hypoCore (b::L) t)) x := by
  let h := fun t ↦ Real.exp (t/a)*hypoCore (b::L) t
  have hh : ContDiff ℝ ∞ h := by
    have H := hypoCore_smooth (b::L)
    dsimp [h]
    fun_prop
  have hp : ∀ t>0,0<h t := fun t ht ↦ mul_pos (Real.exp_pos _) (hypoCore_pos b L hb hL ht)
  have hi := prim_smooth hh
  have hip : ∀ t>0,0<prim h t := fun _ ht ↦ prim_pos hh.continuous hp ht
  have H : hypoCore (a::b::L) = fun t ↦ (1/a)*Real.exp ((-1/a)*t)*prim h t := by
    funext t
    simp only [hypoCore]
    congr 2
    ring
  rw [H,ell_exp_mul_deriv2 hi hip (by positivity) (-1/a) hx]
  have he : deriv (ell (prim h)) =ᶠ[𝓝 x] scoreP h := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact ell_prim_deriv hh hp ht
  exact he.deriv_eq

lemma hypoCore_step_ell_deriv3 (a b : ℝ) (L:List ℝ) (ha:0<a) (hb:0<b)
    (hL:∀ c∈L,0<c) {x:ℝ} (hx:0<x) :
    deriv (deriv (deriv (ell (hypoCore (a::b::L))))) x=
      deriv (deriv (scoreP (fun t ↦ Real.exp (t/a)*hypoCore (b::L) t))) x := by
  have he : deriv (deriv (ell (hypoCore (a::b::L)))) =ᶠ[𝓝 x]
      deriv (scoreP (fun t ↦ Real.exp (t/a)*hypoCore (b::L) t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact hypoCore_step_ell_deriv2 a b L ha hb hL ht
  exact he.deriv_eq

/-- Each positive sum of exponential variables has concave log density
whose third derivative is nonnegative. Scales are wholly arbitrary. -/
theorem hypoCore_score_shape (a:ℝ) (L:List ℝ) (ha:0<a) (hL:∀ b∈L,0<b)
    {x:ℝ} (hx:0<x) :
    deriv (deriv (ell (hypoCore (a::L)))) x≤0 ∧
      0≤deriv (deriv (deriv (ell (hypoCore (a::L))))) x := by
  induction L generalizing a x with
  | nil =>
    have H : ell (hypoCore [a]) = fun t ↦ Real.log (1/a)-t/a := by
      funext t
      simp only [ell,hypoCore]
      rw [Real.log_mul (by positivity : 0<1/a).ne' (Real.exp_ne_zero _), Real.log_exp]
      ring
    have H1 : deriv (ell (hypoCore [a])) = fun _ ↦ -1/a := by
      rw [H]
      funext t
      exact (((hasDerivAt_const t (Real.log (1/a))).sub ((hasDerivAt_id t).div_const a)).deriv.trans (by ring))
    simp [H1]
  | cons b T ih =>
    have hb := hL b (by simp)
    have hT : ∀ c∈T,0<c := fun c hc ↦ hL c (by simp [hc])
    let h := fun t ↦ Real.exp (t/a)*hypoCore (b::T) t
    have hh : ContDiff ℝ ∞ h := by
      have H := hypoCore_smooth (b::T)
      dsimp [h]
      fun_prop
    have hp : ∀ t>0,0<h t := fun t ht ↦ mul_pos (Real.exp_pos _) (hypoCore_pos b T hb hT ht)
    have hShape : ∀ t>0,deriv (deriv (ell h)) t≤0 ∧
        0≤deriv (deriv (deriv (ell h))) t := by
      intro t ht
      have H : h = fun s ↦ 1*Real.exp ((1/a)*s)*hypoCore (b::T) s := by
        funext s
        dsimp [h]
        rw [one_mul]; congr 2; ring
      rw [H,ell_exp_mul_deriv2 (hypoCore_smooth _) (fun _ hu ↦ hypoCore_pos b T hb hT hu)
        one_pos (1/a) ht,ell_exp_mul_deriv3 (hypoCore_smooth _)
        (fun _ hu ↦ hypoCore_pos b T hb hT hu) one_pos (1/a) ht]
      exact ih b hb hT ht
    constructor
    · rw [hypoCore_step_ell_deriv2 a b T ha hb hT hx]
      exact (scoreP_deriv_neg hh hp (fun t ht ↦ (hShape t ht).1) hx).le
    · rw [hypoCore_step_ell_deriv3 a b T ha hb hT hx]
      exact scoreP_deriv2_nonneg hh hp (fun t ht ↦ (hShape t ht).1)
        (fun t ht ↦ (hShape t ht).2) hx

theorem hypoCore_score_strict (a b:ℝ) (L:List ℝ) (ha:0<a) (hb:0<b)
    (hL:∀ c∈L,0<c) {x:ℝ} (hx:0<x) :
    deriv (deriv (ell (hypoCore (a::b::L)))) x<0 := by
  rw [hypoCore_step_ell_deriv2 a b L ha hb hL hx]
  let h := fun t ↦ Real.exp (t/a)*hypoCore (b::L) t
  have hh : ContDiff ℝ ∞ h := by
    have H := hypoCore_smooth (b::L)
    dsimp [h]
    fun_prop
  have hp : ∀ t>0,0<h t := fun t ht ↦ mul_pos (Real.exp_pos _) (hypoCore_pos b L hb hL ht)
  apply scoreP_deriv_neg hh hp ?_ hx
  intro t ht
  have H : h = fun s ↦ 1*Real.exp ((1/a)*s)*hypoCore (b::L) s := by
    funext s
    dsimp [h]
    rw [one_mul]; congr 2; ring
  rw [H,ell_exp_mul_deriv2 (hypoCore_smooth _) (fun _ hu ↦ hypoCore_pos b L hb hL hu)
    one_pos (1/a) ht]
  exact (hypoCore_score_shape b L hb hL ht).1

lemma hypoDensity_potential_smooth (a:ℝ) (L:List ℝ) (ha:0<a) (hL:∀ b∈L,0<b) :
    PosSmooth (fun x ↦ -Real.log (hypoDensity (a::L) x)) := by
  apply (ell_smooth (hypoCore_smooth _) (fun _ hx ↦ hypoCore_pos a L ha hL hx)).neg.congr
  intro x hx
  rw [hypoDensity_nonneg_arg _ hx.le]
  rfl

lemma hypoDensity_potential_deriv2 (L:List ℝ) {x:ℝ} (hx:0<x) :
    deriv (deriv (fun t ↦ -Real.log (hypoDensity L t))) x=
      -deriv (deriv (ell (hypoCore L))) x := by
  have he : (fun t ↦ -Real.log (hypoDensity L t)) =ᶠ[𝓝 x]
      fun t ↦ -(ell (hypoCore L) t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [hypoDensity_nonneg_arg _ ht.le]
    rfl
  have H : deriv (fun t ↦ -(ell (hypoCore L) t)) = fun t ↦ -deriv (ell (hypoCore L)) t := by
    funext t
    exact deriv.fun_neg
  rw [he.deriv.deriv_eq,H,deriv.fun_neg]

lemma hypoDensity_potential_deriv3 (L:List ℝ) {x:ℝ} (hx:0<x) :
    deriv (deriv (deriv (fun t ↦ -Real.log (hypoDensity L t)))) x=
      -deriv (deriv (deriv (ell (hypoCore L)))) x := by
  have he : deriv (deriv (fun t ↦ -Real.log (hypoDensity L t))) =ᶠ[𝓝 x]
      fun t ↦ -deriv (deriv (ell (hypoCore L))) t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact hypoDensity_potential_deriv2 L ht
  rw [he.deriv_eq,deriv.fun_neg]

theorem hypoDensity_potential_shape (a:ℝ) (L:List ℝ) (ha:0<a) (hL:∀ b∈L,0<b)
    {x:ℝ} (hx:0<x) :
    0≤deriv (deriv (fun t ↦ -Real.log (hypoDensity (a::L) t))) x ∧
      deriv (deriv (deriv (fun t ↦ -Real.log (hypoDensity (a::L) t)))) x≤0 := by
  rw [hypoDensity_potential_deriv2 _ hx,hypoDensity_potential_deriv3 _ hx]
  have H := hypoCore_score_shape a L ha hL hx
  exact ⟨neg_nonneg.mpr H.1,neg_nonpos.mpr H.2⟩

theorem hypoDensity_potential_strict (a b:ℝ) (L:List ℝ) (ha:0<a) (hb:0<b)
    (hL:∀ c∈L,0<c) {x:ℝ} (hx:0<x) :
    0<deriv (deriv (fun t ↦ -Real.log (hypoDensity (a::b::L) t))) x := by
  rw [hypoDensity_potential_deriv2 _ hx]
  exact neg_pos.mpr (hypoCore_score_strict a b L ha hb hL hx)

#print axioms hypoCore_score_shape
#print axioms hypoDensity_potential_smooth
#print axioms hypoDensity_potential_shape
#print axioms hypoDensity_potential_strict

end ReverseRogozin.Heterogeneous
