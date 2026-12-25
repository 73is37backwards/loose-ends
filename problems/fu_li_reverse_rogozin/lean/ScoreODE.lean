module

public import problems.fu_li_reverse_rogozin.lean.HypoDensity
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

abbrev PosSmooth (f : ℝ→ℝ) := ContDiffOn ℝ ∞ f (Ioi 0)

lemma posSmooth_deriv {f : ℝ→ℝ} (hf:PosSmooth f) : PosSmooth (deriv f) :=
  hf.deriv_of_isOpen isOpen_Ioi (by simp)

lemma posSmooth_diffAt {f : ℝ→ℝ} (hf:PosSmooth f) {x:ℝ} (hx:0<x) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)

lemma posSmooth_hasDeriv {f : ℝ→ℝ} (hf:PosSmooth f) {x:ℝ} (hx:0<x) :
    HasDerivAt f (deriv f x) x := (posSmooth_diffAt hf hx).hasDerivAt

def ell (h : ℝ→ℝ) (x:ℝ) := Real.log (h x)
def scoreP (h : ℝ→ℝ) (x:ℝ) := h x / prim h x

lemma prim_pos {h:ℝ→ℝ} (hh:Continuous h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    0<prim h x := by
  unfold prim
  apply intervalIntegral.integral_pos hx hh.continuousOn
  · intro t ht; exact (hp t ht.1).le
  · exact ⟨x,⟨hx.le,le_rfl⟩,hp x hx⟩

lemma ell_smooth {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) :
    PosSmooth (ell h) := hh.contDiffOn.log (fun x hx ↦ (hp x hx).ne')

lemma scoreP_smooth {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) :
    PosSmooth (scoreP h) := hh.contDiffOn.div (prim_smooth hh).contDiffOn
      (fun _x hx ↦ (prim_pos hh.continuous hp hx).ne')

lemma scoreP_pos {h:ℝ→ℝ} (hh:Continuous h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    0<scoreP h x := div_pos (hp x hx) (prim_pos hh hp hx)

lemma ell_deriv {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    deriv (ell h) x = deriv h x / h x :=
  (((hh.differentiable (by simp) x).hasDerivAt).log (hp x hx).ne').deriv

lemma scoreP_deriv {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    deriv (scoreP h) x = scoreP h x*(deriv (ell h) x-scoreP h x) := by
  have H := (((hh.differentiable (by simp) x).hasDerivAt).div
    (prim_deriv hh.continuous x) (prim_pos hh.continuous hp hx).ne').deriv
  change deriv (scoreP h) x = _ at H
  rw [H,ell_deriv hh hp hx,scoreP]
  field_simp [(hp x hx).ne',(prim_pos hh.continuous hp hx).ne']

lemma ell_concave {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    (hc:∀ x>0,deriv (deriv (ell h)) x≤0) : ConcaveOn ℝ (Ioi (0:ℝ)) (ell h) := by
  have H := ell_smooth hh hp
  apply concaveOn_of_deriv2_nonpos' (convex_Ioi _)
    (H.differentiableOn (by simp)) ((posSmooth_deriv H).differentiableOn (by simp))
  intro x hx
  exact hc x hx

lemma h_tangent_exp {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    (hc:∀ x>0,deriv (deriv (ell h)) x≤0) {t x:ℝ} (ht:0<t) (htx:t<x) :
    h t ≤ h x*Real.exp (deriv (ell h) x*(t-x)) := by
  have hx : 0<x := ht.trans htx
  have H := (ell_concave hh hp hc).le_slope_of_hasDerivAt ht hx htx
    (posSmooth_hasDeriv (ell_smooth hh hp) hx)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr htx)] at H
  have H' : ell h t ≤ ell h x+deriv (ell h) x*(t-x) := by linarith
  have K := Real.exp_le_exp.mpr H'
  rw [ell,ell,Real.exp_add,Real.exp_log (hp t ht),Real.exp_log (hp x hx)] at K
  exact K

/-- The reverse hazard of a positive log-concave function exceeds its
logarithmic derivative strictly: the left integration interval is finite. -/
lemma scoreP_gt_ell_deriv {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    (hc:∀ x>0,deriv (deriv (ell h)) x≤0) {x:ℝ} (hx:0<x) :
    deriv (ell h) x < scoreP h x := by
  by_cases H : deriv (ell h) x ≤ 0
  · exact H.trans_lt (scoreP_pos hh.continuous hp hx)
  let d := deriv (ell h) x
  have hd : 0<d := lt_of_not_ge H
  have Hbound : prim h x ≤ h x*Real.exp (-d*x)*J d x := by
    unfold prim J
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le
      (hh.continuous.intervalIntegrable _ _)
      ((continuous_const.mul (exp_linear_cont d)).intervalIntegrable _ _)
    intro t ht
    have H := h_tangent_exp hh hp hc ht.1 ht.2
    exact H.trans_eq (by
      change h x*Real.exp (d*(t-x))=h x*Real.exp (-d*x)*Real.exp (d*t)
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring)
  have he := J_identity d x
  have hex : Real.exp (-d*x)*Real.exp (d*x)=1 := by rw [←Real.exp_add]; simp
  have he' : d*(h x*Real.exp (-d*x)*J d x)=h x*(1-Real.exp (-d*x)) := by
    have H := congrArg (fun z:ℝ ↦ h x*Real.exp (-d*x)*z) he
    change h x*Real.exp (-d*x)*(1+d*J d x) = h x*Real.exp (-d*x)*Real.exp (d*x) at H
    rw [mul_assoc (h x) (Real.exp (-d*x)) (Real.exp (d*x)),hex,mul_one] at H
    linarith only [H,show d*(h x*Real.exp (-d*x)*J d x) -
      h x*(1-Real.exp (-d*x)) =
      h x*Real.exp (-d*x)*(1+d*J d x)-h x by ring]
  change d < h x / prim h x
  apply (lt_div_iff₀ (prim_pos hh.continuous hp hx)).mpr
  calc
    d*prim h x ≤ d*(h x*Real.exp (-d*x)*J d x) :=
      mul_le_mul_of_nonneg_left Hbound hd.le
    _ = h x*(1-Real.exp (-d*x)) := he'
    _ < h x := by nlinarith only [mul_pos (hp x hx) (Real.exp_pos (-d*x))]

lemma scoreP_deriv_neg {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    (hc:∀ x>0,deriv (deriv (ell h)) x≤0) {x:ℝ} (hx:0<x) :
    deriv (scoreP h) x < 0 := by
  rw [scoreP_deriv hh hp hx]
  exact mul_neg_of_pos_of_neg (scoreP_pos hh.continuous hp hx) (sub_neg.mpr (scoreP_gt_ell_deriv hh hp hc hx))

lemma scoreP_deriv2 {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    deriv (deriv (scoreP h)) x =
      deriv (scoreP h) x*(deriv (ell h) x-2*scoreP h x)+
      scoreP h x*deriv (deriv (ell h)) x := by
  have hP := scoreP_smooth hh hp
  have hL := ell_smooth hh hp
  have H := (posSmooth_hasDeriv hP hx).mul
    ((posSmooth_hasDeriv (posSmooth_deriv hL) hx).sub (posSmooth_hasDeriv hP hx))
  have he : deriv (scoreP h) =ᶠ[𝓝 x] fun y ↦ scoreP h y*(deriv (ell h) y-scoreP h y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact scoreP_deriv hh hp hy
  have H' := (H.congr_of_eventuallyEq he).deriv
  rw [H']
  change deriv (scoreP h) x*(deriv (ell h) x-scoreP h x)+scoreP h x*(deriv (deriv (ell h)) x-deriv (scoreP h) x)=_
  ring

lemma scoreP_deriv3 {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    deriv (deriv (deriv (scoreP h))) x =
      (3*deriv (ell h) x-4*scoreP h x)*deriv (deriv (scoreP h)) x
      -2*(deriv (scoreP h) x)^3/(scoreP h x)^2+
      scoreP h x*deriv (deriv (deriv (ell h))) x := by
  have hP := scoreP_smooth hh hp
  have hP1 := posSmooth_deriv hP
  have hL := ell_smooth hh hp
  have hL1 := posSmooth_deriv hL
  have hL2 := posSmooth_deriv hL1
  have H := ((posSmooth_hasDeriv hP1 hx).mul
      ((posSmooth_hasDeriv hL1 hx).sub ((posSmooth_hasDeriv hP hx).const_mul 2))).add
      ((posSmooth_hasDeriv hP hx).mul (posSmooth_hasDeriv hL2 hx))
  have he : deriv (deriv (scoreP h)) =ᶠ[𝓝 x] fun y ↦
      deriv (scoreP h) y*(deriv (ell h) y-2*scoreP h y)+scoreP h y*deriv (deriv (ell h)) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact scoreP_deriv2 hh hp hy
  have H' := (H.congr_of_eventuallyEq he).deriv
  rw [H']
  let p:=scoreP h x
  let p1:=deriv (scoreP h) x
  let p2:=deriv (deriv (scoreP h)) x
  let l1:=deriv (ell h) x
  let l2:=deriv (deriv (ell h)) x
  let l3:=deriv (deriv (deriv (ell h))) x
  have hp0 : p≠0 := (scoreP_pos hh.continuous hp hx).ne'
  have H1 : p1=p*(l1-p) := scoreP_deriv hh hp hx
  have H2 : p2=p1*(l1-2*p)+p*l2 := scoreP_deriv2 hh hp hx
  change p2*(l1-2*p)+p1*(l2-2*p1)+(p1*l2+p*l3) =
    (3*l1-4*p)*p2-2*p1^3/p^2+p*l3
  have h2 : l2=(p2-p1*(l1-2*p))/p := by
    apply (eq_div_iff hp0).mpr
    linarith only [H2,show l2*p=p*l2 by ring]
  rw [h2,H1] at *
  field_simp [hp0]
  ring

#print axioms scoreP_gt_ell_deriv
#print axioms scoreP_deriv_neg
#print axioms scoreP_deriv3

end ReverseRogozin.Heterogeneous

namespace ReverseRogozin.Heterogeneous
open Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

/-- Positive integrating factor removing the (p'')-term from the score ODE. -/
def factor (h : ℝ→ℝ) (x:ℝ) := Real.exp (4*ell (prim h) x-3*ell h x)

lemma ell_prim_deriv {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    deriv (ell (prim h)) x=scoreP h x := by
  rw [ell_deriv (prim_smooth hh) (fun _ hx ↦ prim_pos hh.continuous hp hx) hx,
      (prim_deriv hh.continuous x).deriv]
  rfl

lemma factor_smooth {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) :
    PosSmooth (factor h) := by
  unfold factor
  exact ((contDiffOn_const.mul (ell_smooth (prim_smooth hh) (fun _ hx ↦ prim_pos hh.continuous hp hx))).sub
    (contDiffOn_const.mul (ell_smooth hh hp))).exp

lemma factor_deriv {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x) {x:ℝ} (hx:0<x) :
    deriv (factor h) x = factor h x*(4*scoreP h x-3*deriv (ell h) x) := by
  have H := (((posSmooth_hasDeriv
      (ell_smooth (prim_smooth hh) (fun _ hy ↦ prim_pos hh.continuous hp hy)) hx).const_mul 4).sub
      ((posSmooth_hasDeriv (ell_smooth hh hp) hx).const_mul 3)).exp.deriv
  rw [ell_prim_deriv hh hp hx] at H
  exact H

lemma factor_score2_monotone {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    (hc:∀ x>0,deriv (deriv (ell h)) x≤0)
    (ht:∀ x>0,0≤deriv (deriv (deriv (ell h))) x) :
    MonotoneOn (fun x ↦ factor h x*deriv (deriv (scoreP h)) x) (Ioi 0) := by
  have hP := scoreP_smooth hh hp
  have hP2 := posSmooth_deriv (posSmooth_deriv hP)
  have hF := factor_smooth hh hp
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _) (hF.mul hP2).continuousOn
      ((hF.mul hP2).differentiableOn (by simp) |>.mono interior_subset)
  intro x hx'
  rw [interior_Ioi] at hx'
  have hx : 0<x := hx'
  have H := ((posSmooth_hasDeriv hF hx).mul
      (posSmooth_hasDeriv hP2 hx)).deriv
  rw [factor_deriv hh hp hx,scoreP_deriv3 hh hp hx] at H
  change deriv (fun x ↦ factor h x*deriv (deriv (scoreP h)) x) x = _ at H
  rw [H]
  have Hfactor : 0 < factor h x := Real.exp_pos _
  have hp0 : 0<scoreP h x := scoreP_pos hh.continuous hp hx
  have hpn := scoreP_deriv_neg hh hp hc hx
  have Hpos : 0≤factor h x*(-2*(deriv (scoreP h) x)^3/(scoreP h x)^2+
      scoreP h x*deriv (deriv (deriv (ell h))) x) := by
    apply mul_nonneg Hfactor.le
    apply add_nonneg
    · apply div_nonneg
      · have : (deriv (scoreP h) x)^3 < 0 := by
          nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hpn.ne) hpn]
        linarith
      · positivity
    · exact mul_nonneg hp0.le (ht x hx)
  convert Hpos using 1; ring

/-- Curvature is preserved by the finite primitive. The integrating factor
avoids any presumed power-series expansion at the vanishing endpoint. -/
theorem scoreP_deriv2_nonneg {h:ℝ→ℝ} (hh:ContDiff ℝ ∞ h) (hp:∀ x>0,0<h x)
    (hc:∀ x>0,deriv (deriv (ell h)) x≤0)
    (ht:∀ x>0,0≤deriv (deriv (deriv (ell h))) x) {x:ℝ} (hx:0<x) :
    0≤deriv (deriv (scoreP h)) x := by
  by_contra! Hneg
  have hmono := factor_score2_monotone hh hp hc ht
  have hneg : ∀ y, 0<y → y≤x → deriv (deriv (scoreP h)) y<0 := by
    intro y hy hyx
    have H := hmono hy hx hyx
    have hF := Real.exp_pos (4*ell (prim h) x-3*ell h x)
    have hF' := Real.exp_pos (4*ell (prim h) y-3*ell h y)
    by_contra! hnn
    exact (not_lt_of_ge (mul_nonneg hF'.le hnn)) (H.trans_lt (mul_neg_of_pos_of_neg hF Hneg))
  have hP := scoreP_smooth hh hp
  have hP1 := posSmooth_deriv hP
  have hP1anti : AntitoneOn (deriv (scoreP h)) (Ioc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (hP1.continuousOn.mono (Ioc_subset_Ioi_self))
      ((hP1.differentiableOn (by simp)).mono (interior_subset.trans Ioc_subset_Ioi_self))
    intro y hy
    rw [interior_Ioc] at hy
    exact (hneg y hy.1 hy.2.le).le
  let K := scoreP h x-x*deriv (scoreP h) x
  have hK : 0<K := by
    have H := scoreP_pos hh.continuous hp hx
    have H' := mul_neg_of_pos_of_neg hx (scoreP_deriv_neg hh hp hc hx)
    dsimp [K]
    linarith
  have hBound : ∀ y,0<y → y≤x → scoreP h y≤K := by
    intro y hy hyx
    rcases eq_or_lt_of_le hyx with rfl|hyx'
    · dsimp [K]; nlinarith only [mul_neg_of_pos_of_neg hx (scoreP_deriv_neg hh hp hc hx)]
    have hsub : Icc y x⊆Ioi (0:ℝ) := fun z hz ↦ hy.trans_le hz.1
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope (scoreP h) hyx'
      (hP.continuousOn.mono hsub) ((hP.differentiableOn (by simp)).mono
        (Ioo_subset_Icc_self.trans hsub))
    have L := hP1anti ⟨hy.trans hz.1,hz.2.le⟩ ⟨hx,le_rfl⟩ hz.2.le
    rw [hz',le_div_iff₀ (sub_pos.mpr hyx')] at L
    have H := mul_neg_of_pos_of_neg hy (scoreP_deriv_neg hh hp hc hx)
    dsimp [K] at *
    nlinarith only [L,H]
  let I := prim h
  have hI := prim_smooth hh
  have hIpos : ∀ y>0,0<I y := fun _ hy ↦ prim_pos hh.continuous hp hy
  have hLI := ell_smooth hI hIpos
  have hlower : ∀ y,0<y → y≤x → Real.exp (ell I x-K*x) ≤ I y := by
    intro y hy hyx
    apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (hIpos y hy))
    change ell I x - K*x ≤ ell I y
    rcases eq_or_lt_of_le hyx with rfl|hyx'
    · nlinarith only [mul_pos hK hx]
    have hsub : Icc y x⊆Ioi (0:ℝ) := fun z hz ↦ hy.trans_le hz.1
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope (ell I) hyx'
      (hLI.continuousOn.mono hsub) ((hLI.differentiableOn (by simp)).mono
        (Ioo_subset_Icc_self.trans hsub))
    rw [ell_prim_deriv hh hp (hy.trans hz.1)] at hz'
    have H := hBound z (hy.trans hz.1) hz.2.le
    rw [hz',div_le_iff₀ (sub_pos.mpr hyx')] at H
    nlinarith only [H,mul_pos hK hy]
  have hlim : Tendsto I (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : Tendsto I (𝓝 (0:ℝ)) (𝓝 (I 0)) := hI.continuous.continuousAt
    rw [show I 0=0 from prim_zero h] at H
    exact H.mono_left nhdsWithin_le_nhds
  have hEv : ∀ᶠ y in 𝓝[>] (0:ℝ), Real.exp (ell I x-K*x) ≤ I y := by
    have H : Ioc (0:ℝ) x ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT hx
    filter_upwards [H] with y hy
    exact hlower y hy.1 hy.2
  have H := ge_of_tendsto hlim hEv
  exact (not_le_of_gt (Real.exp_pos _)) H

#print axioms factor_score2_monotone
#print axioms scoreP_deriv2_nonneg
end ReverseRogozin.Heterogeneous
