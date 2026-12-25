module

public import problems.fu_li_reverse_rogozin.lean.QuantileTransport
public import problems.fu_li_reverse_rogozin.lean.AsymLaplace
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Group.IntegralConvolution

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ReverseRogozin

/-- Midpoints and, more generally, every intermediate point of a log-concave
    nonnegative density dominate the smaller endpoint value. -/
theorem lc_quasiconcave {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (lc : LogConcave f)
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) : min (f x) (f z) ≤ f y := by
  rcases hxy.eq_or_lt with h | hxy
  · subst y; exact min_le_left _ _
  rcases hyz.eq_or_lt with h | hyz
  · subst z; exact min_le_right _ _
  let t := (y-x)/(z-x)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hy : (1-t)*x+t*z=y := by
    dsimp [t]; field_simp [show z-x ≠ 0 by linarith]; ring
  have H := lc x z t ht0 ht1
  rw [hy] at H
  let w := min (f x) (f z)
  have hw : 0 ≤ w := le_min (hn _) (hn _)
  by_cases hw0 : w = 0
  · change w ≤ f y; rw [hw0]; exact hn y
  have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  have K : w ^ (1-t) * w ^ t ≤ f x ^ (1-t) * f z ^ t :=
    mul_le_mul (Real.rpow_le_rpow hw (min_le_left _ _) (by linarith))
      (Real.rpow_le_rpow hw (min_le_right _ _) ht0.le)
      (Real.rpow_nonneg hw _) (Real.rpow_nonneg (hn _) _)
  rw [← Real.rpow_add hwp, show 1-t+t=1 by ring, Real.rpow_one] at K
  exact K.trans H

theorem lc_unimodal {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (lc : LogConcave f)
    {m : ℝ} (hm : ∀ x, f x ≤ f m) : UnimodalAt f m := by
  constructor
  · intro x hx y hy hxy
    simpa [min_eq_left (hm x)] using lc_quasiconcave hn lc hxy hy
  · intro x hx y hy hxy
    simpa [min_eq_right (hm y)] using lc_quasiconcave hn lc hx hxy

/-- A unimodal function differs from its continuous-at locus only on a countable set. -/
theorem unimodal_ae_continuous {f : ℝ → ℝ} {m : ℝ} (hm : UnimodalAt f m) :
    ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt f x := by
  let L : ℝ → ℝ := fun x => f (min x m)
  let R : ℝ → ℝ := fun x => f (max x m)
  have hl : Monotone L := fun x y hxy => hm.1 (mem_Iic.mpr (min_le_right x m)) (mem_Iic.mpr (min_le_right y m)) (min_le_min_right _ hxy)
  have hr : Antitone R := fun x y hxy => hm.2 (mem_Ici.mpr (le_max_right x m)) (mem_Ici.mpr (le_max_right y m)) (max_le_max_right _ hxy)
  have he : f = fun x => L x + R x - f m := by
    funext x; dsimp [L,R]; rcases le_total x m with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h]
  have hb₁ := hl.countable_not_continuousAt.ae_notMem (volume : Measure ℝ)
  have hb₂ := hr.countable_not_continuousAt.ae_notMem (volume : Measure ℝ)
  filter_upwards [hb₁,hb₂] with x hx hy
  have hx' : ContinuousAt L x := not_not.mp hx
  have hy' : ContinuousAt R x := not_not.mp hy
  rw [he]
  exact (hx'.add hy').sub continuousAt_const

/-- Total positivity of order two for the translation kernel of a density. -/
def TP2 (f : ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, a ≤ b → c ≤ d → f (a-d)*f (b-c) ≤ f (a-c)*f (b-d)

theorem lc_tp2 {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (lc : LogConcave f) : TP2 f := by
  intro a b c d hab hcd
  exact logConcave_product hn lc (l:=a-d) (u:=a-c) (v:=b-d) (r:=b-c) (by linarith) (by linarith) (by ring)

/-- Real convolution, defined at every point by the integral. -/
def convFun (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x-y)*g y

theorem convFun_eq_convolution (f g : ℝ → ℝ) :
    convFun f g = MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x; exact MeasureTheory.convolution_mul_swap.symm

theorem convFun_integrand {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (x : ℝ) : Integrable (fun y => f (x-y)*g y) := by
  refine ⟨((hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable), ?_⟩
  exact (hg.norm.const_mul B).hasFiniteIntegral.mono' (ae_of_all _ (fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))

theorem convFun_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) : Integrable (convFun f g) := by
  rw [convFun_eq_convolution]; exact hf.integrable_convolution _ hg

theorem convFun_integral {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, convFun f g x) = (∫ x, f x)*(∫ x, g x) := by
  rw [convFun_eq_convolution, integral_convolution _ hf hg]; simp

theorem convFun_nonneg {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ convFun f g x := fun _x => integral_nonneg (fun _y => mul_nonneg (hf _) (hg _))

theorem convFun_aux {f g : ℝ → ℝ} (x z : ℝ) :
    (∫ y, f (x-y)*g (y-z)) = convFun f g (x-z) := by
  unfold convFun
  let L := fun t : ℝ => f (x-z-t)*g t
  have H : (∫ t, L (t-z)) = ∫ t, L t := integral_sub_right_eq_self L z
  convert H using 2
  funext t; dsimp [L]; congr 2; ring

private theorem quad_integral {u v w z : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (hw : Integrable w) (hz : Integrable z) :
    (∫ y, u y+v y-w y-z y) = (∫ y,u y)+(∫ y,v y)-(∫ y,w y)-(∫ y,z y) := by
  exact calc
    (∫ y, u y+v y-w y-z y) = (∫ y, u y+v y-w y)-(∫ y,z y) := integral_sub ((hu.add hv).sub hw) hz
    _ = (∫ y, u y+v y)-(∫ y,w y)-(∫ y,z y) := congrArg (fun v => v - (∫ y,z y)) (integral_sub (hu.add hv) hw)
    _ = _ := congrArg (fun v => v - (∫ y,w y) - (∫ y,z y)) (integral_add hu hv)

/-- Composition of two TP2 translation kernels remains TP2. The two-by-two
    determinant of integrated kernels is half the integral of a product of
    two signed determinants. Their signs agree for every pair of arguments. -/
theorem convFun_tp2 {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (tf : TP2 f) (tg : TP2 g) : TP2 (convFun f g) := by
  intro a b c d hab hcd
  let A := fun y : ℝ => f (a-y)*g (y-c)
  let B₁ := fun y : ℝ => f (a-y)*g (y-d)
  let C := fun y : ℝ => f (b-y)*g (y-c)
  let D := fun y : ℝ => f (b-y)*g (y-d)
  have aux (x z : ℝ) : Integrable (fun y => f (x-y)*g (y-z)) := by
    have H := convFun_integrand hf hg hb (x-z)
    have I := ((measurePreserving_sub_right volume z).integrable_comp H.aestronglyMeasurable).2 H
    convert I using 1
    funext y; congr 2; ring
  have ia : Integrable A := aux a c
  have ib : Integrable B₁ := aux a d
  have ic : Integrable C := aux b c
  have id' : Integrable D := aux b d
  have HP (y z : ℝ) : 0 ≤ A y*D z + D y*A z - B₁ y*C z - C y*B₁ z := by
    have he : A y*D z + D y*A z - B₁ y*C z - C y*B₁ z =
        (f (a-y)*f (b-z)-f (a-z)*f (b-y)) *
        (g (y-c)*g (z-d)-g (y-d)*g (z-c)) := by dsimp [A,B₁,C,D]; ring
    rw [he]
    rcases le_total y z with h|h
    · exact mul_nonneg (sub_nonneg.mpr (tf a b y z hab h)) (sub_nonneg.mpr (tg y z c d h hcd))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (tf a b z y hab h)) (sub_nonpos.mpr (by simpa [mul_comm] using tg z y c d h hcd))
  have H (y : ℝ) : 0 ≤ A y*(∫ z, D z)+D y*(∫ z, A z)-B₁ y*(∫ z, C z)-C y*(∫ z, B₁ z) := by
    have I := integral_nonneg (μ:=volume) (f:=fun z:ℝ=> A y*D z + D y*A z - B₁ y*C z - C y*B₁ z) (HP y)
    have he := quad_integral (u:=fun z => A y * D z) (v:=fun z => D y * A z)
      (w:=fun z => B₁ y * C z) (z:=fun z => C y * B₁ z)
      (id'.const_mul _) (ia.const_mul _) (ic.const_mul _) (ib.const_mul _)
    rw [he, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at I
    exact I
  have I := integral_nonneg (μ:=volume) (f:=fun y:ℝ=> A y*(∫ z, D z)+D y*(∫ z, A z)-B₁ y*(∫ z, C z)-C y*(∫ z, B₁ z)) H
  have he := quad_integral (u:=fun y => A y * (∫ z, D z)) (v:=fun y => D y * (∫ z, A z))
    (w:=fun y => B₁ y * (∫ z, C z)) (z:=fun y => C y * (∫ z, B₁ z))
    (ia.mul_const _) (id'.mul_const _) (ib.mul_const _) (ic.mul_const _)
  rw [he, integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const] at I
  have ea : (∫ y, A y)=convFun f g (a-c) := convFun_aux a c
  have eb : (∫ y, B₁ y)=convFun f g (a-d) := convFun_aux a d
  have ec : (∫ y, C y)=convFun f g (b-c) := convFun_aux b c
  have ed : (∫ y, D y)=convFun f g (b-d) := convFun_aux b d
  rw [ea,eb,ec,ed] at I
  nlinarith only [I]


/-- Bounded measurable unimodal integrands are a.e. continuous; dominated
    convergence therefore gives continuity of their convolution. -/
theorem convFun_continuous {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) {m : ℝ} (hm : UnimodalAt f m) : Continuous (convFun f g) := by
  refine continuous_iff_continuousAt.2 (fun x₀ => ?_)
  unfold convFun
  apply continuousAt_of_dominated (bound:=fun y => B*‖g y‖)
  · exact Eventually.of_forall (fun x => (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact Eventually.of_forall (fun x => ae_of_all _ (fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  · exact hg.norm.const_mul B
  · have H : ∀ᵐ y ∂(volume : Measure ℝ), ContinuousAt f (x₀-y) := ((volume : Measure ℝ).measurePreserving_sub_left x₀).quasiMeasurePreserving.ae (unimodal_ae_continuous hm)
    filter_upwards [H] with y hy
    have Hsub : ContinuousAt (fun x : ℝ => x-y) x₀ := (continuous_id.sub continuous_const).continuousAt
    have Hcomp : ContinuousAt (fun x : ℝ => f (x-y)) x₀ := ContinuousAt.comp hy Hsub
    exact Hcomp.mul continuousAt_const

theorem tp2_midpoint {f : ℝ → ℝ} (tf : TP2 f) (x y : ℝ) :
    f x * f y ≤ f ((x+y)/2)*f ((x+y)/2) := by
  rcases le_total x y with h|h
  · have H := tf ((x+y)/2) y 0 ((y-x)/2) (by linarith) (by linarith)
    rw [show (x+y)/2-(y-x)/2=x by ring, sub_zero, sub_zero, show y-(y-x)/2=(x+y)/2 by ring] at H
    exact H
  · have H := tf ((x+y)/2) x 0 ((x-y)/2) (by linarith) (by linarith)
    rw [show (x+y)/2-(x-y)/2=y by ring, sub_zero, sub_zero, show x-(x-y)/2=(x+y)/2 by ring] at H
    simpa [mul_comm] using H

/-- A closed midpoint-stable set containing two points contains their interval.
    Taking a supremum and infimum across a hypothetical gap proves this directly. -/
private theorem closed_midpoint_interval {S : Set ℝ} (hc : IsClosed S)
    (hm : ∀ x∈S, ∀ y∈S, (x+y)/2∈S) {a b t : ℝ} (ha : a∈S) (hb : b∈S)
    (hat : a≤t) (htb : t≤b) : t∈S := by
  by_contra ht
  let L := S ∩ Iic t
  let R := S ∩ Ici t
  have ln : L.Nonempty := ⟨a,ha,hat⟩
  have rn : R.Nonempty := ⟨b,hb,htb⟩
  have lu : BddAbove L := ⟨t, fun x hx => hx.2⟩
  have rl : BddBelow R := ⟨t, fun x hx => hx.2⟩
  have lm : sSup L ∈ L := (hc.inter isClosed_Iic).csSup_mem ln lu
  have rm : sInf R ∈ R := (hc.inter isClosed_Ici).csInf_mem rn rl
  have hlt : sSup L < t := lt_of_le_of_ne lm.2 (fun h => ht (h ▸ lm.1))
  have hrt : t < sInf R := lt_of_le_of_ne rm.2 (fun h => ht (h.symm ▸ rm.1))
  have mm := hm _ lm.1 _ rm.1
  rcases le_total ((sSup L+sInf R)/2) t with h|h
  · have hm' := le_csSup lu (show (sSup L+sInf R)/2 ∈ L from ⟨mm,h⟩)
    linarith
  · have hm' := csInf_le rl (show (sSup L+sInf R)/2 ∈ R from ⟨mm,h⟩)
    linarith

/-- A nonnegative continuous TP2 density is log-concave. -/
theorem tp2_lc {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (hc : Continuous f) (tf : TP2 f) : LogConcave f := by
  intro x y r hr0 hr1
  by_cases hx : f x = 0
  · rw [hx, Real.zero_rpow (by linarith : 1-r≠0), zero_mul]; exact hn _
  by_cases hy : f y = 0
  · rw [hy, Real.zero_rpow hr0.ne', mul_zero]; exact hn _
  have hxp : 0 < f x := lt_of_le_of_ne (hn _) (Ne.symm hx)
  have hyp : 0 < f y := lt_of_le_of_ne (hn _) (Ne.symm hy)
  let E := fun t : ℝ => Real.exp ((1-t)*Real.log (f x)+t*Real.log (f y))
  let F := fun t : ℝ => f ((1-t)*x+t*y)
  let S := {t : ℝ | E t ≤ F t}
  have hec : Continuous E := by dsimp [E]; fun_prop
  have hfc : Continuous F := by dsimp [F]; fun_prop
  have hS : IsClosed S := isClosed_le hec hfc
  have hS0 : (0:ℝ)∈S := by change E 0 ≤ F 0; simp [E,F,Real.exp_log hxp]
  have hS1 : (1:ℝ)∈S := by change E 1 ≤ F 1; simp [E,F,Real.exp_log hyp]
  have hmid (u v : ℝ) (hu : u∈S) (hv : v∈S) : (u+v)/2∈S := by
    change E u ≤ F u at hu
    change E v ≤ F v at hv
    change E ((u+v)/2) ≤ F ((u+v)/2)
    have hepos (t : ℝ) : 0 < E t := Real.exp_pos _
    have hfpos (t : ℝ) : 0 ≤ F t := hn _
    have He : E ((u+v)/2)*E ((u+v)/2)=E u*E v := by
      dsimp [E]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have Hf : F u*F v ≤ F ((u+v)/2)*F ((u+v)/2) := by
      unfold F
      have H := tp2_midpoint tf ((1-u)*x+u*y) ((1-v)*x+v*y)
      rw [show (((1-u)*x+u*y)+((1-v)*x+v*y))/2 = (1-(u+v)/2)*x+((u+v)/2)*y by ring] at H
      exact H
    have Hmul := mul_le_mul hu hv (hepos v).le (hfpos u)
    rw [← He] at Hmul
    by_contra! h
    have Hlt := mul_lt_mul_of_pos_left h (hepos ((u+v)/2))
    have Hle := mul_le_mul_of_nonneg_right h.le (hfpos ((u+v)/2))
    linarith [Hmul.trans Hf]
  have H := closed_midpoint_interval hS (fun u hu v hv => hmid u v hu hv) hS0 hS1 hr0.le hr1.le
  change E r ≤ F r at H
  unfold E F at H
  rw [Real.rpow_def_of_pos hxp, Real.rpow_def_of_pos hyp, ← Real.exp_add]
  convert H using 2; ring

theorem convFun_lc (d e : ModeDensity) : LogConcave (convFun d.f e.f) := by
  have hb (x : ℝ) : ‖d.f x‖ ≤ d.M := by rw [Real.norm_eq_abs, abs_of_nonneg (d.nonneg _)]; exact d.mode x
  exact tp2_lc (convFun_nonneg d.nonneg e.nonneg)
    (convFun_continuous d.measurable e.integrable hb (lc_unimodal d.nonneg d.lc d.mode))
    (convFun_tp2 d.measurable e.integrable hb (lc_tp2 d.nonneg d.lc) (lc_tp2 e.nonneg e.lc))


/-- A continuous integrable nonnegative log-concave function of positive mass
    attains its maximum. The positive superlevel sets are bounded by their mass. -/
theorem lc_exists_mode {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (h1 : ∫ x, f x = 1) (hc : Continuous f) (hl : LogConcave f) :
    ∃ m, ∀ x, f x ≤ f m := by
  obtain ⟨x₀,hx₀⟩ : ∃ t, 0 < f t := by
    by_contra! h
    have he : f = 0 := funext (fun x => le_antisymm (h x) (hn x))
    rw [he] at h1; simp at h1
  let R := 1/f x₀
  have hR : 0 < R := div_pos (by norm_num) hx₀
  have bound (a b : ℝ) (hab : a≤b) (ha : f x₀ ≤ f a) (hb : f x₀ ≤ f b) : b-a≤R := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) hab
      (intervalIntegrable_const (c:=f x₀)) hi.intervalIntegrable
      (fun z hz => (le_min ha hb).trans (lc_quasiconcave hn hl hz.1 hz.2))
    rw [intervalIntegral.integral_const, intervalIntegral.integral_of_le hab, smul_eq_mul] at H
    have I := setIntegral_le_integral (s:=Ioc a b) hi (ae_of_all _ hn)
    rw [h1] at I
    exact (le_div_iff₀ hx₀).2 (H.trans I)
  have hS (y : ℝ) (hy : f x₀ ≤ f y) : y ∈ Icc (x₀-R) (x₀+R) := by
    rcases le_total x₀ y with h|h
    · have h' := bound x₀ y h le_rfl hy
      exact ⟨by linarith, by linarith⟩
    · have h' := bound y x₀ h hy le_rfl
      exact ⟨by linarith, by linarith⟩
  have hx : x₀ ∈ Icc (x₀-R) (x₀+R) := hS _ le_rfl
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀,hx⟩ hc.continuousOn
  refine ⟨m,fun y => ?_⟩
  by_cases hy : f x₀ ≤ f y
  · exact hmax (hS _ hy)
  · exact (le_of_not_ge hy).trans (hmax hx)

namespace ModeDensity

theorem bound (d : ModeDensity) (x : ℝ) : ‖d.f x‖ ≤ d.M := by
  rw [Real.norm_eq_abs, abs_of_nonneg (d.nonneg _)]; exact d.mode x

theorem unimodal_of_lc (d : ModeDensity) : UnimodalAt d.f d.m := lc_unimodal d.nonneg d.lc d.mode

theorem conv_cont (d e : ModeDensity) : Continuous (convFun d.f e.f) :=
  convFun_continuous d.measurable e.integrable d.bound d.unimodal_of_lc

theorem conv_norm (d e : ModeDensity) : (∫ x, convFun d.f e.f x) = 1 := by
  rw [convFun_integral d.integrable e.integrable, d.normalized,e.normalized,one_mul]

def conv (d e : ModeDensity) : ModeDensity :=
  let hn := convFun_nonneg d.nonneg e.nonneg
  let hi := convFun_integrable d.integrable e.integrable
  let h1 := conv_norm d e
  let hc := conv_cont d e
  let hl := convFun_lc d e
  let H := lc_exists_mode hn hi h1 hc hl
  ⟨convFun d.f e.f,hi,hc.measurable,hn,h1,hl,Classical.choose H,Classical.choose_spec H⟩

@[simp] theorem conv_f (d e : ModeDensity) : (d.conv e).f = convFun d.f e.f := rfl

theorem conv_kernel (d e : ModeDensity) (x : ℝ) :
    (d.conv e).f x = kernel d.f (densityMeasure e.f) x := by
  unfold kernel densityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul e.measurable.ennreal_ofReal
    (ae_of_all _ (fun y => ENNReal.ofReal_lt_top))]
  simp only [conv_f,convFun]
  congr 1; funext y
  rw [ENNReal.toReal_ofReal (e.nonneg _), smul_eq_mul, mul_comm]

theorem conv_measure (d e : ModeDensity) :
    densityMeasure (d.conv e).f = densityMeasure d.f ∗ densityMeasure e.f := by
  have := d.prob
  have := e.prob
  rw [Measure.conv_comm]
  have he : (d.conv e).f = fun x => kernel d.f (densityMeasure e.f) x := funext (d.conv_kernel e)
  rw [he]
  exact (density_conv_kernel d.f e.f d.measurable e.measurable d.nonneg e.nonneg e.integrable d.mode).symm

end ModeDensity

end ReverseRogozin

#print axioms ReverseRogozin.convFun_tp2
#print axioms ReverseRogozin.tp2_lc
#print axioms ReverseRogozin.convFun_lc
#print axioms ReverseRogozin.lc_exists_mode
#print axioms ReverseRogozin.ModeDensity.conv_kernel
#print axioms ReverseRogozin.ModeDensity.conv_measure
