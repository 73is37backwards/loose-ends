module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

noncomputable def lowerF (a s:ℝ) : ℝ := (exp (-(1-a/2)*s)-exp (-s))/s

theorem root_identity {a:ℝ} (ha:IsRoot a) : 1-a/2=exp (-a) := by
  rcases ha with ⟨h1,h2,h⟩
  have he : exp a ≠ 0 := (exp_pos a).ne'
  rw [exp_neg, ← one_div]
  apply (eq_div_iff he).2
  linarith [show (1-a/2)*exp a=((2-a)*exp a)/2 by ring]

private theorem rootfun_deriv (x:ℝ) : HasDerivAt (fun z:ℝ => (2-z)*exp z) ((1-x)*exp x) x := by
  convert ((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)).mul (hasDerivAt_exp x) using 1
  · rfl
  · simp only [Pi.sub_apply,id_eq]
    ring

theorem exists_unique_root : ∃! a:ℝ, IsRoot a := by
  let f : ℝ→ℝ := fun z => (2-z)*exp z
  have hc : Continuous f := by fun_prop
  have h1 : 2<f 1 := by
    change 2 < (2-1)*exp 1
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : f 2<2 := by simp [f]
  have hi : (2:ℝ) ∈ Set.Icc (f 2) (f 1) := ⟨h2.le,h1.le⟩
  have him := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) hc.continuousOn hi
  obtain ⟨a,ha,he⟩ := him
  have hlt : 1<a := lt_of_le_of_ne ha.1 (by intro h; rw [←h] at he; linarith)
  have hgt : a<2 := lt_of_le_of_ne ha.2 (by intro h; rw [h] at he; linarith)
  refine ⟨a,⟨hlt,hgt,he⟩,?_⟩
  have hanti : StrictAntiOn f (Set.Icc (1:ℝ) 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 1 2) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    change deriv (fun z:ℝ => (2-z)*exp z) x<0
    rw [(rootfun_deriv x).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [hx.1]) (exp_pos _)
  intro b hb
  exact hanti.injOn ⟨hb.1.le,hb.2.1.le⟩ ha (hb.2.2.trans he.symm)

theorem lowerF_pos {a s:ℝ} (ha:IsRoot a) (hs:0<s) : 0<lowerF a s := by
  unfold lowerF
  apply div_pos _ hs
  rw [sub_pos,exp_lt_exp]
  nlinarith [mul_pos (show 0<a from lt_trans (by norm_num) ha.1) hs]

private theorem lower_diff_deriv (a s:ℝ) :
    HasDerivAt (fun t:ℝ => exp (-(1-a/2)*t)-exp (-t))
      (exp (-s)-(1-a/2)*exp (-(1-a/2)*s)) s := by
  convert (((hasDerivAt_id s).const_mul (-(1-a/2))).exp).sub ((hasDerivAt_id s).neg.exp) using 1
  · rfl
  · simp only [Pi.neg_apply,id_eq]
    ring

theorem lower_diff_max {a:ℝ} (ha:IsRoot a) (s:ℝ) :
    exp (-(1-a/2)*s)-exp (-s) ≤ exp (-(1-a/2)*2)-exp (-2) := by
  let f : ℝ→ℝ := fun t => exp (-(1-a/2)*t)-exp (-t)
  have hc : Continuous f := by fun_prop
  have hd : Differentiable ℝ f := by fun_prop
  have ha0 : 0<a := by linarith [ha.1]
  have hder (t:ℝ) : deriv f t = exp (-t) - exp (-a-(1-a/2)*t) := by
    change deriv (fun t:ℝ => exp (-(1-a/2)*t)-exp (-t)) t = _
    rw [(lower_diff_deriv a t).deriv]
    rw [show (1-a/2)*exp (-(1-a/2)*t) = exp (-a)*exp (-(1-a/2)*t) by rw [←root_identity ha],←exp_add]
    congr 2
    ring
  have hleft : MonotoneOn f (Set.Iic 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuousOn hd.differentiableOn
    intro t ht
    rw [interior_Iic] at ht
    rw [hder,sub_nonneg,exp_le_exp]
    have ht' : t<2 := ht
    nlinarith [mul_nonneg ha0.le (show 0≤2-t by linarith)]
  have hright : AntitoneOn f (Set.Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn hd.differentiableOn
    intro t ht
    rw [interior_Ici] at ht
    rw [hder,sub_nonpos,exp_le_exp]
    have ht' : 2<t := ht
    nlinarith [mul_nonneg ha0.le (show 0≤t-2 by linarith)]
  by_cases hs:s≤2
  · exact hleft hs (by exact le_rfl) hs
  · exact hright (by exact le_rfl) (le_of_not_ge hs) (le_of_not_ge hs)

theorem lowerF_two (a:ℝ) :
    lowerF a 2 = (exp a-1)/(2*exp 2) := by
  unfold lowerF
  have he : -(1-a/2)*2=a-2 := by ring
  rw [he,exp_sub,exp_neg]
  field_simp [Real.exp_ne_zero]

theorem sharpConstant_formula {a:ℝ} (ha:IsRoot a) :
    sharpConstant a=(a/2)^2/(8*lowerF a 2) := by
  have ha0 : 0<a := by linarith [ha.1]
  have he : exp a-1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr ha0)).ne'
  rw [sharpConstant,lowerF_two]
  field_simp [he,Real.exp_ne_zero]
  ring

theorem sharpConstant_pos {a:ℝ} (ha:IsRoot a) : 0<sharpConstant a := by
  rw [sharpConstant_formula ha]
  exact div_pos (sq_pos_of_pos (by linarith [ha.1])) (mul_pos (by norm_num) (lowerF_pos ha (by norm_num)))

theorem lower_variational {a δ b:ℝ} (ha:IsRoot a) (hδ:0<δ) (hb:b<sharpConstant a) :
    ∃ s>0, ∃ g>0, b*δ^2<g ∧ s*g+lowerF a s<(a/2)*δ := by
  have ht : 0<a/2 := by linarith [ha.1]
  have hF : 0<lowerF a 2 := lowerF_pos ha (by norm_num)
  let s := 4*lowerF a 2/(a/2*δ)
  have hs : 0<s := div_pos (by positivity) (mul_pos ht hδ)
  have hsEq : s*(a/2*δ)=4*lowerF a 2 := (div_mul_cancel₀ _ (mul_pos ht hδ).ne')
  have hbound : s*lowerF a s≤2*lowerF a 2 := by
    unfold lowerF
    rw [mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact lower_diff_max ha s
  have hhalf : lowerF a s≤a/2*δ/2 := by
    apply le_of_mul_le_mul_left _ hs
    linarith [hsEq]
  let c := sharpConstant a * δ^2
  have hc : 0<c := mul_pos (sharpConstant_pos ha) (sq_pos_of_pos hδ)
  have hbc : b*δ^2<c := mul_lt_mul_of_pos_right hb (sq_pos_of_pos hδ)
  have hcs : s*c=a/2*δ/2 := by
    dsimp [s,c]
    rw [sharpConstant_formula ha]
    field_simp [ht.ne',hδ.ne',hF.ne']
    ring
  let g := (max 0 (b*δ^2)+c)/2
  have hmax : max 0 (b*δ^2)<c := max_lt hc hbc
  have hg : 0<g := by dsimp [g]; linarith [le_max_left 0 (b*δ^2)]
  have hgb : b*δ^2<g := by dsimp [g]; linarith [le_max_right 0 (b*δ^2)]
  have hgc : g<c := by dsimp [g]; linarith
  refine ⟨s,hs,g,hg,hgb,?_⟩
  linarith [mul_lt_mul_of_pos_left hgc hs]
#print axioms exists_unique_root
#print axioms lower_variational
end ErdosSarkozySharp
