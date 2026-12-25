module

public import problems.steinerberger_sphere_sequence.lean.PowerFiniteDifference

@[expose] public section


noncomputable section
namespace SphereSequence
open Set Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def symDiff (e d : E) (f : E → ℝ) (x:E) : ℝ :=
  (f (x+e+d)+f (x+e-d))/2-f x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma symDiff_eq (e d : E) (ψ:E→ℝ) (x:E) :
    symDiff e d ψ x = fd e ψ x - fdList [d,-d] ψ (x+e)/2 := by
  simp only [symDiff,fdList,fd,sub_eq_add_neg,add_assoc,add_neg_cancel,add_zero]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma fdList_sub_div (L:List E) (f g:E→ℝ) (x:E) :
    fdList L (fun x => f x-g x/2) x=fdList L f x-fdList L g x/2 := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => simp only [fdList,fd,ih]; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma fdList_shift (L:List E) (f:E→ℝ) (s x:E) :
    fdList L (fun x=>f (x+s)) x=fdList L f (x+s) := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    simp only [fdList,fd,ih]
    rw [show x+a+s=x+s+a by abel]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma fdList_comp (L M:List E) (f:E→ℝ) :
    fdList L (fdList M f)=fdList (L++M) f := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append,fdList,ih]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma fdList_symDiff (L:List E) (f g:E) (ψ:E→ℝ) (x:E) :
    fdList L (symDiff f g ψ) x=fdList (L++[f]) ψ x-fdList (L++[g,-g]) ψ (x+f)/2 := by
  rw [show symDiff f g ψ=fun y=>fdList [f] ψ y-fdList [g,-g] ψ (y+f)/2 from funext (symDiff_eq f g ψ),
    fdList_sub_div,fdList_shift,fdList_comp,fdList_comp]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma symDiff_pair_eq (e d f g : E) (ψ:E→ℝ) (x:E) :
    symDiff e d (symDiff f g ψ) x =
      fdList [e,f] ψ x - (fdList [e,g,-g] ψ (x+f))/2 -
      (fdList [d,-d,f] ψ (x+e))/2 + (fdList [d,-d,g,-g] ψ (x+e+f))/4 := by
  rw [symDiff_eq e d,show fd e (symDiff f g ψ) x=fdList [e] (symDiff f g ψ) x from rfl, fdList_symDiff,fdList_symDiff]
  simp only [List.cons_append,List.nil_append]
  ring

omit [FiniteDimensional ℝ E] in
lemma symDiff_pair_bound (α:ℝ) {B:ℝ} (hB:0≤B)
    (hder:∀ (n:ℕ) (_hn:n≤4),∀ x∈compactAnnulus (E:=E), ‖iteratedFDeriv ℝ n (powerNorm α) x‖≤B)
    {z e d f g:E} (hz:‖z‖=1) {U V:ℝ} (hU:0≤U) (hV:0≤V)
    (he:‖e‖≤U) (hf:‖f‖≤U) (hd:‖d‖≤V) (hg:‖g‖≤V) (hsmall:2*U+4*V≤1/2) :
    |symDiff e d (symDiff f g (powerNorm α)) z| ≤ B*(U^2+U*V^2+V^4/4) := by
  have h₁:=fdList_power_on_annulus α hder hz [e,f] (by simp)
    (x:=z) (by simp [stepSum]; linarith)
  have h₂:=fdList_power_on_annulus α hder hz [e,g,-g] (by simp)
    (x:=z+f) (by simp [stepSum]; linarith)
  have h₃:=fdList_power_on_annulus α hder hz [d,-d,f] (by simp)
    (x:=z+e) (by simp [stepSum]; linarith)
  have h₄:=fdList_power_on_annulus α hder hz [d,-d,g,-g] (by simp)
    (x:=z+e+f) (by
      have H:‖z+e+f-z‖≤‖e‖+‖f‖ := by
        rw [show z+e+f-z=e+f by abel]; exact norm_add_le e f
      simp [stepSum]; linarith)
  have h₁' : |fdList [e,f] (powerNorm α) z|≤B*U^2 := by
    rw [Real.norm_eq_abs,stepProd] at h₁
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul he hf (norm_nonneg f) hU]) hB)
  have h₂' : |fdList [e,g,-g] (powerNorm α) (z+f)|≤B*(U*V^2) := by
    rw [Real.norm_eq_abs,stepProd] at h₂
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,norm_neg] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (by
      rw [pow_two]; gcongr) hB)
  have h₃' : |fdList [d,-d,f] (powerNorm α) (z+e)|≤B*(U*V^2) := by
    rw [Real.norm_eq_abs,stepProd] at h₃
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,norm_neg] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left (by
      rw [pow_two, mul_comm U, mul_assoc]
      gcongr) hB)
  have h₄' : |fdList [d,-d,g,-g] (powerNorm α) (z+e+f)|≤B*V^4 := by
    rw [Real.norm_eq_abs,stepProd] at h₄
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,norm_neg] at h₄
    exact h₄.trans (mul_le_mul_of_nonneg_left (by
      rw [show V^4=V*(V*(V*V)) by ring]; gcongr) hB)
  rw [symDiff_pair_eq]
  have H := abs_add_le (fdList [e,f] (powerNorm α) z - fdList [e,g,-g] (powerNorm α) (z+f)/2 -
    fdList [d,-d,f] (powerNorm α) (z+e)/2) (fdList [d,-d,g,-g] (powerNorm α) (z+e+f)/4)
  have H' := abs_sub (fdList [e,f] (powerNorm α) z - fdList [e,g,-g] (powerNorm α) (z+f)/2)
    (fdList [d,-d,f] (powerNorm α) (z+e)/2)
  have H'' := abs_sub (fdList [e,f] (powerNorm α) z) (fdList [e,g,-g] (powerNorm α) (z+f)/2)
  simp only [abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at H H' H''
  linarith only [H,H',H'',h₁',h₂',h₃',h₄']

end SphereSequence
#print axioms SphereSequence.symDiff_pair_bound
