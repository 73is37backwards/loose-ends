module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Geometry
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators NNReal
open MeasureTheory Set
namespace GapRatio
noncomputable section
set_option maxHeartbeats 500000

def kernel (r a x:ℝ) : ℝ :=
  if a≤x then Real.exp (-r*(x-a)) else 0

def kernelNN (r a x:ℝ) : ℝ≥0 := Real.toNNReal (kernel r a x)

def envelope (r:ℝ) (A:Finset ℝ) (x:ℝ) : ℝ :=
  (A.sup (fun a=>kernelNN r a x):ℝ≥0)

theorem kernel_nonneg (r a x:ℝ) : 0≤kernel r a x := by
  unfold kernel; split <;> positivity

@[simp] theorem kernelNN_coe (r a x:ℝ) : (kernelNN r a x:ℝ)=kernel r a x :=
  Real.coe_toNNReal _ (kernel_nonneg _ _ _)

theorem envelope_nonneg (r:ℝ) (A:Finset ℝ) (x:ℝ) : 0≤envelope r A x := by
  unfold envelope; positivity

theorem kernel_le_envelope (r:ℝ) (A:Finset ℝ) (a x:ℝ) (ha:a∈A) :
    kernel r a x≤envelope r A x := by
  rw [←kernelNN_coe]
  exact_mod_cast (Finset.le_sup (f:=fun a=>kernelNN r a x) ha)

theorem envelope_le (r:ℝ) (A:Finset ℝ) (x B:ℝ) (hB:0≤B)
    (h:∀ a∈A,kernel r a x≤B) : envelope r A x≤B := by
  rw [←Real.coe_toNNReal B hB]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro a ha
  apply NNReal.coe_le_coe.mp
  rw [kernelNN_coe,Real.coe_toNNReal _ hB]
  exact h a ha

@[simp] theorem envelope_empty (r x:ℝ) : envelope r ∅ x=0 := by simp [envelope]

theorem envelope_insert (r a x:ℝ) (A:Finset ℝ) :
    envelope r (insert a A) x=max (kernel r a x) (envelope r A x) := by
  classical
  unfold envelope
  rw [Finset.sup_insert]
  rw [NNReal.coe_max,kernelNN_coe]

theorem envelope_union (r:ℝ) (A B:Finset ℝ) (x:ℝ) :
    envelope r (A∪B) x=max (envelope r A x) (envelope r B x) := by
  classical
  unfold envelope
  rw [Finset.sup_union]
  rfl

theorem kernel_translate (r a t x:ℝ) :
    kernel r (a+t) x=kernel r a (x-t) := by
  unfold kernel
  by_cases h : a+t≤x
  · have H : a≤x-t := by linarith
    rw [ite_eq_left h,ite_eq_left H,show x-(a+t)=x-t-a by ring]
  · have H : ¬a≤x-t := by intro H;apply h;linarith
    simp [h,H]

theorem envelope_translate (r:ℝ) (A:Finset ℝ) (t x:ℝ) :
    envelope r (A.image (fun a=>a+t)) x=envelope r A (x-t) := by
  classical
  unfold envelope
  rw [Finset.sup_image]
  congr 1
  apply congrArg A.sup
  funext a
  exact congrArg Real.toNNReal (kernel_translate r a t x)

theorem kernel_integrable (r a:ℝ) (hr:0<r) : Integrable (kernel r a) := by
  have H := integrableOn_exp_mul_Ioi (a:=-r) (by linarith) a
  have H' : IntegrableOn (fun x:ℝ=>Real.exp (-r*x)) (Ici a) :=
    by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have H'' := H'.const_mul (Real.exp (r*a))
  have he : kernel r a = (Ici a).indicator (fun x=>Real.exp (r*a)*Real.exp (-r*x)) := by
    funext x
    unfold kernel
    by_cases h : a≤x
    · simp [Set.indicator,Set.mem_Ici,h,←Real.exp_add]
      ring
    · simp [Set.indicator,Set.mem_Ici,h]
  rw [he,integrable_indicator_iff measurableSet_Ici]
  exact H''

theorem integral_kernel (r a:ℝ) (hr:0<r) :
    (∫ x,kernel r a x)=1/r := by
  have he : kernel r a = (Ici a).indicator (fun x=>Real.exp (r*a)*Real.exp (-r*x)) := by
    funext x
    unfold kernel
    by_cases h : a≤x
    · simp [Set.indicator,Set.mem_Ici,h,←Real.exp_add]
      ring
    · simp [Set.indicator,Set.mem_Ici,h]
  rw [he,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -r<0)]
  have he' : Real.exp (r*a)*Real.exp (-r*a)=1 := by rw [←Real.exp_add,show r*a+-r*a=0 by ring,Real.exp_zero]
  field_simp [hr.ne']
  simpa only [neg_mul] using he'

theorem envelope_integrable (r:ℝ) (A:Finset ℝ) (hr:0<r) :
    Integrable (envelope r A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [show envelope r ∅=(0:ℝ→ℝ) from funext (fun x=>envelope_empty r x)]
    exact integrable_zero ℝ ℝ volume
  | insert a A ha ih =>
    have H := (kernel_integrable r a hr).sup ih
    have he : envelope r (insert a A) = kernel r a ⊔ envelope r A := funext (fun x=>envelope_insert r a x A)
    rw [he]
    exact H

theorem envelope_integral_translate (r:ℝ) (A:Finset ℝ) (t:ℝ) :
    (∫ x,envelope r (A.image (fun a=>a+t)) x)=∫ x,envelope r A x := by
  simp_rw [envelope_translate]
  exact integral_sub_right_eq_self (envelope r A) t

theorem kernel_decay (r a ℓ x:ℝ) (hℓ:0≤ℓ) :
    Real.exp (-r*ℓ)*kernel r a (x-ℓ)≤kernel r a x := by
  by_cases h:a≤x-ℓ
  · have H:a≤x := by linarith
    simp [kernel,h,H,←Real.exp_add]
    ring_nf
    rfl
  · rw [show kernel r a (x-ℓ)=0 by simp [kernel,h],mul_zero]
    exact kernel_nonneg _ _ _

theorem envelope_decay (r:ℝ) (A:Finset ℝ) (ℓ x:ℝ) (hℓ:0≤ℓ) :
    Real.exp (-r*ℓ)*envelope r A (x-ℓ)≤envelope r A x := by
  have hpos : 0<Real.exp (-r*ℓ) := Real.exp_pos _
  rw [mul_comm]
  apply (le_div_iff₀ hpos).mp
  apply envelope_le _ _ _ _ (div_nonneg (envelope_nonneg _ _ _) hpos.le)
  intro a ha
  apply (le_div_iff₀ hpos).2
  rw [mul_comm]
  exact (kernel_decay r a ℓ x hℓ).trans (kernel_le_envelope r A a x ha)

/-- Integral of the maximum of an envelope and its shift contracts by a
fixed fraction of the added copy, for every positive width shift. -/
theorem envelope_union_contract (r:ℝ) (A:Finset ℝ) (ℓ:ℝ) (hr:0<r) (hℓ:0≤ℓ) :
    (∫ x,envelope r (A∪A.image (fun a=>a+ℓ)) x)≤
      (2-Real.exp (-r*ℓ))*(∫ x,envelope r A x) := by
  classical
  let f:=envelope r A
  let g:=envelope r (A.image (fun a=>a+ℓ))
  have hf : Integrable f:=envelope_integrable _ _ hr
  have hg : Integrable g:=envelope_integrable _ _ hr
  have hge : ∀ x,Real.exp (-r*ℓ)*g x≤min (f x) (g x) := by
    intro x
    apply le_min
    · change Real.exp (-r*ℓ)*envelope r (A.image (fun a=>a+ℓ)) x≤envelope r A x
      rw [envelope_translate]
      exact envelope_decay r A ℓ x hℓ
    · apply mul_le_of_le_one_left (envelope_nonneg _ _ _)
      exact Real.exp_le_one_iff.mpr (by nlinarith)
  have he : (fun x=>envelope r (A∪A.image (fun a=>a+ℓ)) x) = fun x=>f x+g x-min (f x) (g x) := by
    funext x
    rw [envelope_union]
    change max (f x) (g x)=_
    rcases le_total (f x) (g x) with h|h
    · rw [max_eq_right h,min_eq_left h];ring
    · rw [max_eq_left h,min_eq_right h];ring
  rw [he]
  change (∫ x, (f+g) x - (f⊓g) x)≤_
  rw [integral_sub (hf.add hg) (hf.inf hg)]
  change (∫ x,f x+g x)-(∫ x,min (f x) (g x))≤_
  rw [integral_add hf hg]
  have H := integral_mono (hg.const_mul (Real.exp (-r*ℓ))) (hf.inf hg) hge
  change (∫ x,Real.exp (-r*ℓ)*g x)≤∫ x,min (f x) (g x) at H
  rw [integral_const_mul] at H
  have H' : (∫ x,g x)=∫ x,f x := envelope_integral_translate r A ℓ
  rw [H'] at H ⊢
  nlinarith

#print axioms envelope_union_contract
end
end GapRatio

