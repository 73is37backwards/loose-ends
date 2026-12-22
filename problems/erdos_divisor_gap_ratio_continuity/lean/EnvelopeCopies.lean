module

public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeCore
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators NNReal
open MeasureTheory Set Finset
namespace GapRatio
noncomputable section
set_option maxHeartbeats 500000

theorem envelope_subset (r:ℝ) {A B:Finset ℝ} (h:A⊆B) (x:ℝ) :
    envelope r A x≤envelope r B x :=
  envelope_le _ _ _ _ (envelope_nonneg _ _ _) (fun _a ha=>kernel_le_envelope _ _ _ _ (h ha))

def copyCenters (A:Finset ℝ) (ℓ:ℝ) (k:ℕ) : Finset ℝ :=
  (Finset.range k).biUnion (fun i=>A.image (fun a=>a+(i:ℝ)*ℓ))

theorem mem_copyCenters {A:Finset ℝ} {ℓ:ℝ} {k:ℕ} {x:ℝ} :
    x∈copyCenters A ℓ k ↔ ∃ i<k,∃ a∈A,x=a+(i:ℝ)*ℓ := by
  classical
  simp only [copyCenters,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,a,ha,rfl⟩
    exact ⟨i,hi,a,ha,rfl⟩
  · rintro ⟨i,hi,a,ha,rfl⟩
    exact ⟨i,hi,a,ha,rfl⟩

theorem copyCenters_mono (A:Finset ℝ) (ℓ:ℝ) : Monotone (copyCenters A ℓ) := by
  intro k j hkj x hx
  obtain ⟨i,hi,a,ha,he⟩:=mem_copyCenters.mp hx
  exact mem_copyCenters.mpr ⟨i,hi.trans_le hkj,a,ha,he⟩

theorem copyCenters_shift_subset (A:Finset ℝ) (ℓ:ℝ) (k:ℕ) :
    (copyCenters A ℓ k).image (fun x=>x+ℓ)⊆copyCenters A ℓ (k+1) := by
  intro x hx
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨i,hi,a,ha,rfl⟩:=mem_copyCenters.mp hb
  exact mem_copyCenters.mpr ⟨i+1,by omega,a,ha,by push_cast;ring⟩

theorem copyCenters_double (A:Finset ℝ) (ℓ:ℝ) (k:ℕ) :
    copyCenters A ℓ (k+1) ∪ (copyCenters A ℓ (k+1)).image (fun x=>x+ℓ) =
    copyCenters A ℓ (k+2) := by
  classical
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (copyCenters_mono A ℓ (by omega)) (copyCenters_shift_subset A ℓ _)
  · intro x hx
    obtain ⟨i,hi,a,ha,rfl⟩:=mem_copyCenters.mp hx
    by_cases h : i<k+1
    · exact Finset.mem_union.mpr (Or.inl (mem_copyCenters.mpr ⟨i,h,a,ha,rfl⟩))
    · have h' : i=k+1 := by omega
      subst i
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨a+(k:ℝ)*ℓ,mem_copyCenters.mpr ⟨k,by omega,a,ha,rfl⟩,by push_cast;ring⟩

def copyIntegral (r:ℝ) (A:Finset ℝ) (ℓ:ℝ) (k:ℕ) : ℝ :=
  ∫ x,envelope r (copyCenters A ℓ k) x

theorem copyIntegral_zero (r:ℝ) (A:Finset ℝ) (ℓ:ℝ) :
    copyIntegral r A ℓ 0=0 := by
  simp [copyIntegral,copyCenters]

theorem copyIntegral_concave (r:ℝ) (A:Finset ℝ) (ℓ:ℝ) (hr:0<r) (k:ℕ) :
    copyIntegral r A ℓ (k+2)+copyIntegral r A ℓ k≤2*copyIntegral r A ℓ (k+1) := by
  classical
  let L:=copyCenters A ℓ (k+1)
  let R:=L.image (fun x=>x+ℓ)
  let C:=(copyCenters A ℓ k).image (fun x=>x+ℓ)
  have hCL : C⊆L := copyCenters_shift_subset A ℓ k
  have hCR : C⊆R := Finset.image_subset_image (copyCenters_mono A ℓ (by omega))
  let f:=envelope r L
  let g:=envelope r R
  let h:=envelope r C
  have hf : Integrable f:=envelope_integrable r L hr
  have hg : Integrable g:=envelope_integrable r R hr
  have hh : Integrable h:=envelope_integrable r C hr
  have hmin : ∀ x,h x≤min (f x) (g x) := fun x=>le_min (envelope_subset r hCL x) (envelope_subset r hCR x)
  have H := integral_mono hh (hf.inf hg) hmin
  have he : envelope r (copyCenters A ℓ (k+2)) = fun x=>f x+g x-min (f x) (g x) := by
    funext x
    rw [←copyCenters_double A ℓ k,envelope_union]
    change max (f x) (g x)=_
    rcases le_total (f x) (g x) with h'|h'
    · rw [max_eq_right h',min_eq_left h'];ring
    · rw [max_eq_left h',min_eq_right h'];ring
  have HG : (∫ x,g x)=∫ x,f x := envelope_integral_translate r L ℓ
  have HC : (∫ x,h x)=copyIntegral r A ℓ k := envelope_integral_translate r (copyCenters A ℓ k) ℓ
  change (∫ x,h x)≤(∫ x,min (f x) (g x)) at H
  rw [HC] at H
  unfold copyIntegral at *
  rw [he]
  change (∫ x,(f+g) x-(f⊓g) x)+(∫ x,envelope r (copyCenters A ℓ k) x)≤2*∫ x,f x
  rw [integral_sub (hf.add hg) (hf.inf hg)]
  change (∫ x,f x+g x)-(∫ x,min (f x) (g x))+(∫ x,envelope r (copyCenters A ℓ k) x)≤2*∫ x,f x
  rw [integral_add hf hg,HG]
  linarith

theorem copyIntegral_increment_le (r:ℝ) (A:Finset ℝ) (ℓ:ℝ) (hr:0<r) (k:ℕ) :
    (k:ℝ)*(copyIntegral r A ℓ (k+1)-copyIntegral r A ℓ k)≤copyIntegral r A ℓ k := by
  induction k with
  | zero => simp [copyIntegral_zero]
  | succ k ih =>
    have H := copyIntegral_concave r A ℓ hr k
    have H' := mul_le_mul_of_nonneg_left (show copyIntegral r A ℓ (k+2)-copyIntegral r A ℓ (k+1)≤
      copyIntegral r A ℓ (k+1)-copyIntegral r A ℓ k by linarith) (show (0:ℝ)≤k+1 by positivity)
    push_cast
    linarith

theorem copyIntegral_normalized_decreasing (r:ℝ) (A:Finset ℝ) (ℓ:ℝ) (hr:0<r) (k:ℕ) (hk:0<k) :
    copyIntegral r A ℓ (k+1)/(k+1:ℝ)≤copyIntegral r A ℓ k/(k:ℝ) := by
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hk)).2
  have H := copyIntegral_increment_le r A ℓ hr k
  linarith

#print axioms copyIntegral_normalized_decreasing
end
end GapRatio

