module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic

@[expose] public section


noncomputable section
set_option maxHeartbeats 400000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise
namespace Radnaasumberel
abbrev P := ℝ×ℝ

local instance volumeHaarP : IsAddHaarMeasure (volume:Measure P) := by
  change IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ))
  infer_instance

def det (a b : P) : ℝ := a.1*b.2-a.2*b.1
def orient (a b c : P) : ℝ := det (b-a) (c-a)
def triArea (a b c : P) : ℝ := |orient a b c|/2

def cols (a b:P) : P →ₗ[ℝ] P where
  toFun p:=p.1 • a+p.2 • b
  map_add' p q:=by ext <;> simp [Prod.smul_fst,Prod.smul_snd] <;> ring
  map_smul' r p:=by ext <;> simp [Prod.smul_fst,Prod.smul_snd] <;> ring

def stdBasis : Module.Basis (Fin 2) ℝ P := (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
lemma stdBasis0 : stdBasis 0 = (1,0) := by ext <;> simp [stdBasis,LinearEquiv.finTwoArrow]
lemma stdBasis1 : stdBasis 1 = (0,1) := by ext <;> simp [stdBasis,LinearEquiv.finTwoArrow]
lemma repr0 (p:P) : stdBasis.repr p 0=p.1 := by simp [stdBasis,LinearEquiv.finTwoArrow]
lemma repr1 (p:P) : stdBasis.repr p 1=p.2 := by simp [stdBasis,LinearEquiv.finTwoArrow]
lemma cols0 (a b:P) : cols a b (1,0)=a := by simp [cols]
lemma cols1 (a b:P) : cols a b (0,1)=b := by simp [cols]
lemma cols_det (a b:P) : LinearMap.det (cols a b)=det a b := by
  rw [← LinearMap.det_toMatrix stdBasis,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,stdBasis0,stdBasis1,repr0,repr1,cols0,cols1,det]
  ring

def baseTri : Set P := {p | 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤1}
lemma baseTri_convex : Convex ℝ baseTri := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1,hp2,hp3⟩
  rcases hq with ⟨hq1,hq2,hq3⟩
  change 0≤a*p.1+b*q.1 ∧ 0≤a*p.2+b*q.2 ∧ a*p.1+b*q.1+(a*p.2+b*q.2)≤1
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hp3 ha,mul_le_mul_of_nonneg_left hq3 hb]
lemma baseTri_hull : convexHull ℝ ({(0,0),(1,0),(0,1)} : Set P)=baseTri := by
  apply le_antisymm
  · apply convexHull_min _ baseTri_convex
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num [baseTri]
  · intro p hp
    rcases hp with ⟨hp1,hp2,hp3⟩
    let w : Fin 3→ℝ := ![1-p.1-p.2,p.1,p.2]
    let z : Fin 3→P := ![(0,0),(1,0),(0,1)]
    apply mem_convexHull_of_exists_fintype w z
    · intro i; fin_cases i <;> simp [w] <;> linarith
    · simp [w,Fin.sum_univ_three]; ring
    · intro i; fin_cases i <;> simp [z]
    · ext <;> simp [Fin.sum_univ_three,w,z]

lemma baseTri_meas : MeasurableSet baseTri := by
  unfold baseTri
  exact (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

lemma baseTri_volume : (volume:Measure P) baseTri=ENNReal.ofReal (1/2) := by
  change ((volume:Measure ℝ).prod volume) baseTri=_
  rw [Measure.prod_apply baseTri_meas]
  have hs (x:ℝ) : (volume:Measure ℝ) ((fun y:ℝ=>(x,y)) ⁻¹' baseTri) =
      (Icc 0 1).indicator (fun z:ℝ=>ENNReal.ofReal (1-z)) x := by
    by_cases h : x∈Icc (0:ℝ) 1
    · have hset : (fun y:ℝ=>(x,y)) ⁻¹' baseTri=Icc 0 (1-x) := by
        ext y
        change (0≤x ∧ 0≤y ∧ x+y≤1) ↔ (0≤y ∧ y≤1-x)
        simp only [h.1,true_and]; constructor <;> intro H <;> exact ⟨H.1,by linarith [H.2]⟩
      rw [hset,Real.volume_Icc,indicator_of_mem h,sub_zero]
    · have hset : (fun y:ℝ=>(x,y)) ⁻¹' baseTri=∅ := by
        ext y
        change (0≤x ∧ 0≤y ∧ x+y≤1) ↔ False
        refine ⟨fun H=>h ⟨H.1,by linarith [H.2.1,H.2.2]⟩,False.elim⟩
      rw [hset,measure_empty,indicator_of_notMem h]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Icc]
  have hh : ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (1-x) = ENNReal.ofReal (∫ x in Icc (0:ℝ) 1, (1-x)) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
    · exact ae_restrict_of_forall_mem measurableSet_Icc (fun x hx=>sub_nonneg.mpr hx.2)
  rw [hh,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have h1 : IntervalIntegrable (fun x:ℝ=>(1:ℝ)) volume 0 1 := continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x:ℝ=>x) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const,integral_id]
  norm_num

def hullArea (S : Set P) : ℝ := volume.real (convexHull ℝ S)

def affineCols (a b c:P) : P →ᵃ[ℝ] P := (cols (b-a) (c-a)).toAffineMap + AffineMap.const ℝ P a

lemma affineCols_apply (a b c p:P) : affineCols a b c p=p.1 • (b-a)+p.2 • (c-a)+a := rfl
lemma affineCols0 (a b c:P) : affineCols a b c (0,0)=a := by simp [affineCols_apply]
lemma affineCols1 (a b c:P) : affineCols a b c (1,0)=b := by simp [affineCols_apply]
lemma affineCols2 (a b c:P) : affineCols a b c (0,1)=c := by simp [affineCols_apply]
lemma affineCols_hull (a b c:P) : affineCols a b c '' baseTri=convexHull ℝ ({a,b,c}:Set P) := by
  rw [← baseTri_hull,AffineMap.image_convexHull]
  simp [image_insert_eq,affineCols0,affineCols1,affineCols2]

lemma translate_volume (S:Set P) (a:P) : (volume:Measure P) ((fun x=>x+a) '' S)=volume S := by
  have he : (fun x:P=>x+a) '' S=(fun x:P=>x-a) ⁻¹' S := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨x-a,h,sub_add_cancel _ _⟩
  rw [he,show (fun x:P=>x-a)=fun x=>x+(-a) by rfl,measure_preimage_add_right]

lemma affineCols_volume (a b c:P) (S:Set P) : (volume:Measure P) (affineCols a b c '' S) =
    ENNReal.ofReal |orient a b c| * volume S := by
  have he : affineCols a b c '' S = (fun p:P=>p+a) '' (cols (b-a) (c-a) '' S) := by
    rw [image_image]
    rfl
  rw [he,translate_volume,Measure.addHaar_image_linearMap,cols_det,orient]

theorem triArea_eq (a b c:P) : hullArea ({a,b,c}:Set P)=triArea a b c := by
  unfold hullArea
  rw [← affineCols_hull,measureReal_def,affineCols_volume,baseTri_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (by norm_num)]
  unfold triArea; ring

lemma triArea_nonneg (a b c:P) : 0≤triArea a b c := by unfold triArea; positivity
lemma triArea_zero_left (a b:P) : triArea a a b=0 := by simp [triArea,orient,det]
lemma triArea_zero_right (a b:P) : triArea a b b=0 := by simp [triArea,orient,det]; ring
lemma triArea_zero_outer (a b:P) : triArea a b a=0 := by simp [triArea,orient,det]
lemma triArea_swap12 (a b c:P) : triArea a b c=triArea b a c := by
  have he : orient a b c= -orient b a c := by simp [orient,det]; ring
  simp [triArea,he]
lemma triArea_swap23 (a b c:P) : triArea a b c=triArea a c b := by
  have he : orient a b c= -orient a c b := by simp [orient,det]; ring
  simp [triArea,he]

/-- The area of a triangle is convex in each vertex; absolute value of an affine form. -/
lemma triangle_convex (b c:P) : ConvexOn ℝ univ (fun a=>triArea a b c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ s t hs ht hst
  have he : orient (s • x+t • y) b c=s*orient x b c+t*orient y b c := by
    simp [orient,det]
    linear_combination -(b.1*c.2-b.2*c.1)*hst
  change |orient (s • x+t • y) b c|/2≤s*(|orient x b c|/2)+t*(|orient y b c|/2)
  rw [he]
  have H := abs_add_le (s*orient x b c) (t*orient y b c)
  rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht] at H
  linarith

#print axioms triArea_eq
#print axioms triangle_convex
end Radnaasumberel
