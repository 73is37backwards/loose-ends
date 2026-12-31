module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
open scoped BigOperators Topology
open Finset Filter MeasureTheory MvPolynomial
namespace AleskerMoment
noncomputable section

private theorem orthogonal_weightedSum_coeff {d m : ℕ} (U : Fin m → Vec d)
    (x : Fin m → ℝ) (z : Vec d) :
    z ∈ weightedSum (fun i=>centeredSegment (U i)) x ↔
    ∃ t : Fin m → ℝ, (∀ i, -1 ≤ t i ∧ t i ≤ 1) ∧
      z = ∑ i, (x i*t i) • U i := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose t ht ht' hEq using hv
    refine ⟨t,fun i=>⟨ht i,ht' i⟩,?_⟩
    apply sum_congr rfl
    intro i hi
    rw [hEq i,smul_smul]
  · rintro ⟨t,ht,rfl⟩
    refine ⟨fun i=>t i • U i,fun i=>⟨t i,(ht i).1,(ht i).2,rfl⟩,?_⟩
    simp_rw [smul_smul]

private theorem orthogonal_weightedSum_compact {d m : ℕ} (U : Fin m → Vec d)
    (x : Fin m → ℝ) : IsCompact (weightedSum (fun i=>centeredSegment (U i)) x) := by
  let C : Set (Fin m→ℝ) := Set.univ.pi (fun _=>Set.Icc (-1:ℝ) 1)
  let f : (Fin m→ℝ) → Vec d := fun t=>∑ i,(x i*t i) • U i
  have he : weightedSum (fun i=>centeredSegment (U i)) x = f '' C := by
    ext z
    rw [orthogonal_weightedSum_coeff]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i _=>ht i,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i=>ht i (Set.mem_univ _),rfl⟩
  rw [he]
  exact (isCompact_univ_pi (fun _ : Fin m=>isCompact_Icc)).image (by fun_prop)

def orthoU {d m : ℕ} (U : Fin m → Vec d) : Fin (m+1) → Vec (d+1) :=
  Fin.cons (Fin.cons 1 (fun _=>0)) (fun i=>Fin.cons 0 (U i))

private theorem ortho_head {d m : ℕ} (U : Fin m → Vec d) (s : ℝ)
    (x : Fin m → ℝ) (t : Fin (m+1)→ℝ) :
    (∑ i, ((Fin.cons (α := fun _=>ℝ) s x) i*t i) • orthoU U i) 0 = s*t 0 := by
  simp [Fin.sum_univ_succ,orthoU,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

private theorem ortho_tail {d m : ℕ} (U : Fin m → Vec d) (s : ℝ)
    (x : Fin m → ℝ) (t : Fin (m+1)→ℝ) (j:Fin d) :
    (∑ i, ((Fin.cons (α := fun _=>ℝ) s x) i*t i) • orthoU U i) j.succ =
      (∑ i, (x i*t i.succ) • U i) j := by
  simp [Fin.sum_univ_succ,orthoU,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

private theorem ortho_mem {d m : ℕ} (U : Fin m → Vec d) (s : ℝ)
    (x : Fin m → ℝ) (hs : 0≤s) (z : Vec (d+1)) :
    z ∈ weightedSum (fun i=>centeredSegment (orthoU U i)) (Fin.cons (α := fun _=>ℝ) s x) ↔
      z 0 ∈ Set.Icc (-s) s ∧
      (fun j=>z j.succ) ∈ weightedSum (fun i=>centeredSegment (U i)) x := by
  simp only [orthogonal_weightedSum_coeff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,fun j=>t j.succ,fun j=>ht j.succ,?_⟩
    · rw [ortho_head]
      constructor
      · have H:=mul_le_mul_of_nonneg_left (ht 0).1 hs
        linarith
      · have H:=mul_le_mul_of_nonneg_left (ht 0).2 hs
        linarith
    · funext j
      exact ortho_tail U s x t j
  · rintro ⟨hz,t,ht,hEq⟩
    let a:ℝ:=if s=0 then 0 else z 0/s
    have ha: -1≤a ∧ a≤1 := by
      dsimp [a]
      split_ifs with h
      · norm_num
      · have hs':0<s:=lt_of_le_of_ne hs (Ne.symm h)
        exact ⟨(le_div_iff₀ hs').mpr (by linarith [hz.1]),(div_le_iff₀ hs').mpr (by linarith [hz.2])⟩
    have heq : z 0=s*a := by
      dsimp [a]
      split_ifs with h
      · subst s; linarith [hz.1,hz.2]
      · field_simp [h]
    refine ⟨Fin.cons (α := fun _=>ℝ) a t,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa using ha
      · simpa using ht j
    · funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · rw [ortho_head]; simpa using heq
      · rw [ortho_tail]
        simpa using congrFun hEq j

private theorem radial_split {d:ℕ} (q:ℕ) (z:Vec (d+1)) :
    radialWeight q z = ((z 0)^2+∑ j:Fin d,(z j.succ)^2)^q := by
  rw [radialWeight,Fin.sum_univ_succ]

private theorem orthogonal_even_integral (s : ℝ) (hs : 0≤s) (j:ℕ) :
    (∫ t in Set.Icc (-s) s,t^(2*j)) = 2/(2*(j:ℝ)+1)*s^(2*j+1) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -s≤s),integral_pow]
  push_cast
  have hp:(-s)^(2*j+1) = -(s^(2*j+1)):=by
    simp only [pow_succ (-s) (2*j),pow_succ s (2*j),pow_mul (-s) 2 j,pow_mul s 2 j,neg_sq]
    ring
  rw [hp]
  ring

/-- Actual orthogonal product integral identity, proved by the volume-preserving
coordinate splitting, compactness, binomial expansion and Fubini. -/
theorem orthogonal_fubini_geometry (d m q : ℕ) (U : Fin m → Vec d) (s : ℝ)
    (x : Fin m → ℝ) (hs : 0≤s) (_hx : ∀i,0≤x i) :
    (∫ z in weightedSum (fun i=>centeredSegment (orthoU U i)) (Fin.cons (α := fun _=>ℝ) s x),
      radialWeight q z) =
      ∑ j∈range (q+1),(2*(q.choose j:ℝ)/(2*(j:ℝ)+1))*s^(2*j+1)*
        (∫ z in weightedSum (fun i=>centeredSegment (U i)) x,radialWeight (q-j) z) := by
  let K:=weightedSum (fun i=>centeredSegment (U i)) x
  let L:=weightedSum (fun i=>centeredSegment (orthoU U i)) (Fin.cons (α := fun _=>ℝ) s x)
  let R:=Set.Icc (-s) s ×ˢ K
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) 0
  let g : ℝ × Vec d → ℝ := fun z=>(z.1^2+∑ j:Fin d,(z.2 j)^2)^q
  have he:MeasurePreserving e volume volume:=volume_preserving_piFinSuccAbove _ _
  have hK:IsCompact K:=orthogonal_weightedSum_compact U x
  have hL:IsCompact L:=orthogonal_weightedSum_compact (orthoU U) (Fin.cons (α := fun _=>ℝ) s x)
  have hR:IsCompact R:=isCompact_Icc.prod hK
  have hab : (fun z:Vec (d+1)=>Set.indicator R g (e z)) = Set.indicator L (radialWeight q) := by
    funext z
    have hmem : e z ∈ R ↔ z∈L := by
      change z 0∈Set.Icc (-s) s ∧ (fun j=>z j.succ)∈K ↔ z∈L
      exact (ortho_mem U s x hs z).symm
    by_cases hz : z ∈ L
    · rw [Set.indicator_of_mem (hmem.mpr hz),Set.indicator_of_mem hz]
      exact (radial_split q z).symm
    · rw [Set.indicator_of_notMem (hmem.not.mpr hz),Set.indicator_of_notMem hz]
  have htransform : (∫ z in L,radialWeight q z) = ∫ z in R,g z := by
    rw [←integral_indicator hL.measurableSet,←hab,he.integral_comp',integral_indicator hR.measurableSet]
  let F : ℕ→ℝ×Vec d→ℝ := fun j z=>(q.choose j:ℝ)*z.1^(2*j)*radialWeight (q-j) z.2
  have hF : ∀ j, Continuous (F j) := by
    intro j
    unfold F radialWeight
    fun_prop
  have hsum : ∀ z:ℝ×Vec d,g z=∑j∈range (q+1),F j z := by
    intro z
    dsimp [g,F,radialWeight]
    rw [add_pow]
    apply sum_congr rfl
    intro j hj
    rw [←pow_mul]
    ring
  have hsplit : (∫ z in R,g z) = ∑ j∈range (q+1),∫ z in R,F j z := by
    simp_rw [hsum]
    exact integral_finsetSum _ (fun j _=>(hF j).continuousOn.integrableOn_compact hR)
  rw [htransform,hsplit]
  apply sum_congr rfl
  intro j hj
  simp only [F,mul_assoc]
  rw [integral_const_mul,show R=Set.Icc (-s) s ×ˢ K from rfl,Measure.volume_eq_prod,
    setIntegral_prod_mul (fun t:ℝ=>t^(2*j)) (radialWeight (d:=d) (q-j)) (Set.Icc (-s) s) K,orthogonal_even_integral s hs j]
  ring

end
#print axioms orthogonal_fubini_geometry
end AleskerMoment
