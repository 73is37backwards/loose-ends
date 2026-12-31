module
public import problems.alesker_zonoid_moments.lean.GeneralGeometryCore
public import problems.alesker_zonoid_moments.lean.ProductAlgebra
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open scoped BigOperators Topology
open Finset Filter MeasureTheory MvPolynomial
namespace AleskerMoment.General
noncomputable section

/-- Linear coordinate inclusion, placing the given set in the zero first-coordinate hyperplane. -/
def orthogonalLift {d : ℕ} (K : Set (Vec d)) : Set (Vec (d+1)) :=
  (fun y : Vec d => Fin.cons (α := fun _=>ℝ) 0 y) '' K

def orthogonalAxis (d : ℕ) : Vec (d+1) :=
  Fin.cons (α := fun _=>ℝ) 1 (fun _=>0)

/-- Adjoin a unit segment in the orthogonal direction. All original summands
are embedded without changing any of their old coordinates. -/
def orthogonalFamily {d m : ℕ} (K : Fin m → Set (Vec d)) :
    Fin (m+1) → Set (Vec (d+1)) :=
  Fin.cons (α := fun _=>Set (Vec (d+1))) (centeredSegment (orthogonalAxis d))
    (fun i=>orthogonalLift (K i))

theorem orthogonalLift_mem {d:ℕ} (K:Set (Vec d)) (z:Vec (d+1)) :
    z ∈ orthogonalLift K ↔ z 0=0 ∧ (fun j=>z j.succ)∈K := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨rfl,hy⟩
  · rintro ⟨h0,hK⟩
    refine ⟨fun j=>z j.succ,hK,?_⟩
    funext j
    refine Fin.cases ?_ (fun _=>?_ ) j
    · exact h0.symm
    · rfl

theorem orthogonalAxis_mem {d:ℕ} (z:Vec (d+1)) :
    z ∈ centeredSegment (orthogonalAxis d) ↔
      -1≤z 0 ∧ z 0≤1 ∧ ∀ j:Fin d,z j.succ=0 := by
  constructor
  · rintro ⟨t,ht,ht',rfl⟩
    simp [orthogonalAxis,ht,ht']
  · rintro ⟨ht,ht',hz⟩
    refine ⟨z 0,ht,ht',?_⟩
    funext j
    refine Fin.cases ?_ (fun i=>?_ ) j
    · simp [orthogonalAxis]
    · simpa [orthogonalAxis] using hz i

theorem orthogonalLift_compact {d:ℕ} {K:Set (Vec d)} (hK:IsCompact K) :
    IsCompact (orthogonalLift K) := by
  exact hK.image (by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuous_const
    · exact continuous_apply j)

/-- The embedding preserves all the properties required of an origin-symmetric
compact convex summand. -/
theorem orthogonalLift_centeredConvex {d:ℕ} {K:Set (Vec d)}
    (hK:CenteredConvex K) : CenteredConvex (orthogonalLift K) := by
  refine ⟨hK.1.image _,orthogonalLift_compact hK.2.1,?_,?_⟩
  · rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    rw [orthogonalLift_mem] at hx hy ⊢
    refine ⟨?_,?_⟩
    · simp [Pi.add_apply,Pi.smul_apply,hx.1,hy.1]
    · exact (convex_iff_add_mem.mp hK.2.2.1) hx.2 hy.2 ha hb hab
  · intro x hx
    rw [orthogonalLift_mem] at hx ⊢
    exact ⟨by simp [hx.1],hK.2.2.2 _ hx.2⟩

theorem orthogonalAxis_centeredConvex (d:ℕ) :
    CenteredConvex (centeredSegment (orthogonalAxis d)) := by
  have hC:=centeredSegment_zonoid (orthogonalAxis d)
  refine ⟨hC.1,hC.2.1,?_,?_⟩
  · rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    rw [orthogonalAxis_mem] at hx hy ⊢
    have hl := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
      (mul_le_mul_of_nonneg_left hy.1 hb)
    have hu := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
      (mul_le_mul_of_nonneg_left hy.2.1 hb)
    refine ⟨?_,?_,?_⟩
    · change -1≤a*x 0+b*y 0
      linarith
    · change a*x 0+b*y 0≤1
      linarith
    · intro j
      simp [Pi.add_apply,Pi.smul_apply,hx.2.2 j,hy.2.2 j]
  · intro x hx
    rw [orthogonalAxis_mem] at hx ⊢
    refine ⟨?_,?_,?_⟩
    · change -1≤ -(x 0)
      linarith [hx.2.1]
    · change -(x 0)≤1
      linarith [hx.1]
    · intro j
      simp [hx.2.2 j]

theorem orthogonalFamily_centeredConvex {d m:ℕ} (K:Fin m→Set (Vec d))
    (hK:∀i,CenteredConvex (K i)) (i:Fin (m+1)) :
    CenteredConvex (orthogonalFamily K i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact orthogonalAxis_centeredConvex d
  · exact orthogonalLift_centeredConvex (hK j)

theorem weightedSum_general_compact {d m:ℕ} (K:Fin m→Set (Vec d))
    (hK:∀ i,IsCompact (K i)) (x:Fin m→ℝ) :
    IsCompact (weightedSum K x) := by
  let f : (Fin m→Vec d) → Vec d := fun v=>∑ i,x i • v i
  have he : weightedSum K x = f '' (Set.univ.pi K) := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,fun i _=>hv i,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,fun i=>hv i (Set.mem_univ _),rfl⟩
  rw [he]
  exact (isCompact_univ_pi hK).image (by fun_prop)

theorem orthogonalFamily_compact {d m:ℕ} (K:Fin m→Set (Vec d))
    (hK:∀ i,IsCompact (K i)) (i:Fin (m+1)) :
    IsCompact (orthogonalFamily K i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (centeredSegment_zonoid (orthogonalAxis d)).2.1
  · exact orthogonalLift_compact (hK j)

/-- Exact product membership, valid for arbitrary summands, including
degenerate sets, zero weights, and the empty family. -/
theorem orthogonalFamily_mem {d m:ℕ} (K:Fin m→Set (Vec d)) (s:ℝ)
    (x:Fin m→ℝ) (hs:0≤s) (z:Vec (d+1)) :
    z∈weightedSum (orthogonalFamily K) (Fin.cons (α := fun _=>ℝ) s x) ↔
      z 0∈Set.Icc (-s) s ∧ (fun j=>z j.succ)∈weightedSum K x := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    have h0 := (orthogonalAxis_mem (v 0)).mp (show v 0∈centeredSegment (orthogonalAxis d) from hv 0)
    have ht : ∀ i:Fin m, v i.succ 0=0 ∧ (fun j=>v i.succ j.succ)∈K i := by
      intro i
      exact (orthogonalLift_mem (K i) (v i.succ)).mp (hv i.succ)
    refine ⟨?_,⟨fun i j=>v i.succ j.succ,fun i=>(ht i).2,?_⟩⟩
    · have hEq : (∑ i,(Fin.cons (α := fun _=>ℝ) s x) i • v i) 0=s*v 0 0 := by
        simp [Fin.sum_univ_succ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fun i=>(ht i).1]
      rw [hEq]
      constructor
      · have H:=mul_le_mul_of_nonneg_left h0.1 hs
        linarith
      · have H:=mul_le_mul_of_nonneg_left h0.2.1 hs
        linarith
    · funext j
      simp [Fin.sum_univ_succ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h0.2.2]
  · rintro ⟨hz,v,hv,hEq⟩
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
    let w : Fin (m+1)→Vec (d+1) := Fin.cons (α := fun _=>Vec (d+1))
      (a • orthogonalAxis d) (fun i=>Fin.cons (α := fun _=>ℝ) 0 (v i))
    refine ⟨w,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact ⟨a,ha.1,ha.2,rfl⟩
      · exact ⟨v j,hv j,rfl⟩
    · funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa [w,Fin.sum_univ_succ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,orthogonalAxis] using heq
      · simpa [w,Fin.sum_univ_succ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,orthogonalAxis] using congrFun hEq j

private theorem general_radial_split {d:ℕ} (q:ℕ) (z:Vec (d+1)) :
    radialWeight q z = ((z 0)^2+∑ j:Fin d,(z j.succ)^2)^q := by
  rw [radialWeight,Fin.sum_univ_succ]

private theorem general_even_integral (s : ℝ) (hs : 0≤s) (j:ℕ) :
    (∫ t in Set.Icc (-s) s,t^(2*j)) = 2/(2*(j:ℝ)+1)*s^(2*j+1) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -s≤s),integral_pow]
  push_cast
  have hp:(-s)^(2*j+1) = -(s^(2*j+1)):=by
    simp only [pow_succ (-s) (2*j),pow_succ s (2*j),pow_mul (-s) 2 j,pow_mul s 2 j,neg_sq]
    ring
  rw [hp]
  ring

/-- Actual orthogonal product integral identity for arbitrary compact summands.
Convexity and symmetry are not needed for this identity itself. -/
theorem orthogonal_general_fubini (d m q : ℕ) (K : Fin m → Set (Vec d))
    (hK : ∀i,IsCompact (K i)) (s : ℝ) (x : Fin m → ℝ) (hs : 0≤s) :
    (∫ z in weightedSum (orthogonalFamily K) (Fin.cons (α := fun _=>ℝ) s x),
      radialWeight q z) =
      ∑ j∈range (q+1),(2*(q.choose j:ℝ)/(2*(j:ℝ)+1))*s^(2*j+1)*
        (∫ z in weightedSum K x,radialWeight (q-j) z) := by
  let B:=weightedSum K x
  let L:=weightedSum (orthogonalFamily K) (Fin.cons (α := fun _=>ℝ) s x)
  let R:=Set.Icc (-s) s ×ˢ B
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) 0
  let g : ℝ × Vec d → ℝ := fun z=>(z.1^2+∑ j:Fin d,(z.2 j)^2)^q
  have he:MeasurePreserving e volume volume:=volume_preserving_piFinSuccAbove _ _
  have hB:IsCompact B:=weightedSum_general_compact K hK x
  have hL:IsCompact L:=weightedSum_general_compact (orthogonalFamily K)
    (orthogonalFamily_compact K hK) (Fin.cons (α := fun _=>ℝ) s x)
  have hR:IsCompact R:=isCompact_Icc.prod hB
  have hab : (fun z:Vec (d+1)=>Set.indicator R g (e z)) = Set.indicator L (radialWeight q) := by
    funext z
    have hmem : e z ∈ R ↔ z∈L := by
      change z 0∈Set.Icc (-s) s ∧ (fun j=>z j.succ)∈B ↔ z∈L
      exact (orthogonalFamily_mem K s x hs z).symm
    by_cases hz : z ∈ L
    · rw [Set.indicator_of_mem (hmem.mpr hz),Set.indicator_of_mem hz]
      exact (general_radial_split q z).symm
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
  rw [integral_const_mul,show R=Set.Icc (-s) s ×ˢ B from rfl,Measure.volume_eq_prod,
    setIntegral_prod_mul (fun t:ℝ=>t^(2*j)) (radialWeight (d:=d) (q-j)) (Set.Icc (-s) s) B,general_even_integral s hs j]
  ring

/-- The selected negative coefficient doubles under the orthogonal extension.
This theorem assumes only actual polynomial identities, not an external
negativity result. -/
theorem orthogonal_general_negative {d m:ℕ} (q:ℕ)
    (K:Fin m→Set (Vec d)) (hK:∀i,IsCompact (K i))
    (P:ℕ→MvPolynomial (Fin m) ℝ) (R:MvPolynomial (Fin (m+1)) ℝ)
    (hP:∀ k,MomentPoly K (radialWeight k) (P k))
    (hR:MomentPoly (orthogonalFamily K) (radialWeight q) R)
    (ν:Fin m→₀ℕ) (hneg:(P q).coeff ν<0) :
    R.coeff (orthogonalExponent ν)<0 := by
  apply orthogonal_extension_negative q P R ν hneg
  intro s x hs hx
  have hnonneg:∀ i,0≤(Fin.cons (α := fun _=>ℝ) s x) i := by
    intro i
    exact Fin.cases hs (fun j=>hx j) i
  rw [hR _ hnonneg,orthogonal_general_fubini d m q K hK s x hs]
  apply sum_congr rfl
  intro j hj
  rw [hP (q-j) x hx]

/-- Polynomiality (explicitly cited in GeneralGeometryCore) provides all
moment polynomials needed for the orthogonal extension of a counterexample. -/
theorem general_negative_step (hpoly:PublishedGeneralMomentPolynomiality)
    {d q:ℕ} (h:GeneralMomentNegative d q) :
    GeneralMomentNegative (d+1) q := by
  obtain ⟨m,K,Q,ν,hK,hQ,hneg⟩:=h
  have hex : ∀ k:ℕ, ∃ P:MvPolynomial (Fin m) ℝ,
      MomentPoly K (radialWeight k) P := by
    intro k
    obtain ⟨P,_,hP⟩:=hpoly d m K (radialPolynomial d k)
      (fun i=>⟨(hK i).1,(hK i).2.1,(hK i).2.2.1⟩)
    have hEval : (fun x:Vec d=>eval x (radialPolynomial d k))=radialWeight k := by
      funext x
      simp [radialPolynomial,radialWeight]
    rw [hEval] at hP
    exact ⟨P,hP⟩
  choose P hP using hex
  have heq : P q=Q := polynomial_ext_nonnegative
    (fun x hx=>(hP q x hx).trans (hQ x hx).symm)
  have hneg' : (P q).coeff ν<0 := by rw [heq]; exact hneg
  have hL : ∀ i,CenteredConvex (orthogonalFamily K i) :=
    orthogonalFamily_centeredConvex K hK
  obtain ⟨R,_,hR⟩:=hpoly (d+1) (m+1) (orthogonalFamily K)
    (radialPolynomial (d+1) q) (fun i=>⟨(hL i).1,(hL i).2.1,(hL i).2.2.1⟩)
  have hEval : (fun x:Vec (d+1)=>eval x (radialPolynomial (d+1) q))=radialWeight q := by
    funext x
    simp [radialPolynomial,radialWeight]
  rw [hEval] at hR
  exact ⟨m+1,orthogonalFamily K,R,orthogonalExponent ν,hL,hR,
    orthogonal_general_negative q K (fun i=>(hK i).2.1) P R hP hR ν hneg'⟩

theorem general_negative_of_le (hpoly:PublishedGeneralMomentPolynomiality)
    {d D q:ℕ} (hle:d≤D) (h:GeneralMomentNegative d q) :
    GeneralMomentNegative D q := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih => exact general_negative_step hpoly ih

end
#print axioms orthogonalFamily_mem
#print axioms orthogonal_general_fubini
#print axioms orthogonal_general_negative
#print axioms general_negative_of_le
end AleskerMoment.General
