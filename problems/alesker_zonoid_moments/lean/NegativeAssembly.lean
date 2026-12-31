module
public import problems.alesker_zonoid_moments.lean.GenericMoment
public import problems.alesker_zonoid_moments.lean.ExtrusionAlgebra
public import problems.alesker_zonoid_moments.lean.StretchAlgebra
public import problems.alesker_zonoid_moments.lean.ProductAlgebra
@[expose] public section
open scoped BigOperators
open Finset MvPolynomial MeasureTheory

namespace AleskerMoment
noncomputable section

def SegmentMomentNegative (d : ℕ) (weight : Vec d → ℝ) : Prop :=
  ∃ (m : ℕ) (U : Fin m → Vec d) (P : MvPolynomial (Fin m) ℝ) (ν : Fin m→₀ℕ),
    MomentPoly (fun i=>centeredSegment (U i)) weight P ∧ P.coeff ν<0

theorem eval_directionalPolynomial {d : ℕ} (e : Vec d) (q : ℕ) (x : Vec d) :
    eval x (directionalPolynomial e q)=directionalWeight e q x := by
  simp [directionalPolynomial,directionalWeight,eval_linear_form]

theorem eval_radialPolynomial (d q : ℕ) (x : Vec d) :
    eval x (radialPolynomial d q)=radialWeight q x := by
  simp [radialPolynomial,radialWeight]

theorem generic_directional_negative (hPoly : PublishedMomentPolynomiality)
    (hLP : PublishedLPTileFormula) :
    SegmentMomentNegative 3 (directionalWeight GenericWitness.e1 2) := by
  obtain ⟨P,_,hP⟩:=hPoly 3 7 (fun i=>centeredSegment (GenericWitness.U i))
    (directionalPolynomial GenericWitness.e1 2) (fun i=>centeredSegment_zonoid _)
  have hp : MomentPoly (fun i=>centeredSegment (GenericWitness.U i))
      (directionalWeight GenericWitness.e1 2) P := by
    simpa only [eval_directionalPolynomial] using hP
  refine ⟨7,GenericWitness.U,P,squarefreeIndex univ,hp,?_⟩
  rw [GenericWitness.generic_fourth_coeff hLP P hp]
  norm_num

/-- All operations below are on actual segment generators, so there is no
unproved closure claim about general zonoids under these transformations. -/
def extrudedGenerators {m : ℕ} (U : Fin m → Vec 3) : Fin (m+1) → Vec 3 :=
  Fin.cons GenericWitness.e1 U

def stretchedGenerators {m : ℕ} (M : ℝ) (U : Fin m → Vec 3) : Fin m → Vec 3 :=
  fun i j => if j=0 then M*U i j else U i j

def orthogonalGenerators {d m : ℕ} (U : Fin m → Vec d) : Fin (m+1) → Vec (d+1) :=
  Fin.cons (Fin.cons 1 (fun _=>0)) (fun i=>Fin.cons 0 (U i))

def mixedWeight3 (q j : ℕ) (x : Vec 3) : ℝ :=
  x 0^(2*j)*(x 1^2+x 2^2)^(q-j)

def mixedPolynomial3 (q j : ℕ) : MvPolynomial (Fin 3) ℝ :=
  X 0^(2*j)*(X 1^2+X 2^2)^(q-j)

theorem eval_mixedPolynomial3 (q j : ℕ) (x : Vec 3) :
    eval x (mixedPolynomial3 q j)=mixedWeight3 q j x := by
  simp [mixedPolynomial3,mixedWeight3]

theorem mixedWeight3_top (q : ℕ) :
    mixedWeight3 q q = directionalWeight GenericWitness.e1 q := by
  funext x
  simp [mixedWeight3,directionalWeight,GenericWitness.e1,Fin.sum_univ_three]

/-- Exact ordinary Fubini input for the longitudinal extrusion. The
measure is the restricted Lebesgue measure on the two-dimensional
projection, and a,b are the lower and upper endpoints of the fibres.
This premise states actual endpoint integral identities and integrability,
not any coefficient conclusion. In the ordinary proof, convexity gives
interval fibres; extrusion adds [-s,s] to each nonempty fibre, then the
one-variable antiderivative of x^(2q) gives both identities. -/
def ExtrusionFubiniInput : Prop :=
  ∀ (m q : ℕ) (U : Fin m → Vec 3) (x : Fin m → ℝ), 2≤q → (∀i,0≤x i) →
    ∃ (μ : Measure (Vec 2)) (a b : Vec 2 → ℝ),
      (∀ k≤2*q+1,Integrable (fun y=>a y^k) μ) ∧
      (∀ k≤2*q+1,Integrable (fun y=>b y^k) μ) ∧
      (∫ z in weightedSum (fun i=>centeredSegment (U i)) x,
        directionalWeight GenericWitness.e1 2 z) =
        (∫ y,(b y^5-a y^5)/5 ∂μ) ∧
      ∀ s:ℝ,0≤s →
        (∫ z in weightedSum (fun i=>centeredSegment (extrudedGenerators U i)) (Fin.cons s x),
          directionalWeight GenericWitness.e1 q z) =
          (∫ y,((b y+s)^(2*q+1)-(a y-s)^(2*q+1))/(2*(q:ℝ)+1) ∂μ)

/-- Standard affine change of variables with determinant M and the
binomial expansion, stated as an identity of actual weighted integrals. -/
def StretchChangeOfVariablesInput : Prop :=
  ∀ (m q : ℕ) (U : Fin m → Vec 3) (M : ℝ) (x : Fin m → ℝ),
    0<M → (∀i,0≤x i) →
    (∫ z in weightedSum (fun i=>centeredSegment (stretchedGenerators M U i)) x,
      radialWeight q z) =
      M*∑ j∈range (q+1),((q.choose j:ℝ)*M^(2*j))*
        (∫ z in weightedSum (fun i=>centeredSegment (U i)) x,mixedWeight3 q j z)

/-- Standard orthogonal-product Fubini and the one-variable even-power
integral, stated on actual Minkowski sums of segments. -/
def OrthogonalFubiniInput : Prop :=
  ∀ (d m q : ℕ) (U : Fin m → Vec d) (s : ℝ) (x : Fin m → ℝ),
    0≤s → (∀i,0≤x i) →
    (∫ z in weightedSum (fun i=>centeredSegment (orthogonalGenerators U i)) (Fin.cons s x),
      radialWeight q z) =
      ∑ j∈range (q+1),(2*(q.choose j:ℝ)/(2*(j:ℝ)+1))*s^(2*j+1)*
        (∫ z in weightedSum (fun i=>centeredSegment (U i)) x,radialWeight (q-j) z)

theorem longitudinal_negative (hPoly : PublishedMomentPolynomiality)
    (hF : ExtrusionFubiniInput) {q : ℕ} (hq : 2≤q)
    (hbase : SegmentMomentNegative 3 (directionalWeight GenericWitness.e1 2)) :
    SegmentMomentNegative 3 (directionalWeight GenericWitness.e1 q) := by
  obtain ⟨m,U,P,ν,hP,hneg⟩:=hbase
  obtain ⟨R,_,hR⟩:=hPoly 3 (m+1)
    (fun i=>centeredSegment (extrudedGenerators U i))
    (directionalPolynomial GenericWitness.e1 q) (fun i=>centeredSegment_zonoid _)
  have hr : MomentPoly (fun i=>centeredSegment (extrudedGenerators U i))
      (directionalWeight GenericWitness.e1 q) R := by
    simpa only [eval_directionalPolynomial] using hR
  refine ⟨m+1,extrudedGenerators U,R,ν.cons (2*q-4),hr,?_⟩
  apply extrusion_negative_of_fibers (β:=Vec 2) hq P R ν hneg
  intro x hx
  obtain ⟨μ,a,b,ha,hb,hp,hr'⟩:=hF m q U x hq hx
  refine ⟨μ,a,b,ha,hb,?_ ,?_⟩
  · rw [hP x hx,hp]
  · intro s hs
    have hnonneg : ∀ i : Fin (m+1), 0≤Fin.cons (α:=fun _=>ℝ) s x i := by
      intro i
      refine Fin.cases (motive:=fun i=>0≤Fin.cons (α:=fun _=>ℝ) s x i) ?_ ?_ i
      · simpa only [Fin.cons_zero] using hs
      · intro j; simpa only [Fin.cons_succ] using hx j
    rw [hr (Fin.cons s x) hnonneg,hr' s hs]

theorem stretch_negative_segments (hPoly : PublishedMomentPolynomiality)
    (hF : StretchChangeOfVariablesInput) {q : ℕ} (hq : 0<q)
    (hbase : SegmentMomentNegative 3 (directionalWeight GenericWitness.e1 q)) :
    SegmentMomentNegative 3 (radialWeight q) := by
  classical
  obtain ⟨m,U,P,ν,hP,hneg⟩:=hbase
  have hex : ∀ j:ℕ, ∃ R : MvPolynomial (Fin m) ℝ,
      MomentPoly (fun i=>centeredSegment (U i)) (mixedWeight3 q j) R := by
    intro j
    obtain ⟨R,_,hR⟩:=hPoly 3 m (fun i=>centeredSegment (U i))
      (mixedPolynomial3 q j) (fun i=>centeredSegment_zonoid _)
    exact ⟨R,by simpa only [eval_mixedPolynomial3] using hR⟩
  choose T hT using hex
  have htop : MomentPoly (fun i=>centeredSegment (U i)) (mixedWeight3 q q) P := by
    rwa [mixedWeight3_top]
  let T' : ℕ → MvPolynomial (Fin m) ℝ := fun j=>if j=q then P else T j
  have hT' : ∀ j, MomentPoly (fun i=>centeredSegment (U i)) (mixedWeight3 q j) (T' j) := by
    intro j
    by_cases h : j=q
    · subst j; simpa [T'] using htop
    · simpa [T',h] using hT j
  have hRex : ∀ M : ℝ, ∃ R : MvPolynomial (Fin m) ℝ,
      MomentPoly (fun i=>centeredSegment (stretchedGenerators M U i)) (radialWeight q) R := by
    intro M
    obtain ⟨R,_,hR⟩:=hPoly 3 m (fun i=>centeredSegment (stretchedGenerators M U i))
      (radialPolynomial 3 q) (fun i=>centeredSegment_zonoid _)
    exact ⟨R,by simpa only [eval_radialPolynomial] using hR⟩
  choose R hR using hRex
  have hneg' : (T' q).coeff ν<0 := by simpa [T'] using hneg
  obtain ⟨M,hM,hnegM⟩:=negative_stretch_of_eval q hq T' R ν hneg' (by
    intro M hM x hx
    rw [hR M x hx,hF m q U M x hM hx]
    apply congrArg (fun z:ℝ=>M*z)
    apply Finset.sum_congr rfl
    intro j hj
    rw [hT' j x hx])
  exact ⟨m,stretchedGenerators M U,R M,ν,hR M,hnegM⟩

theorem orthogonal_negative_segments (hPoly : PublishedMomentPolynomiality)
    (hF : OrthogonalFubiniInput) {d q : ℕ}
    (hbase : SegmentMomentNegative d (radialWeight q)) :
    SegmentMomentNegative (d+1) (radialWeight q) := by
  classical
  obtain ⟨m,U,P,ν,hP,hneg⟩:=hbase
  have hex : ∀ j:ℕ, ∃ R : MvPolynomial (Fin m) ℝ,
      MomentPoly (fun i=>centeredSegment (U i)) (radialWeight j) R := by
    intro j
    obtain ⟨R,_,hR⟩:=hPoly d m (fun i=>centeredSegment (U i))
      (radialPolynomial d j) (fun i=>centeredSegment_zonoid _)
    exact ⟨R,by simpa only [eval_radialPolynomial] using hR⟩
  choose T hT using hex
  let T' : ℕ → MvPolynomial (Fin m) ℝ := fun j=>if j=q then P else T j
  have hT' : ∀ j, MomentPoly (fun i=>centeredSegment (U i)) (radialWeight j) (T' j) := by
    intro j
    by_cases h : j=q
    · subst j; simpa [T'] using hP
    · simpa [T',h] using hT j
  obtain ⟨R,_,hR⟩:=hPoly (d+1) (m+1)
    (fun i=>centeredSegment (orthogonalGenerators U i))
    (radialPolynomial (d+1) q) (fun i=>centeredSegment_zonoid _)
  have hr : MomentPoly (fun i=>centeredSegment (orthogonalGenerators U i))
      (radialWeight q) R := by simpa only [eval_radialPolynomial] using hR
  have hneg' : (T' q).coeff ν<0 := by simpa [T'] using hneg
  refine ⟨m+1,orthogonalGenerators U,R,orthogonalExponent ν,hr,?_⟩
  apply orthogonal_extension_negative q T' R ν hneg'
  intro s x hs hx
  have hnonneg : ∀ i : Fin (m+1), 0≤Fin.cons (α:=fun _=>ℝ) s x i := by
    intro i
    refine Fin.cases (motive:=fun i=>0≤Fin.cons (α:=fun _=>ℝ) s x i) ?_ ?_ i
    · simpa only [Fin.cons_zero] using hs
    · intro j; simpa only [Fin.cons_succ] using hx j
  rw [hr (Fin.cons s x) hnonneg,hF d m q U s x hs hx]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hT' (q-j) x hx]

theorem all_negative_segment_families
    (hPoly : PublishedMomentPolynomiality) (hLP : PublishedLPTileFormula)
    (hE : ExtrusionFubiniInput) (hS : StretchChangeOfVariablesInput)
    (hO : OrthogonalFubiniInput) {d q : ℕ} (hd:3≤d) (hq:2≤q) :
    SegmentMomentNegative d (radialWeight q) := by
  have h3 := stretch_negative_segments hPoly hS (by omega : 0<q)
    (longitudinal_negative hPoly hE hq (generic_directional_negative hPoly hLP))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hd
  clear hd
  induction n with
  | zero => simpa using h3
  | succ n ih =>
      rw [← Nat.add_assoc]
      exact orthogonal_negative_segments hPoly hO ih

theorem universal_not_positive
    (hPoly : PublishedMomentPolynomiality) (hLP : PublishedLPTileFormula)
    (hE : ExtrusionFubiniInput) (hS : StretchChangeOfVariablesInput) (hO : OrthogonalFubiniInput)
    {d q : ℕ} (hd:3≤d) (hq:2≤q) : ¬UniversalPositive d q := by
  obtain ⟨m,U,P,ν,hP,hneg⟩:=all_negative_segment_families hPoly hLP hE hS hO hd hq
  intro h
  exact not_lt_of_ge (h m (fun i=>centeredSegment (U i)) P (fun i=>centeredSegment_zonoid _) hP ν) hneg

end
#print axioms all_negative_segment_families
#print axioms universal_not_positive
end AleskerMoment
