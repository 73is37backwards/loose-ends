module
public import problems.alesker_zonoid_moments.lean.FacetFirstVariation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

namespace AleskerMoment.General
open scoped BigOperators
open Finset Set
noncomputable section

/-- The actual integer segment generators in the radial counterexample. -/
def smallU : Fin 5 → Vec 4 :=
  ![![3,1,-1,0],![3,-1,-1,0],![2,0,-1,-1],![2,0,-1,1],![1,0,0,0]]

def smallV : Fin 3 → Vec 4 := ![![0,1,0,0],![-1,0,1,0],![-1,0,0,1]]

def l1Ball : Set (Vec 3) := {x | ∑ i, |x i| ≤ 1}

def smallEmbed : Vec 3 →ₗ[ℝ] Vec 4 where
  toFun x := ![-x 1-x 2,x 0,x 1,x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp; ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp; ring

def smallK : Set (Vec 4) := smallEmbed '' l1Ball

private theorem l1Ball_nonempty : l1Ball.Nonempty := by
  refine ⟨0,?_⟩
  simp [l1Ball]

private theorem l1Ball_coord_bound {x : Vec 3} (hx : x∈l1Ball) (i : Fin 3) : |x i|≤1 := by
  have h : |x i| ≤ ∑ j : Fin 3, |x j| := Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (mem_univ i)
  exact h.trans hx

private theorem l1Ball_compact : IsCompact l1Ball := by
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin 3=> (-1:ℝ)) (fun _=>1))).of_isClosed_subset
  · exact isClosed_le (continuous_finsetSum _ (fun i _=>continuous_abs.comp (continuous_apply i))) continuous_const
  · intro x hx
    exact ⟨fun i=>(abs_le.mp (l1Ball_coord_bound hx i)).1,fun i=>(abs_le.mp (l1Ball_coord_bound hx i)).2⟩

private theorem l1Ball_convex : Convex ℝ l1Ball := by
  intro x hx y hy a b ha hb hab
  change (∑ i : Fin 3, |x i|)≤1 at hx
  change (∑ i : Fin 3, |y i|)≤1 at hy
  change (∑ i : Fin 3, |(a • x + b • y) i|)≤1
  calc
    _≤∑ i : Fin 3, (a*|x i| + b*|y i|) := by
      apply Finset.sum_le_sum
      intro i hi
      change |a*x i+b*y i|≤_
      calc
        _≤ |a*x i|+|b*y i| := abs_add_le _ _
        _=_ := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _=a*(∑ i : Fin 3, |x i|)+b*(∑ i : Fin 3, |y i|) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _≤1 := by
      calc
        _≤a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _=1 := by simpa using hab

private theorem l1Ball_neg {x : Vec 3} (hx : x∈l1Ball) : -x∈l1Ball := by
  simpa only [l1Ball, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg] using hx

theorem smallK_centered : CenteredConvex smallK := by
  refine ⟨l1Ball_nonempty.image _,l1Ball_compact.image ?_,l1Ball_convex.linear_image _,?_⟩
  · apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 1).neg.sub (continuous_apply 2)
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨-y,l1Ball_neg hy,smallEmbed.map_neg y⟩

private theorem dot_embed (n : Vec 4) (x : Vec 3) :
    dotV n (smallEmbed x)=∑ i : Fin 3, x i*dotV n (smallV i) := by
  simp [dotV,smallEmbed,smallV,Fin.sum_univ_three,Fin.sum_univ_four]
  ring

private def unitVec (i : Fin 3) : Vec 3 := fun j=>if j=i then 1 else 0

private theorem unitVec_mem (i : Fin 3) : unitVec i∈l1Ball := by
  change (∑ j : Fin 3, |unitVec i j|)≤1
  fin_cases i <;> norm_num [unitVec,Fin.sum_univ_three]

private theorem unitVec_embed (i : Fin 3) : smallEmbed (unitVec i)=smallV i := by
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [smallEmbed,unitVec,smallV]

private theorem smallV_mem (i : Fin 3) : smallV i∈smallK :=
  ⟨unitVec i,unitVec_mem i,unitVec_embed i⟩

private theorem dot_neg (n x : Vec 4) : dotV n (-x)= -dotV n x := by
  simp [dotV, mul_neg, Finset.sum_neg_distrib]

def maxSupport (n : Vec 4) : ℝ :=
  max |dotV n (smallV 0)| (max |dotV n (smallV 1)| |dotV n (smallV 2)|)

private theorem maxSupport_bound (n : Vec 4) (i : Fin 3) : |dotV n (smallV i)|≤maxSupport n := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem maxSupport_nonneg (n : Vec 4) : 0≤maxSupport n :=
  (abs_nonneg _).trans (maxSupport_bound n 0)

private theorem dot_smallK_le (n : Vec 4) {y : Vec 4} (hy : y∈smallK) : dotV n y≤maxSupport n := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [dot_embed]
  calc
    _≤∑ i : Fin 3, |x i| * maxSupport n := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _≤|x i*dotV n (smallV i)| := le_abs_self _
        _=|x i| * |dotV n (smallV i)| := abs_mul _ _
        _≤_ := mul_le_mul_of_nonneg_left (maxSupport_bound n i) (abs_nonneg _)
    _=(∑ i : Fin 3, |x i|)*maxSupport n := by rw [Finset.sum_mul]
    _≤maxSupport n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (maxSupport_nonneg n)

theorem smallK_support (n : Vec 4) : supportValue smallK n=maxSupport n := by
  have hb : BddAbove ((dotV n) '' smallK) := ⟨maxSupport n,by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := ha
    exact dot_smallK_le n hy⟩
  have hs : ∀ i : Fin 3, |dotV n (smallV i)|≤supportValue smallK n := by
    intro i
    have hp : dotV n (smallV i)≤supportValue smallK n := le_csSup hb ⟨smallV i,smallV_mem i,rfl⟩
    have hn : dotV n (-(smallV i))≤supportValue smallK n := le_csSup hb
      ⟨-(smallV i),smallK_centered.2.2.2 _ (smallV_mem i),rfl⟩
    rw [dot_neg] at hn
    exact abs_le.mpr ⟨by linarith,hp⟩
  apply le_antisymm
  · exact csSup_le (smallK_centered.1.image _) (by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := ha
      exact dot_smallK_le n hy)
  · exact max_le (hs 0) (max_le (hs 1) (hs 2))

private theorem det3_fun (A : Fin 3→Fin 3→ℝ) :
    Matrix.det A = A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1-
      A 0 1*A 1 0*A 2 2+A 0 1*A 1 2*A 2 0+
      A 0 2*A 1 0*A 2 1-A 0 2*A 1 1*A 2 0 := by
  exact Matrix.det_fin_three (Matrix.of A)

def smallNormals : Fin 10 → Vec 4 :=
  ![![0,2,0,0],![0,1,-1,-1],![0,-1,1,-1],![2,2,4,0],![0,1,1,1],
    ![0,-1,-1,1],![-2,2,-4,0],![0,0,0,2],![-2,0,-6,-2],![2,0,6,-2]]

theorem small_normal_exact (f : Fin 10) : facetNormal smallU f=smallNormals f := by
  funext i
  unfold facetNormal
  rw [det3_fun]
  fin_cases f <;> fin_cases i <;> norm_num [smallU,basis,smallNormals,Fin.succAbove]

theorem smallU_generic : GenericFourDim smallU := by
  intro f j
  rw [small_normal_exact]
  fin_cases f <;> fin_cases j <;> norm_num [smallNormals,smallU,omitIdx,dotV,Fin.sum_univ_four]

theorem small_radial_exact :
    (∑ f : Fin 10, 32 * supportValue smallK (facetNormal smallU f) *
      realSign (dotV (facetNormal smallU f) (smallU (omitIdx f 0))) *
      realSign (dotV (facetNormal smallU f) (smallU (omitIdx f 1))) *
      dotV (smallU (omitIdx f 0)) (smallU (omitIdx f 1))) = -64 := by
  simp_rw [small_normal_exact,smallK_support]
  norm_num [Fin.sum_univ_succ,smallNormals,smallU,smallV,omitIdx,realSign,maxSupport,dotV,Fin.sum_univ_four,max_def]

end
#print axioms smallK_centered
#print axioms smallK_support
#print axioms small_normal_exact
#print axioms smallU_generic
#print axioms small_radial_exact
end AleskerMoment.General
