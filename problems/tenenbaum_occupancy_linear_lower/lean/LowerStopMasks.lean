module
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerIndependence
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerCrossing
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerLikelihoodProduct
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section

def crossingGoodPred {P:Finset ℕ} (B L:ℝ) (j:ℕ) (ω:TiltBits P) : Prop :=
  crossAt tiltY B ω j ∧ ∀i∈Icc 1 j,(tiltX ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ)

def crossingGoodAt {P:Finset ℕ} (B L:ℝ) (j:ℕ) : Finset (TiltBits P) :=
  @Finset.filter _ (crossingGoodPred B L j) (Classical.decPred _) univ

theorem mem_crossingGoodAt {P:Finset ℕ} {B L:ℝ} {j:ℕ} {ω:TiltBits P} :
    ω∈crossingGoodAt B L j ↔ crossingGoodPred B L j ω := by
  unfold crossingGoodAt
  exact ⟨fun h=>(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h |>.2,
    fun h=>(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ _,h⟩⟩

def crossingMasks (P:Finset ℕ) (B L:ℝ) (j:ℕ) : Finset (Finset P) :=
  (crossingGoodAt B L j).image (prefixTilt (tiltPrefix P j))

def crossingPrimeAt (P:Finset ℕ) (B L:ℝ) (j:ℕ) : Finset (PrimeBits P) := by
  classical
  exact univ.filter (fun ω=>prefixPrime (tiltPrefix P j) ω∈crossingMasks P B L j)

theorem crossingMask_subset {P:Finset ℕ} {B L:ℝ} {j:ℕ} {A:Finset P}
    (h:A∈crossingMasks P B L j) : A⊆tiltPrefix P j := by
  obtain ⟨x,_,rfl⟩:=mem_image.mp h
  exact filter_subset _ _

theorem prefixTilt_inter {P:Finset ℕ} (ω:TiltBits P) {S T:Finset P} (h:S⊆T) :
    prefixTilt S ω=S∩prefixTilt T ω := by
  ext i
  simp only [prefixTilt,mem_filter,mem_inter]
  exact ⟨fun ⟨hi,hω⟩=>⟨hi,h hi,hω⟩,fun ⟨hi,_,hω⟩=>⟨hi,hω⟩⟩

theorem prefixPrime_inter {P:Finset ℕ} (ω:PrimeBits P) {S T:Finset P} (h:S⊆T) :
    prefixPrime S ω=S∩prefixPrime T ω := by
  ext i
  simp only [prefixPrime,mem_filter,mem_inter]
  exact ⟨fun ⟨hi,hω⟩=>⟨hi,h hi,hω⟩,fun ⟨hi,_,hω⟩=>⟨hi,hω⟩⟩

theorem tiltN_eq_of_prefix {P:Finset ℕ} {x y:TiltBits P} {j l:ℕ}
    (hl:l≤j) (h:prefixTilt (tiltPrefix P j) x=prefixTilt (tiltPrefix P j) y) :
    tiltN x l=tiltN y l := by
  rw [tiltN_prefixMask,tiltN_prefixMask,prefixTilt_inter x (tiltPrefix_mono P hl),
    prefixTilt_inter y (tiltPrefix_mono P hl),h]

theorem tiltY_eq_of_prefix {P:Finset ℕ} {x y:TiltBits P} {j l:ℕ}
    (hl:l≤j) (h:prefixTilt (tiltPrefix P j) x=prefixTilt (tiltPrefix P j) y) :
    tiltY x l=tiltY y l := by
  unfold tiltY
  rw [tiltN_eq_of_prefix hl h]

theorem tiltX_eq_of_prefix {P:Finset ℕ} {x y:TiltBits P} {j l:ℕ}
    (hl:l≤j) (h:prefixTilt (tiltPrefix P j) x=prefixTilt (tiltPrefix P j) y) :
    tiltX x l=tiltX y l := by
  unfold tiltX
  rw [tiltN_eq_of_prefix hl h,tiltN_eq_of_prefix (by omega:l-1≤j) h]

theorem crossingGoodAt_of_mask {P:Finset ℕ} {B L:ℝ} {j:ℕ} {x y:TiltBits P}
    (h:prefixTilt (tiltPrefix P j) x=prefixTilt (tiltPrefix P j) y) :
    x∈crossingGoodAt B L j ↔ y∈crossingGoodAt B L j := by
  classical
  rw [mem_crossingGoodAt,mem_crossingGoodAt]
  unfold crossingGoodPred crossAt
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨⟨(tiltY_eq_of_prefix le_rfl h) ▸ h₁,?_⟩,?_⟩
    · intro l hl
      rw [←tiltY_eq_of_prefix hl.le h]
      exact h₂ l hl
    · intro i hi
      rw [←tiltX_eq_of_prefix (mem_Icc.mp hi).2 h]
      exact h₃ i hi
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨⟨(tiltY_eq_of_prefix le_rfl h.symm) ▸ h₁,?_⟩,?_⟩
    · intro l hl
      rw [tiltY_eq_of_prefix hl.le h]
      exact h₂ l hl
    · intro i hi
      rw [tiltX_eq_of_prefix (mem_Icc.mp hi).2 h]
      exact h₃ i hi

theorem crossingGoodAt_masks (P:Finset ℕ) (B L:ℝ) (j:ℕ) :
    crossingGoodAt (P:=P) B L j =
      univ.filter (fun ω=>prefixTilt (tiltPrefix P j) ω∈crossingMasks P B L j) := by
  ext ω
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact mem_image.mpr ⟨ω,h,rfl⟩
  · intro h
    obtain ⟨x,hx,he⟩:=mem_image.mp h
    exact (crossingGoodAt_of_mask he).mp hx

theorem crossAt_unique {Ω:Type*} {Y:Ω→ℕ→ℝ} {B:ℝ} {ω:Ω} {i j:ℕ}
    (hi:crossAt Y B ω i) (hj:crossAt Y B ω j) : i=j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact (not_lt_of_ge hi.1) (hj.2 i h)
  · exact (not_lt_of_ge hj.1) (hi.2 j h)

theorem crossingGoodAt_disjoint (P:Finset ℕ) (B L:ℝ) :
    Pairwise (fun i j=>Disjoint (crossingGoodAt (P:=P) B L i) (crossingGoodAt B L j)) := by
  classical
  intro i j hij
  rw [disjoint_left]
  intro ω hi hj
  exact hij (crossAt_unique (mem_crossingGoodAt.mp hi).1 (mem_crossingGoodAt.mp hj).1)

theorem crossingPrimeAt_disjoint (P:Finset ℕ) (B L:ℝ) :
    Pairwise (fun i j=>Disjoint (crossingPrimeAt P B L i) (crossingPrimeAt P B L j)) := by
  classical
  have H (i j:ℕ) (hij:i<j) (ω:PrimeBits P)
      (hi:ω∈crossingPrimeAt P B L i) (hj:ω∈crossingPrimeAt P B L j) : False := by
    obtain ⟨x,hx,hex⟩:=mem_image.mp (mem_filter.mp hi).2
    obtain ⟨y,hy,hey⟩:=mem_image.mp (mem_filter.mp hj).2
    have he:prefixTilt (tiltPrefix P i) x=prefixTilt (tiltPrefix P i) y := by
      rw [hex,prefixTilt_inter y (tiltPrefix_mono P hij.le),hey,
        ←prefixPrime_inter ω (tiltPrefix_mono P hij.le)]
    have hc:= (mem_crossingGoodAt.mp hx).1.1
    have hc':= (mem_crossingGoodAt.mp hy).1.2 i hij
    rw [tiltY_eq_of_prefix le_rfl he] at hc
    exact (not_lt_of_ge hc) hc'
  intro i j hij
  rw [disjoint_left]
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact H i j h ω hi hj
  · exact H j i h ω hj hi

theorem crossingGoodAt_union (P:Finset ℕ) (B L:ℝ) (N:ℕ) :
    (range (N+1)).biUnion (crossingGoodAt (P:=P) B L)=goodCross tiltX tiltY B L N := by
  classical
  ext ω
  simp only [mem_biUnion,mem_range,mem_crossingGoodAt,crossingGoodPred,goodCross,mem_filter,mem_univ,true_and]
  exact exists_congr (fun _=>and_congr (by omega) Iff.rfl)

def crossingFullMasks (P:Finset ℕ) (B L:ℝ) (N:ℕ) : Set (Finset P) :=
  {A | ∃j≤N,tiltPrefix P j∩A∈crossingMasks P B L j}

theorem prefixPrime_selected {P:Finset ℕ} (ω:PrimeBits P) (S:Finset P) :
    prefixPrime S ω=S∩selectedIndices ω := by
  ext i
  simp [prefixPrime,selectedIndices]

theorem crossingPrimeAt_union (P:Finset ℕ) (B L:ℝ) (N:ℕ) :
    (range (N+1)).biUnion (crossingPrimeAt P B L)=
      univ.filter (fun ω=>selectedIndices ω∈crossingFullMasks P B L N) := by
  ext ω
  simp only [mem_biUnion,mem_range,crossingPrimeAt,mem_filter,mem_univ,true_and,
    prefixPrime_selected]
  change (∃j, j<N+1 ∧ tiltPrefix P j∩selectedIndices ω∈crossingMasks P B L j) ↔
    ∃j≤N, tiltPrefix P j∩selectedIndices ω∈crossingMasks P B L j
  exact exists_congr (fun _=>and_congr (by omega) Iff.rfl)

theorem crossing_stopped_compare (P:Finset ℕ) (hp:∀ i:P, 1 ≤ i.val)
    (B L c:ℝ) (N:ℕ)
    (hc:∀j≤N,∀A∈crossingMasks P B L j,c≤likelihoodFactor P (tiltPrefix P j) A) :
    c*eventProb (goodCross (Ω:=TiltBits P) tiltX tiltY B L N)≤
      eventProb (univ.filter (fun ω=>selectedIndices ω∈crossingFullMasks P B L N)) := by
  classical
  rw [←crossingGoodAt_union P B L N,←crossingPrimeAt_union P B L N]
  apply stopped_likelihood _ _ N c (crossingPrimeAt_disjoint P B L) (crossingGoodAt_disjoint P B L)
  intro j hj
  rw [crossingGoodAt_masks]
  exact prefix_likelihood_event P hp (tiltPrefix P j) (crossingMasks P B L j) c
    (fun A hA=>crossingMask_subset hA) (hc j hj)

#print axioms crossingGoodAt_masks
#print axioms crossingPrimeAt_disjoint
#print axioms crossing_stopped_compare
end
end Occupancy

