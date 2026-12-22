module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic

@[expose] public section

namespace DenseBinary
open Finset Function
noncomputable section
variable {K : Type*} [Field K]

def lineY (u v t x : K) : K := (t-u*x)/v

theorem lineY_injective {u v t : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Injective (lineY u v t) := by
  intro x y h
  unfold lineY at h
  apply (mul_left_cancel₀ hu)
  exact sub_right_inj.mp ((div_left_inj₀ hv).mp h)

theorem lineY_eq {u v t : K} (hv : v ≠ 0) (x : K) :
    u*x+v*lineY u v t x=t := by
  unfold lineY
  field_simp
  ring

variable [DecidableEq K]
def neighborhood (u v t r x : K) : Finset K :=
  {x,lineY u v t x,r*x,r⁻¹*x,r*lineY u v t x,r⁻¹*lineY u v t x}

theorem neighborhood_card_le (u v t r x : K) : (neighborhood u v t r x).card ≤ 6 := by
  unfold neighborhood
  calc
    _ ≤ _ + 1 := card_insert_le _ _
    _ ≤ _ + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ _ + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ _ + 1 + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ _ + 1 + 1 + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ = 6 := by simp

omit [DecidableEq K] in
def goodPair (u v t r x : K) : Prop :=
  x ≠ 0 ∧ lineY u v t x ≠ 0 ∧ x ≠ lineY u v t x ∧
  lineY u v t x ≠ r*x ∧ lineY u v t x ≠ r⁻¹*x

theorem goodPair_of_avoid {u v t r x : K} (hu : u≠0) (hv : v≠0)
    (hs : u+v≠0) (hr : u+v*r≠0) (hri : u+v*r⁻¹≠0)
    (hx : x∉({0,t/u,t/(u+v),t/(u+v*r),t/(u+v*r⁻¹)} : Finset K)) :
    goodPair u v t r x := by
  have H := lineY_eq (u:=u) (t:=t) hv x
  simp only [mem_insert, mem_singleton, not_or] at hx
  refine ⟨hx.1,?_,?_,?_,?_⟩
  · intro h
    apply hx.2.1
    rw [h,mul_zero,add_zero] at H
    exact (eq_div_iff hu).2 (by simpa [mul_comm] using H)
  · intro h
    apply hx.2.2.1
    rw [← h, ← add_mul] at H
    exact (eq_div_iff hs).2 (by simpa [mul_comm] using H)
  · intro h
    apply hx.2.2.2.1
    rw [h, ← mul_assoc, ← add_mul] at H
    exact (eq_div_iff hr).2 (by simpa [mul_comm] using H)
  · intro h
    apply hx.2.2.2.2
    rw [h, ← mul_assoc, ← add_mul] at H
    exact (eq_div_iff hri).2 (by simpa [mul_comm] using H)

omit [DecidableEq K] in
def neighborMap (u v t r : K) (j : Fin 6) (x : K) : K :=
  ![x,lineY u v t x,r*x,r⁻¹*x,r*lineY u v t x,r⁻¹*lineY u v t x] j

omit [DecidableEq K] in
theorem neighborMap_injective {u v t r : K} (hu : u≠0) (hv : v≠0) (hr : r≠0)
    (j : Fin 6) : Injective (neighborMap u v t r j) := by
  have hy : Injective (lineY u v t) := lineY_injective hu hv
  have hri : r⁻¹ ≠ 0 := inv_ne_zero hr
  fin_cases j <;> intro x y h
  · exact h
  · exact hy h
  · exact mul_left_cancel₀ hr h
  · exact mul_left_cancel₀ hri h
  · exact hy (mul_left_cancel₀ hr h)
  · exact hy (mul_left_cancel₀ hri h)

theorem mem_neighborhood_iff (u v t r x z : K) :
    z ∈ neighborhood u v t r x ↔ ∃ j,neighborMap u v t r j x = z := by
  rw [neighborhood]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (h|h|h|h|h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
    · exact ⟨5,h.symm⟩
  · rintro ⟨j,h⟩
    fin_cases j <;> simp [neighborMap] at h <;> aesop

variable [Fintype K]
theorem exists_good_away {u v t r : K} (hu : u≠0) (hv : v≠0)
    (hr0 : r≠0) (hs : u+v≠0) (hr : u+v*r≠0) (hri : u+v*r⁻¹≠0)
    (U : Finset K) (hN : 5+6*U.card < Fintype.card K) :
    ∃ x, goodPair u v t r x ∧ Disjoint (neighborhood u v t r x) U := by
  classical
  let Z : Finset K := {0,t/u,t/(u+v),t/(u+v*r),t/(u+v*r⁻¹)}
  let Q : Fin 6 → Finset K := fun j => univ.filter (fun x => neighborMap u v t r j x ∈ U)
  have hcZ : Z.card ≤ 5 := by
    dsimp [Z]
    calc
      _ ≤ _ + 1 := card_insert_le _ _
      _ ≤ _ + 1 + 1 := by gcongr; exact card_insert_le _ _
      _ ≤ _ + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
      _ ≤ _ + 1 + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
      _ = 5 := by simp
  have hcQ (j : Fin 6) : (Q j).card ≤ U.card := by
    apply card_le_card_of_injOn (neighborMap u v t r j)
    · intro x hx
      exact (mem_filter.mp hx).2
    · exact (neighborMap_injective hu hv hr0 j).injOn
  have hcU : (univ.biUnion Q).card ≤ 6*U.card := by
    calc
      _ ≤ ∑ j : Fin 6, (Q j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin 6,U.card := sum_le_sum fun j _ => hcQ j
      _ = _ := by simp
  have hsmall : (Z ∪ univ.biUnion Q).card < (univ : Finset K).card := by
    rw [card_univ]
    have := card_union_le Z (univ.biUnion Q)
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hxZ : x ∉ Z := fun h => hx (mem_union_left _ h)
  refine ⟨x,goodPair_of_avoid hu hv hs hr hri hxZ,Finset.disjoint_left.mpr ?_⟩
  intro z hz hU
  obtain ⟨j,hj⟩ := (mem_neighborhood_iff u v t r x z).mp hz
  apply hx
  apply mem_union_right
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj ▸ hU⟩⟩

theorem many_good_pairs {u v t r : K} (hu : u≠0) (hv : v≠0)
    (hr0 : r≠0) (hs : u+v≠0) (hr : u+v*r≠0) (hri : u+v*r⁻¹≠0)
    (k : ℕ) (hN : 5+36*k < Fintype.card K) :
    ∃ x : Fin k→K, (∀ i, goodPair u v t r (x i)) ∧
        Pairwise (fun i j => Disjoint (neighborhood u v t r (x i))
          (neighborhood u v t r (x j))) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x,hx,hdis⟩ := ih (by omega)
    let U : Finset K := univ.biUnion (fun i : Fin k => neighborhood u v t r (x i))
    have hc : U.card ≤ 6*k := by
      calc
        _ ≤ ∑ i : Fin k,(neighborhood u v t r (x i)).card := card_biUnion_le
        _ ≤ ∑ _i : Fin k,6 := sum_le_sum fun i _ => neighborhood_card_le u v t r (x i)
        _ = _ := by simp [Nat.mul_comm]
    obtain ⟨a,ha,hU⟩ := exists_good_away hu hv hr0 hs hr hri U (by omega)
    refine ⟨Fin.snoc x a,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hx j
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij
          exact False.elim (hij rfl)
        · intro _
          simp only [Fin.snoc_last,Fin.snoc_castSucc]
          apply hU.mono_right
          intro z hz
          exact mem_biUnion.mpr ⟨j',mem_univ _,hz⟩
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [Fin.snoc_last,Fin.snoc_castSucc]
          apply hU.symm.mono_left
          intro z hz
          exact mem_biUnion.mpr ⟨i',mem_univ _,hz⟩
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hdis (fun h => hij (congrArg Fin.castSucc h))

def image2 (u v : K) (L R : Finset K) : Finset K :=
  (L.product R).image (fun xy => u*xy.1+v*xy.2)

omit [Fintype K] in
theorem mem_image2 {u v z : K} {L R : Finset K} :
    z∈image2 u v L R ↔ ∃ x∈L,∃ y∈R,u*x+v*y=z := by
  simp [image2, and_assoc]

def retained (r : K) (ω : K→Bool) : Finset K :=
  univ.filter fun x => x≠0 ∧ ω x=true ∧ ω (r*x)=false ∧ ω (r⁻¹*x)=false

theorem retained_avoids {a b : K} (hb : b≠0) (ω : K→Bool) :
    (0:K)∉image2 a b (retained (-a/b) ω) (retained (-a/b) ω) := by
  intro h
  obtain ⟨x,hx,y,hy,heq⟩ := mem_image2.mp h
  simp only [retained,mem_filter,mem_univ,true_and] at hx hy
  have he : y = (-a/b)*x := by
    apply mul_left_cancel₀ hb
    field_simp
    linear_combination heq
  rw [he] at hy
  rw [hy.2.1] at hx
  exact Bool.noConfusion hx.2.2.1

def pairBits (u v t x z : K) : Bool := decide (z=x ∨ z=lineY u v t x)

theorem pair_bits_cover {u v t r x : K} (hv : v≠0) (hr0 : r≠0) (hr1 : r≠1)
    (hx : goodPair u v t r x) (ω : K→Bool)
    (hω : ∀ z∈neighborhood u v t r x, ω z=pairBits u v t x z) :
    t∈image2 u v (retained r ω) (retained r ω) := by
  let y := lineY u v t x
  change x≠0 ∧ y≠0 ∧ x≠y ∧ y≠r*x ∧ y≠r⁻¹*x at hx
  have hri1 : r⁻¹≠1 := by
    intro h
    apply hr1
    have := inv_inv r
    rw [h,inv_one] at this
    exact this.symm
  have hrx : r*x≠x := fun h => hr1 (mul_right_cancel₀ hx.1 (by simpa using h))
  have hrix : r⁻¹*x≠x := fun h => hri1 (mul_right_cancel₀ hx.1 (by simpa using h))
  have hry : r*y≠y := fun h => hr1 (mul_right_cancel₀ hx.2.1 (by simpa using h))
  have hriy : r⁻¹*y≠y := fun h => hri1 (mul_right_cancel₀ hx.2.1 (by simpa using h))
  have hxy1 : r*y≠x := by
    intro h
    apply hx.2.2.2.2
    field_simp
    linear_combination h
  have hxy2 : r⁻¹*y≠x := by
    intro h
    apply hx.2.2.2.1
    field_simp at h
    exact h
  have hxbit : ω x=true := by
    rw [hω x (by simp [neighborhood])]
    simp [pairBits]
  have hybit : ω y=true := by
    rw [hω y (by simp [neighborhood,y])]
    simp [pairBits,y]
  have hrxb : ω (r*x)=false := by
    rw [hω (r*x) (by simp [neighborhood])]
    change decide (r*x=x ∨ r*x=y)=false
    simp [hrx,Ne.symm hx.2.2.2.1]
  have hrixb : ω (r⁻¹*x)=false := by
    rw [hω (r⁻¹*x) (by simp [neighborhood])]
    change decide (r⁻¹*x=x ∨ r⁻¹*x=y)=false
    simp [hrix,Ne.symm hx.2.2.2.2]
  have hryb : ω (r*y)=false := by
    rw [hω (r*y) (by simp [neighborhood,y])]
    change decide (r*y=x ∨ r*y=y)=false
    simp [hxy1,hry]
  have hriyb : ω (r⁻¹*y)=false := by
    rw [hω (r⁻¹*y) (by simp [neighborhood,y])]
    change decide (r⁻¹*y=x ∨ r⁻¹*y=y)=false
    simp [hxy2,hriy]
  exact mem_image2.mpr ⟨x,by simp [retained,hx.1,hxbit,hrxb,hrixb],
    y,by simp [retained,hx.2.1,hybit,hryb,hriyb],lineY_eq hv x⟩
#print axioms many_good_pairs
#print axioms retained_avoids
#print axioms pair_bits_cover
end
end DenseBinary
