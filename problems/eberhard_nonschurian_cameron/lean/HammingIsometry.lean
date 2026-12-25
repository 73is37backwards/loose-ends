module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true

open scoped BigOperators
namespace Cameron
variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]

/-- Hamming distance, as the literal number of unequal coordinates. -/
def hammingCount (x y : ι → A) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

omit [Fintype A] [DecidableEq ι] in
theorem hammingCount_sum (x y : ι → A) :
    hammingCount x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  exact (Finset.sum_boole (R := ℕ) (fun i => x i ≠ y i) Finset.univ).symm

omit [Fintype A] in
/-- Splitting off one coordinate makes the dependence on its replacement
letter completely explicit. -/
theorem hammingCount_update (x o : ι → A) (i : ι) (a : A) :
    hammingCount x (Function.update o i a) =
      (∑ j ∈ Finset.univ.erase i, if x j ≠ o j then 1 else 0) + (if x i ≠ a then 1 else 0) := by
  rw [hammingCount_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · simp

omit [Fintype A] [DecidableEq ι] in
private theorem hammingCount_one (x y : ι → A) (h : hammingCount x y=1) :
    ∃ i, x i ≠ y i ∧ ∀ j, j≠i → x j=y j := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have himem : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [hi]; simp
  refine ⟨i,(Finset.mem_filter.mp himem).2,?_⟩
  intro j hj
  by_contra hn
  have hjmem : j ∈ Finset.univ.filter (fun j => x j ≠ y j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  rw [hi,Finset.mem_singleton] at hjmem
  exact hj hjmem

omit [Fintype A] in
private theorem hammingCount_atMostOne (x y : ι → A) (i : ι)
    (h : ∀ j, j≠i → x j=y j) : hammingCount x y≤1 := by
  unfold hammingCount
  refine (Finset.card_le_card (show Finset.univ.filter (fun j => x j ≠ y j) ⊆ {i} from ?_)).trans ?_
  · intro j hj
    simp only [Finset.mem_singleton]
    by_contra hn
    exact (Finset.mem_filter.mp hj).2 (h j hn)
  · simp

omit [Fintype A] in
private theorem hammingCount_two_lower (x y : ι → A) (i j : ι) (hij : i≠j)
    (hi : x i≠y i) (hj : x j≠y j) : 2≤hammingCount x y := by
  unfold hammingCount
  have hsub : ({i,j} : Finset ι) ⊆ Finset.univ.filter (fun k => x k ≠ y k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [hi,hj]
  have hcard := Finset.card_le_card hsub
  simpa [hij] using hcard

omit [Fintype A] in
private theorem update_dist_one (o : ι → A) (i : ι) (a : A) (ha : a≠o i) :
    hammingCount (Function.update o i a) o = 1 := by
  have he : Finset.univ.filter (fun j => Function.update o i a j ≠ o j) = {i} := by
    ext j
    by_cases hj : j=i
    · subst j; simp [ha]
    · simp [hj]
  simp [hammingCount,he]

/-- An isometry of a finite Hamming product decomposes into one coordinate
permutation and independent permutations of the alphabet in each coordinate. -/
theorem hamming_isometry_decompose (φ : Equiv.Perm (ι → A))
    (hiso : ∀ x y, hammingCount (φ x) (φ y) = hammingCount x y)
    (a b : A) (hab : a ≠ b) : ∃ π : Equiv.Perm ι, ∃ g : ι → Equiv.Perm A,
      ∀ x i, φ x (π i) = g i (x i) := by
  classical
  let o : ι → A := fun _ => a
  let axis := fun i c => Function.update o i c
  have hb : ∀ i, hammingCount (φ (axis i b)) (φ o)=1 := by
    intro i
    rw [hiso]
    exact update_dist_one o i b hab.symm
  have hchoose : ∀ i, ∃ j, φ (axis i b) j≠φ o j ∧ ∀ k, k≠j → φ (axis i b) k=φ o k :=
    fun i => hammingCount_one _ _ (hb i)
  choose π hπdiff hπsame using hchoose
  have haxis : ∀ i c k, k≠π i → φ (axis i c) k=φ o k := by
    intro i c k hk
    by_cases hca : c=a
    · rw [hca]
      have he : axis i a=o := by funext l; by_cases h : l=i <;> simp [axis,o,h]
      rw [he]
    · have h1 : hammingCount (φ (axis i c)) (φ o)=1 := by
        rw [hiso]
        exact update_dist_one o i c hca
      obtain ⟨j,hjd,hjs⟩ := hammingCount_one _ _ h1
      by_cases hj : j=π i
      · exact hjs k (by rwa [hj])
      · have hdist : 2≤hammingCount (φ (axis i c)) (φ (axis i b)) :=
          hammingCount_two_lower _ _ j (π i) hj
            (by rw [hπsame i j hj]; exact hjd)
            (by rw [hjs (π i) (Ne.symm hj)]; exact Ne.symm (hπdiff i))
        have hle : hammingCount (axis i c) (axis i b)≤1 := by
          apply hammingCount_atMostOne _ _ i
          intro l hl
          simp [axis,Function.update_of_ne hl]
        rw [hiso] at hdist
        omega
  have hπinj : Function.Injective π := by
    intro i j hij
    by_contra hne
    have hlower : 2≤hammingCount (axis i b) (axis j b) := by
      apply hammingCount_two_lower _ _ i j hne
      · simp [axis,o,Function.update_of_ne hne,hab.symm]
      · simp [axis,o,Function.update_of_ne (Ne.symm hne),hab]
    have hupper : hammingCount (φ (axis i b)) (φ (axis j b))≤1 := by
      apply hammingCount_atMostOne _ _ (π i)
      intro k hk
      rw [hπsame i k hk, hπsame j k (by rwa [← hij])]
    rw [hiso] at hupper
    omega
  let πe := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπinj)
  let g := fun i c => φ (axis i c) (π i)
  have hginj : ∀ i, Function.Injective (g i) := by
    intro i c d heq
    have hword : φ (axis i c)=φ (axis i d) := by
      funext k
      by_cases hk : k=π i
      · rw [hk]; exact heq
      · rw [haxis i c k hk,haxis i d k hk]
    have hh := congrFun (φ.injective hword) i
    simpa [axis] using hh
  let ge := fun i => Equiv.ofBijective (g i) (Finite.injective_iff_bijective.mp (hginj i))
  refine ⟨πe,ge,?_⟩
  intro x i
  change φ x (π i)=g i (x i)
  let c := (ge i).symm (φ x (π i))
  have hc : g i c = φ x (π i) := (ge i).apply_symm_apply _
  have haxis_eq : ∀ d, φ (axis i d)=Function.update (φ o) (π i) (g i d) := by
    intro d
    funext k
    by_cases hk : k=π i
    · subst k; simp [g]
    · rw [Function.update_of_ne hk]
      exact haxis i d k hk
  have hmin : hammingCount (φ x) (φ (axis i c)) ≤ hammingCount (φ x) (φ (axis i (x i))) := by
    rw [haxis_eq,haxis_eq,hammingCount_update,hammingCount_update,hc]
    simp
  rw [hiso,hiso] at hmin
  change hammingCount x (Function.update o i c) ≤ hammingCount x (Function.update o i (x i)) at hmin
  rw [hammingCount_update,hammingCount_update] at hmin
  have hcx : c=x i := by
    by_contra hn
    simp [Ne.symm hn] at hmin
  exact hc.symm.trans (congrArg (g i) hcx)

end Cameron
