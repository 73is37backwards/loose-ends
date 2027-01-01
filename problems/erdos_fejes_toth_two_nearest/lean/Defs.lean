module
public import Mathlib
@[expose] public section

namespace EFTNearest
open scoped BigOperators

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The first and second distances count distinct neighbours; ties are allowed. -/
structure NearestData {n : ℕ} (p : Fin n → Point) where
  first : Fin n → Fin n
  a : Fin n → ℝ
  b : Fin n → ℝ
  first_ne : ∀ i, first i ≠ i
  a_eq : ∀ i, a i = dist (p i) (p (first i))
  a_pos : ∀ i, 0 < a i
  a_le_b : ∀ i, a i ≤ b i
  all_ge : ∀ i j, j ≠ i → a i ≤ dist (p i) (p j)
  other_ge : ∀ i j, j ≠ i → j ≠ first i → b i ≤ dist (p i) (p j)
  attained : ∀ i, ∃ j, j ≠ i ∧ j ≠ first i ∧ b i = dist (p i) (p j)

noncomputable def nearestSum {n : ℕ} {p : Fin n → Point} (d : NearestData p) : ℝ :=
  ∑ i, (d.a i + d.b i) / 2

/-- Every configuration of at least three distinct points has nearest data. -/
theorem nearestData_exists {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point)
    (hp : Function.Injective p) : Nonempty (NearestData p) := by
  classical
  have hfirst (i : Fin n) : (Finset.univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have firstEx (i : Fin n) := Finset.exists_min_image (Finset.univ.erase i) (fun j => dist (p i) (p j)) (hfirst i)
  choose f hf hmin using firstEx
  have hne (i : Fin n) : f i ≠ i := (Finset.mem_erase.mp (hf i)).1
  have hsecond (i : Fin n) : ((Finset.univ.erase i).erase (f i)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (hf i),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have secondEx (i : Fin n) := Finset.exists_min_image ((Finset.univ.erase i).erase (f i))
    (fun j => dist (p i) (p j)) (hsecond i)
  choose g hg hgmin using secondEx
  have hg1 (i : Fin n) : g i ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (hg i)).2).1
  have hg2 (i : Fin n) : g i ≠ f i := (Finset.mem_erase.mp (hg i)).1
  refine ⟨{
    first := f
    a := fun i => dist (p i) (p (f i))
    b := fun i => dist (p i) (p (g i))
    first_ne := hne
    a_eq := fun _ => rfl
    a_pos := ?_
    a_le_b := ?_
    all_ge := ?_
    other_ge := ?_
    attained := fun i => ⟨g i,hg1 i,hg2 i,rfl⟩ }⟩
  · intro i
    exact dist_pos.mpr (fun he => hne i (hp he).symm)
  · intro i
    exact hmin i _ (Finset.mem_erase.mpr ⟨hg1 i,Finset.mem_univ _⟩)
  · intro i j hj
    exact hmin i j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  · intro i j hj hjf
    exact hgmin i j (Finset.mem_erase.mpr ⟨hjf,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩)

/-- The numerical nearest distances do not depend on tie-breaking. -/
theorem nearestData_unique {n : ℕ} {p : Fin n → Point} (d e : NearestData p) :
    d.a = e.a ∧ d.b = e.b := by
  have ha (i : Fin n) : d.a i = e.a i := by
    apply le_antisymm
    · rw [e.a_eq]; exact d.all_ge i _ (e.first_ne i)
    · rw [d.a_eq]; exact e.all_ge i _ (d.first_ne i)
  refine ⟨funext ha,funext (fun i => ?_)⟩
  have both (d e : NearestData p) : d.b i ≤ e.b i := by
    by_cases hfirst : d.first i=e.first i
    · obtain ⟨j,hji,hjf,hjb⟩ := e.attained i
      rw [hjb]; apply d.other_ge i j hji
      rwa [hfirst]
    · calc
        d.b i ≤ dist (p i) (p (e.first i)) := d.other_ge i _ (e.first_ne i) (Ne.symm hfirst)
        _ = e.a i := (e.a_eq i).symm
        _ ≤ e.b i := e.a_le_b i
  exact le_antisymm (both d e) (both e d)

end EFTNearest
