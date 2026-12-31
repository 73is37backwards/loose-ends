module
public import problems.dense_cyclic_sums.lean.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

/-- A matching covering every indexed occurrence is exactly an ordering of the
second summands with distinct sums. This bridge does not treat repeated labels
as identical vertices. -/
theorem full_matching_orders {G C : Type*} [DecidableEq G] [DecidableEq C]
    [Add G] [Fintype C] (I : DenseInstance G C) (_hX : I.X=univ)
    (hY : I.Y.card=Fintype.card C) (M : Finset (Edge G C))
    (hM : M ⊆ I.edges) (hm : IsMatching M) (hcard : M.card=Fintype.card C) :
    ∃ y : C → G, Function.Injective y ∧ univ.image y=I.Y ∧
      Function.Injective (fun x => I.label x+y x) := by
  have hproj : (M.image Prod.fst).card=Fintype.card C := by
    rw [card_image_of_injOn, hcard]
    intro a ha b hb hab
    exact hm.injX a ha b hb hab
  have hxall : M.image Prod.fst=(univ : Finset C) :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hproj])
  have hex : ∀ i : C, ∃ e ∈ M, e.1=i := by
    intro i
    have hi : i ∈ M.image Prod.fst := by rw [hxall]; simp
    exact mem_image.mp hi
  choose q hq hqx using hex
  let y : C → G := fun i => (q i).2.1
  have hy : Function.Injective y := by
    intro a b hab
    have hh := hm.injY _ (hq a) _ (hq b) hab
    exact (hqx a).symm.trans ((congrArg Prod.fst hh).trans (hqx b))
  have hmem : ∀ i : C, y i ∈ I.Y ∧ (q i).2.2∈I.Z ∧ I.label i+y i=(q i).2.2 := by
    intro i
    have hh := (I.mem_edges (q i)).mp (hM (hq i))
    rw [hqx i] at hh
    exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2⟩
  have hyset : univ.image y=I.Y := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (hmem i).1
    · rw [card_image_of_injective _ hy, card_univ, hY]
  refine ⟨y,hy,hyset,?_⟩
  intro a b hab
  have hab' : (q a).2.2=(q b).2.2 :=
    (hmem a).2.2.symm.trans (hab.trans (hmem b).2.2)
  have hh := hm.injZ _ (hq a) _ (hq b) hab'
  exact (hqx a).symm.trans ((congrArg Prod.fst hh).trans (hqx b))

/-- Literal formulation of Lu–Wang–Zhang Conjecture 8.13. The threshold may
depend on ε but is uniform in n, k, the indexed sequence and Y. -/
def Conjecture813 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k → k < n →
    ∀ x : Fin k → ZMod n, ∀ Y : Finset (ZMod n), Y.card=k →
      (1/2+ε)*(n:ℝ) ≤ ((univ.image x).card:ℝ) →
      ∃ y : Fin k → ZMod n, Function.Injective y ∧ univ.image y=Y ∧
        Function.Injective (fun i => x i+y i)

end DenseCyclicSums
