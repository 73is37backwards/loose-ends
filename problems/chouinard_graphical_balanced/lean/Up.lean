module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
@[expose] public section
open Finset
namespace Chouinard.Sharp

variable {α : Type*} [DecidableEq α]

private theorem sum_insert_powerset (f : Finset α → ℝ) (S : Finset α)
    (a : α) (ha : a ∉ S) (k : ℕ) :
    ∑ T ∈ (insert a S).powersetCard (k+1), f T =
      (∑ T ∈ S.powersetCard (k+1), f T) +
      (∑ T ∈ S.powersetCard k, f (insert a T)) := by
  rw [powersetCard_succ_insert ha, sum_union, sum_image]
  · intro X hX Y hY h
    have hxa : a ∉ X := fun hh => ha ((mem_powersetCard.mp hX).1 hh)
    have hya : a ∉ Y := fun hh => ha ((mem_powersetCard.mp hY).1 hh)
    have he := congrArg (fun T => T.erase a) h
    simpa [hxa,hya] using he
  · apply Finset.disjoint_left.mpr
    intro X hX hY
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hY
    exact ha ((mem_powersetCard.mp hX).1 (mem_insert_self _ _))

private theorem swap_constant (U : Finset α) (k : ℕ) (f : Finset α → ℝ)
    (hswap : ∀ (S : Finset α) (a b : α), S ⊆ U → S.card = k →
      a ∈ U → b ∈ U → a ∉ S → b ∉ S → f (insert a S) = f (insert b S))
    (A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (ha : A.card = k+1) (hb : B.card = k+1) : f A = f B := by
  classical
  by_cases h : A = B
  · rw [h]
  · have hnot : ¬ A ⊆ B := fun hsub => h (eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨a,haA,haB⟩ := not_subset.mp hnot
    have hn' : ¬ B ⊆ A := fun hsub => h ((eq_of_subset_of_card_le hsub (by omega)).symm)
    obtain ⟨b,hbB,hbA⟩ := not_subset.mp hn'
    let S := A.erase a
    have hs : S ⊆ U := (erase_subset _ _).trans hA
    have hsC : S.card = k := by simp [S, card_erase_of_mem haA, ha]
    have has : a ∉ S := notMem_erase _ _
    have hbs : b ∉ S := fun hx => hbA (mem_of_mem_erase hx)
    let A' := insert b S
    have hA' : A' ⊆ U := insert_subset (hB hbB) hs
    have ha' : A'.card = k+1 := by simp [A',card_insert_of_notMem hbs,hsC]
    have eq1 : f A = f A' := by
      have hh := hswap S a b hs hsC (hA haA) (hB hbB) has hbs
      simpa [S,A',insert_erase haA] using hh
    rw [eq1]
    exact swap_constant U k f hswap A' B hA' hB ha' hb
termination_by (A \ B).card
decreasing_by
  have he : A' \ B = (A \ B).erase a := by
    ext x
    simp [A',S,Finset.mem_sdiff]
    grind
  rw [he,card_erase_of_mem (mem_sdiff.mpr ⟨haA,haB⟩)]
  have hp : 0 < (A \ B).card := card_pos.mpr ⟨a,mem_sdiff.mpr ⟨haA,haB⟩⟩
  omega

/-- Inclusion matrix from k-subsets to (k+1)-subsets has trivial real kernel on
a ground set of size >2k. -/
theorem up_injective (k : ℕ) (U : Finset α) (hU : 2*k < U.card)
    (f : Finset α → ℝ)
    (hzero : ∀ R ⊆ U, R.card = k+1 → ∑ T ∈ R.powersetCard k, f T = 0) :
    ∀ A ⊆ U, A.card = k → f A = 0 := by
  induction k generalizing U f with
  | zero =>
    intro A hA ha
    obtain ⟨a,haU⟩ := card_pos.mp (by omega : 0 < U.card)
    have hh := hzero {a} (singleton_subset_iff.mpr haU) (by simp)
    simpa [card_eq_zero.mp ha] using hh
  | succ k ih =>
    have hswap : ∀ (S : Finset α) (a b : α), S ⊆ U → S.card = k →
      a ∈ U → b ∈ U → a ∉ S → b ∉ S → f (insert a S) = f (insert b S) := by
      intro S a b hs hsC ha hb haS hbS
      by_cases hab : a=b
      · rw [hab]
      let V := (U.erase a).erase b
      have hba : b ∈ U.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
      have hV : 2*k < V.card := by
        dsimp [V]
        rw [card_erase_of_mem hba,card_erase_of_mem ha]
        omega
      let g (T : Finset α) := f (insert a T) - f (insert b T)
      have hg : ∀ R ⊆ V, R.card = k+1 → ∑ T ∈ R.powersetCard k, g T = 0 := by
        intro R hR hc
        have hRU : R ⊆ U := hR.trans ((erase_subset _ _).trans (erase_subset _ _))
        have har : a ∉ R := fun hh => (notMem_erase _ _) (mem_of_mem_erase (hR hh))
        have hbr : b ∉ R := fun hh => (notMem_erase _ _) (hR hh)
        have h1 := hzero (insert a R) (insert_subset ha hRU) (by simp [card_insert_of_notMem har,hc])
        have h2 := hzero (insert b R) (insert_subset hb hRU) (by simp [card_insert_of_notMem hbr,hc])
        rw [sum_insert_powerset f R a har k] at h1
        rw [sum_insert_powerset f R b hbr k] at h2
        simp only [g,Finset.sum_sub_distrib]
        linarith
      have hSV : S ⊆ V := by
        intro x hx
        exact mem_erase.mpr ⟨fun h => hbS (h ▸ hx), mem_erase.mpr ⟨fun h => haS (h ▸ hx), hs hx⟩⟩
      have hh := ih V hV g hg S hSV hsC
      exact sub_eq_zero.mp hh
    intro A hA ha
    obtain ⟨R,hR⟩ := powersetCard_nonempty.mpr (by omega : k+2 ≤ U.card)
    obtain ⟨hRU,hRc⟩ := mem_powersetCard.mp hR
    have hh := hzero R hRU hRc
    have hs : ∀ T ∈ R.powersetCard (k+1), f T = f A := by
      intro T hT
      obtain ⟨hTR,hTc⟩ := mem_powersetCard.mp hT
      exact swap_constant U k f hswap T A (hTR.trans hRU) hA hTc ha
    rw [sum_congr rfl hs, sum_const, card_powersetCard,hRc,Nat.choose_succ_self_right] at hh
    have hc : (0 : ℝ) < (↑(k+2) : ℝ) := by positivity
    rw [nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hc)

end Chouinard.Sharp
