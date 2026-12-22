module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace NathansonRMinimal

/-- All representations have exactly h summands, with repetitions allowed. -/
def HasSumRep (h : ℕ) (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ t : Multiset ℕ, t.card = h ∧ t.sum = n ∧ ∀ x ∈ t, x ∈ A

def AsymptoticBasis (h : ℕ) (A : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, HasSumRep h A n

/-- Deletion criterion for every subset, including infinite deletions. -/
def rMinimal (h r : ℕ) (A : Set ℕ) : Prop :=
  ∀ S : Set ℕ, S ⊆ A → (AsymptoticBasis h (A \ S) ↔ S.encard < (r : ℕ∞))

theorem rep_mono {h n : ℕ} {A B : Set ℕ} (hAB : A ⊆ B)
    (hrep : HasSumRep h A n) : HasSumRep h B n := by
  obtain ⟨t, hc, hs, ht⟩ := hrep
  exact ⟨t, hc, hs, fun x hx => hAB (ht x hx)⟩

/-- An r-subset can be extracted from every deletion of extended cardinal at least r. -/
theorem exists_finset_of_le_encard {S : Set ℕ} {r : ℕ} (hs : (r : ℕ∞) ≤ S.encard) :
    ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ S ∧ T.card = r := by
  obtain ⟨U, hUS, hUr⟩ := Set.exists_subset_encard_eq hs
  have hUfin : U.Finite := Set.finite_of_encard_le_coe (le_of_eq hUr)
  refine ⟨hUfin.toFinset, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hUS
  · rw [hUfin.encard_eq_coe_toFinset_card] at hUr
    exact_mod_cast hUr

theorem rMinimal_of_robust_witness {h r : ℕ} {A : Set ℕ}
    (robust : ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ A → T.card < r →
      AsymptoticBasis h (A \ (↑T : Set ℕ)))
    (witness : ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ A → T.card = r →
      ∀ N : ℕ, ∃ n ≥ N, ¬ HasSumRep h (A \ (↑T : Set ℕ)) n) :
    rMinimal h r A := by
  intro S hSA
  constructor
  · intro hb
    by_contra hn
    obtain ⟨T, hTS, hc⟩ := exists_finset_of_le_encard (le_of_not_gt hn)
    obtain ⟨N, hN⟩ := hb
    obtain ⟨n, hnN, hbad⟩ := witness T (hTS.trans hSA) hc N
    apply hbad
    have hsub : A \ S ⊆ A \ (↑T : Set ℕ) := by
      intro x hx
      exact ⟨hx.1, fun hxt => hx.2 (hTS hxt)⟩
    exact rep_mono hsub (hN n hnN)
  · intro hc
    have hs : S.Finite := Set.encard_lt_top_iff.mp
      (hc.trans (by simp))
    have ht : hs.toFinset.card < r := by
      rw [hs.encard_eq_coe_toFinset_card] at hc
      exact_mod_cast hc
    simpa only [Set.Finite.coe_toFinset] using
      robust hs.toFinset (by simpa only [Set.Finite.coe_toFinset] using hSA) ht

/-- Distinct, disjoint supports guarantee survival of one representation after
fewer deletions than the specified number of representations. -/
theorem rep_avoids_small {h r n : ℕ} {A : Set ℕ} (T : Finset ℕ)
    (hT : T.card < r) (reps : Fin r → Multiset ℕ)
    (hc : ∀ i, (reps i).card = h) (hs : ∀ i, (reps i).sum = n)
    (ha : ∀ i x, x ∈ reps i → x ∈ A)
    (hd : ∀ i j, i ≠ j → Disjoint (reps i).toFinset (reps j).toFinset) :
    HasSumRep h (A \ (↑T : Set ℕ)) n := by
  classical
  by_contra hn
  have H : ∀ i : Fin r, ∃ x ∈ T, x ∈ reps i := by
    intro i
    by_contra! hno
    apply hn
    refine ⟨reps i, hc i, hs i, ?_⟩
    intro x hx
    exact ⟨ha i x hx, fun hxt => hno x hxt hx⟩
  choose f hfT hfr using H
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdis := Finset.disjoint_left.mp (hd i j hne)
    exact hdis (Multiset.mem_toFinset.mpr (hfr i))
      (Multiset.mem_toFinset.mpr (hij ▸ hfr j))
  have hsub : Finset.univ.image f ⊆ T := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hfT i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hle
  omega

#print axioms rMinimal_of_robust_witness
#print axioms rep_avoids_small

end NathansonRMinimal

