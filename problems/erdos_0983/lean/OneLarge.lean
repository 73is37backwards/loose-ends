module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

/-- If a set of distinct pairs exceeds its number of possible first labels by
enough, many labels have the same two second labels. The sufficient excess
is h times the cube of the number of possible second labels. -/
theorem repeated_cofactor_pairs (A Q C : Finset ℕ) (g b : ℕ → ℕ)
    (hg : ∀ a ∈ A, g a ∈ Q) (hb : ∀ a ∈ A, b a ∈ C)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, g a = g a' → b a = b a' → a = a')
    (hC : C.Nonempty) {h : ℕ} (hh : 0 < h)
    (hlarge : Q.card + h * C.card^3 ≤ A.card) :
    ∃ b₁ ∈ C, ∃ b₂ ∈ C, b₁ ≠ b₂ ∧
      ∃ U : Finset ℕ, U ⊆ Q ∧ U.card = h ∧
        ∀ q ∈ U, (∃ a ∈ A, g a = q ∧ b a = b₁) ∧
          (∃ a ∈ A, g a = q ∧ b a = b₂) := by
  classical
  let c := fun q => (A.filter (fun a => g a = q)).card
  let R := Q.filter (fun q => 2 ≤ c q)
  have hc : ∀ q, c q ≤ C.card := by
    intro q
    apply Finset.card_le_card_of_injOn b
    · intro a ha
      exact hb a (Finset.mem_filter.mp ha).1
    · intro a ha a' ha' he
      obtain ⟨haA,haq⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha'A,ha'q⟩ := Finset.mem_filter.mp ha'
      exact hinj a haA a' ha'A (haq.trans ha'q.symm) he
  have hsum : A.card = ∑ q ∈ Q, c q := Finset.card_eq_sum_card_fiberwise hg
  have hR : R ⊆ Q := Finset.filter_subset _ _
  have hsplit : Q = R ∪ (Q \ R) := (Finset.union_sdiff_of_subset hR).symm
  have hdis : Disjoint R (Q \ R) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (Finset.mem_sdiff.mp hq').2 hq
  have hrep : (∑ q ∈ R, c q) ≤ R.card * C.card := by
    calc
      _ ≤ ∑ q ∈ R, C.card := Finset.sum_le_sum (fun q _ => hc q)
      _ = _ := by simp
  have hrest : (∑ q ∈ Q \ R, c q) ≤ (Q \ R).card := by
    calc
      _ ≤ ∑ q ∈ Q \ R, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hn : ¬2 ≤ c q := fun H => (Finset.mem_sdiff.mp hq).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,H⟩)
        omega
      _ = _ := by simp
  rw [hsplit, Finset.sum_union hdis] at hsum
  rw [Finset.card_sdiff_of_subset hR] at hrest
  have hRcard := Finset.card_le_card hR
  have hbound : h * C.card^3 ≤ R.card*C.card := by omega
  have hCpos : 0 < C.card := Finset.card_pos.mpr hC
  have hbound' : h * C.card^2 ≤ R.card := by
    have H : (h*C.card^2)*C.card ≤ R.card*C.card := by
      convert hbound using 1 ; ring
    exact Nat.le_of_mul_le_mul_right H hCpos
  have hex : ∀ q ∈ R, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      (∃ a ∈ A, g a = q ∧ b a = x) ∧
      (∃ a ∈ A, g a = q ∧ b a = y) := by
    intro q hq
    have hf : 1 < (A.filter (fun a => g a = q)).card :=
      (Finset.mem_filter.mp hq).2
    obtain ⟨a,ha,a',ha',hne⟩ := Finset.one_lt_card.mp hf
    obtain ⟨haA,haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha'A,ha'q⟩ := Finset.mem_filter.mp ha'
    refine ⟨b a,hb a haA,b a',hb a' ha'A,?_,⟨a,haA,haq,rfl⟩,⟨a',ha'A,ha'q,rfl⟩⟩
    exact fun he => hne (hinj a haA a' ha'A (haq.trans ha'q.symm) he)
  let pair : ℕ → ℕ × ℕ := fun q =>
    if hq : q ∈ R then
      (Classical.choose (hex q hq), Classical.choose (Classical.choose_spec (hex q hq)).2)
    else (0,0)
  have hpair : ∀ q ∈ R, (pair q).1 ∈ C ∧ (pair q).2 ∈ C ∧ (pair q).1 ≠ (pair q).2 ∧
      (∃ a ∈ A, g a = q ∧ b a = (pair q).1) ∧
      (∃ a ∈ A, g a = q ∧ b a = (pair q).2) := by
    intro q hq
    have H := Classical.choose_spec (hex q hq)
    have H' := Classical.choose_spec H.2
    simpa [pair,dite_eq_left hq] using And.intro H.1 (And.intro H'.1 H'.2)
  have hpmap : ∀ q ∈ R, pair q ∈ C ×ˢ C := by
    intro q hq
    exact Finset.mem_product.mpr ⟨(hpair q hq).1,(hpair q hq).2.1⟩
  have hbigfiber : ∃ xy ∈ C ×ˢ C, h ≤ (R.filter (fun q => pair q = xy)).card := by
    by_contra! hno
    have hlim := Finset.card_le_mul_card_image_of_maps_to hpmap (h-1)
      (fun xy hxy => by have := hno xy hxy; omega)
    rw [Finset.card_product,← pow_two] at hlim
    have hC2 : 0 < C.card^2 := by exact Nat.pow_pos hCpos
    have H : (h-1)*C.card^2 < h*C.card^2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) hC2
    omega
  obtain ⟨xy,hxy,hlarge'⟩ := hbigfiber
  obtain ⟨U,hUR,hU⟩ := Finset.exists_subset_card_eq hlarge'
  have huR := hUR.trans (Finset.filter_subset _ _)
  have hu : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q,hq⟩ := hu
  have heq := (Finset.mem_filter.mp (hUR hq)).2
  have H := hpair q (huR hq)
  rw [heq] at H
  refine ⟨xy.1,H.1,xy.2,H.2.1,H.2.2.1,U,huR.trans hR,hU,?_⟩
  intro q' hq'
  have H' := hpair q' (huR hq')
  rw [(Finset.mem_filter.mp (hUR hq')).2] at H'
  exact H'.2.2.2

/-- The selected two-cofactor fibers provide exactly the required number of
elements. The common support has at most h + 2K primes. -/
theorem one_large_witness (A Q C : Finset ℕ) (g b : ℕ → ℕ)
    (hg : ∀ a ∈ A, g a ∈ Q) (hb : ∀ a ∈ A, b a ∈ C)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, g a = g a' → b a = b a' → a = a')
    (hsupport : ∀ a ∈ A, a.primeFactors ⊆ insert (g a) (b a).primeFactors)
    (hC : C.Nonempty) {h K r : ℕ} (hh : 0 < h)
    (hlarge : Q.card + h * C.card^3 ≤ A.card)
    (hsmall : ∀ z ∈ C, z.primeFactors.card ≤ K)
    (hbudget : h + 2*K ≤ r) (henough : r+1 ≤ 2*h) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = r+1 ∧ (B.biUnion Nat.primeFactors).card ≤ r := by
  classical
  obtain ⟨b₁,hb₁,b₂,hb₂,hne,U,hUQ,hUc,hfib⟩ :=
    repeated_cofactor_pairs A Q C g b hg hb hinj hC hh hlarge
  let V := A.filter (fun a => g a ∈ U ∧ (b a = b₁ ∨ b a = b₂))
  have hVA : V ⊆ A := Finset.filter_subset _ _
  have hmap : ∀ a ∈ V, g a ∈ U := fun a ha => (Finset.mem_filter.mp ha).2.1
  have hfib2 : ∀ q ∈ U, 2 ≤ (V.filter (fun a => g a = q)).card := by
    intro q hq
    obtain ⟨⟨a,ha,haq,hab⟩,⟨a',ha',ha'q,ha'b⟩⟩ := hfib q hq
    have H₁ : a ∈ V.filter (fun a => g a = q) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, haq.symm ▸ hq,Or.inl hab⟩,haq⟩
    have H₂ : a' ∈ V.filter (fun a => g a = q) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha', ha'q.symm ▸ hq,Or.inr ha'b⟩,ha'q⟩
    have hne' : a ≠ a' := fun he => hne (hab.symm.trans ((congrArg b he).trans ha'b))
    exact Finset.one_lt_card.mpr ⟨a,H₁,a',H₂,hne'⟩
  have hV : 2*h ≤ V.card := by
    simpa [hUc] using Finset.mul_card_image_le_card_of_maps_to hmap 2 hfib2
  obtain ⟨B,hBV,hBc⟩ := Finset.exists_subset_card_eq (henough.trans hV)
  let E := U ∪ b₁.primeFactors ∪ b₂.primeFactors
  have hEc : E.card ≤ r := by
    have J := Finset.card_union_le U b₁.primeFactors
    have L := Finset.card_union_le (U ∪ b₁.primeFactors) b₂.primeFactors
    have hb₁c := hsmall b₁ hb₁
    have hb₂c := hsmall b₂ hb₂
    dsimp [E]
    omega
  have hs : B.biUnion Nat.primeFactors ⊆ E := by
    intro l hl
    obtain ⟨a,ha,hal⟩ := Finset.mem_biUnion.mp hl
    have hVa := Finset.mem_filter.mp (hBV ha)
    have h := Finset.mem_insert.mp (hsupport a hVa.1 hal)
    rcases h with he|hf
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (he.symm ▸ hVa.2.1))
    · rcases hVa.2.2 with he|he
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ hf))
      · exact Finset.mem_union_right _ (he ▸ hf)
  exact ⟨B,hBV.trans hVA,hBc,(Finset.card_le_card hs).trans hEc⟩

/-- Actual products with a single selected large prime satisfy the abstract
support and injectivity conditions. -/
theorem one_large_product_witness (A Q C : Finset ℕ) (g b : ℕ → ℕ)
    (hg : ∀ a ∈ A, g a ∈ Q) (hb : ∀ a ∈ A, b a ∈ C)
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hpos : ∀ z ∈ C, 0 < z)
    (hprod : ∀ a ∈ A, a = g a * b a)
    (hC : C.Nonempty) {h K r : ℕ} (hh : 0 < h)
    (hlarge : Q.card + h * C.card^3 ≤ A.card)
    (hsmall : ∀ z ∈ C, z.primeFactors.card ≤ K)
    (hbudget : h + 2*K ≤ r) (henough : r+1 ≤ 2*h) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = r+1 ∧ (B.biUnion Nat.primeFactors).card ≤ r := by
  apply one_large_witness A Q C g b hg hb ?_ ?_ hC hh hlarge hsmall hbudget henough
  · intro a ha a' ha' hga hba
    rw [hprod a ha,hprod a' ha',hga,hba]
  · intro a ha
    have H := hprime (g a) (hg a ha)
    have J := hpos (b a) (hb a ha)
    have E : a.primeFactors = insert (g a) (b a).primeFactors := by
      conv_lhs => rw [hprod a ha]
      rw [Nat.primeFactors_mul H.ne_zero J.ne', H.primeFactors, Finset.singleton_union]
    rw [E]

end Erdos983Intermediate.Finite
