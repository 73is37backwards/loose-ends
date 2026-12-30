module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import problems.erdos_0983.lean.Core
public import problems.erdos_0983.lean.FiniteUpper

@[expose] public section

namespace Erdos983Intermediate.Phase
open Finset
open scoped BigOperators

/-- All subsets of the primes up to y with at most K members. -/
def supports (y K : ℕ) : Finset (Finset ℕ) :=
  y.primesLE.powerset.filter (fun S => S.card ≤ K)

theorem supports_nonempty (y K : ℕ) : (supports y K).Nonempty := by
  refine ⟨∅,?_⟩
  simp [supports]

theorem sum_pow_le (y m : ℕ) (hy : 0<y) :
    ∑ i ∈ range m, y^i ≤ (y+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have hp := Nat.pow_le_pow_left (show y ≤ y+1 by omega) m
      have hh := Nat.mul_le_mul_right ((y+1)^m) (show 2≤y+1 by omega)
      nlinarith

theorem support_card_bound (y K : ℕ) (hy : 0<y) :
    (supports y K).card ≤ (y+1)^(K+1) := by
  classical
  have H := Finset.card_eq_sum_card_fiberwise
    (s:=supports y K) (t:=range (K+1)) (f:=Finset.card)
    (fun S hS => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hS).2; omega))
  rw [H]
  have hP : y.primesLE.card ≤ y := by
    apply (Finset.card_le_card ?_).trans (show (Icc 1 y).card≤y by simp)
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  calc
    _ ≤ ∑ i ∈ range (K+1), y^i := by
      apply Finset.sum_le_sum
      intro i hi
      have hsub : (supports y K).filter (fun S => S.card=i) ⊆ y.primesLE.powersetCard i := by
        intro S hS
        obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1,hc⟩
      calc
        _ ≤ (y.primesLE.powersetCard i).card := Finset.card_le_card hsub
        _ = y.primesLE.card.choose i := Finset.card_powersetCard i _
        _ ≤ y.primesLE.card^i := Nat.choose_le_pow _ _
        _ ≤ y^i := Nat.pow_le_pow_left hP _
    _ ≤ _ := sum_pow_le y (K+1) hy

/-- Only the total and small-prime factor counts are restricted. -/
def WeakGood (a y u K : ℕ) : Prop :=
  a.primeFactors.card ≤ u ∧ (y.primesLE.filter (fun p => p∣a)).card ≤ K

def smallSupport (a y : ℕ) : Finset ℕ := a.primeFactors.filter (fun p => p≤y)

theorem smallSupport_subset (a y : ℕ) : smallSupport a y ⊆ y.primesLE := by
  intro p hp
  obtain ⟨hp',hy⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨hy,Nat.prime_of_mem_primeFactors hp'⟩

theorem smallSupport_mem {a y u K : ℕ} (h : WeakGood a y u K) :
    smallSupport a y ∈ supports y K := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (smallSupport_subset a y),?_⟩
  apply (Finset.card_le_card ?_).trans h.2
  intro p hp
  exact Finset.mem_filter.mpr ⟨smallSupport_subset a y hp,
    Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩

/-- Without an exact witness, integers all of whose primes are small
can occupy at most r members for each small support. -/
theorem smooth_card_le {A X : Finset ℕ} {n y K r : ℕ}
    (hA : A ⊆ Icc 1 n) (hX : X ⊆ A) (hnw : ¬ Witness A r)
    (hK : K ≤ r) (hrn : r ≤ n.primeCounting)
    (hS : ∀ a ∈ X, a.primeFactors ∈ supports y K) :
    X.card ≤ r*(supports y K).card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to hS r
  intro S hS'
  by_contra! hbig
  have hs : S.card ≤ K := (Finset.mem_filter.mp hS').2
  apply hnw
  exact witness_of_small_cover hA ((Finset.filter_subset _ _).trans hX) hbig
    (hs.trans hK) hrn (fun a ha => by
      rw [(Finset.mem_filter.mp ha).2])

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase
open Finset
open Erdos983Intermediate.Finite

/-- Single rough label; exponents do not matter to prime support. -/
def RoughOne (a y : ℕ) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ y<q ∧ q ∈ a.primeFactors ∧
    a.primeFactors ⊆ insert q (smallSupport a y)

theorem weak_classify {a y u K : ℕ} (ha : 0<a) (hg : WeakGood a y u K) :
    TwoRep a y u ∨ a.primeFactors ∈ supports y K ∨ RoughOne a y := by
  classical
  by_cases H : 2≤(roughPrimes a y).card
  · obtain ⟨p,q,b,hp,hq,hyp,hpq,hbpos,he,_,hc⟩ := two_rough_factors ha H
    exact Or.inl ⟨p,q,b,hp,hq,hyp,hpq,hbpos,he,hc.trans hg.1⟩
  · by_cases H0 : (roughPrimes a y).card = 0
    · have hsm := (smooth_iff_rough_empty a y).mpr (Finset.card_eq_zero.mp H0)
      have hs : smallSupport a y = a.primeFactors := Finset.filter_eq_self.mpr hsm
      exact Or.inr (Or.inl (hs ▸ smallSupport_mem hg))
    · have H1 : (roughPrimes a y).card = 1 := by omega
      obtain ⟨q,hq⟩ := Finset.card_eq_one.mp H1
      have hqm : q ∈ roughPrimes a y := by rw [hq]; simp
      obtain ⟨hqf,hyq⟩ := Finset.mem_filter.mp hqm
      refine Or.inr (Or.inr ⟨q,Nat.prime_of_mem_primeFactors hqf,hyq,hqf,?_⟩)
      intro p hp
      by_cases hpY : y<p
      · have hp' : p ∈ roughPrimes a y := Finset.mem_filter.mpr ⟨hp,hpY⟩
        have hpeq : p=q := by simpa [hq] using hp'
        exact Finset.mem_insert.mpr (Or.inl hpeq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,by omega⟩))

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

/-- Bounded support-type fibers suffice; the two chosen elements of each
repeated large-prime fiber need not have distinct small-prime supports. -/
theorem one_large_support_witness (A A' Q : Finset ℕ) (C : Finset (Finset ℕ))
    (g : ℕ → ℕ) (b : ℕ → Finset ℕ) {n r h K : ℕ}
    (hA : A ⊆ Icc 1 n) (hAA : A' ⊆ A) (hrn : r ≤ n.primeCounting)
    (hg : ∀ a ∈ A', g a ∈ Q) (hb : ∀ a ∈ A', b a ∈ C)
    (hsupport : ∀ a ∈ A', a.primeFactors ⊆ insert (g a) (b a))
    (hC : C.Nonempty) (hh : 0 < h)
    (hlarge : Q.card + h*r*C.card^3 ≤ A'.card)
    (hsmall : ∀ z ∈ C, z.card ≤ K) (hkr : K+1 ≤ r)
    (hbudget : h + 2*K ≤ r) (henough : r+1 ≤ 2*h) :
    Witness A r := by
  classical
  by_contra hno
  let c := fun q => (A'.filter (fun a => g a = q)).card
  let R := Q.filter (fun q => 2 ≤ c q)
  have hc : ∀ q, c q ≤ r*C.card := by
    intro q
    apply Finset.card_le_mul_card_image_of_maps_to (f := b)
      (fun a ha => hb a (Finset.mem_filter.mp ha).1) r
    intro z hz
    by_contra! hbig
    let B := (A'.filter (fun a => g a = q)).filter (fun a => b a = z)
    have hBA' : B ⊆ A' := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hB : r < B.card := hbig
    apply hno
    refine witness_of_small_cover hA (hBA'.trans hAA) hB (E := insert q z) ?_ hrn ?_
    · exact (Finset.card_insert_le q z).trans (by have := hsmall z hz; omega)
    · intro a ha
      obtain ⟨ha',hab⟩ := Finset.mem_filter.mp ha
      obtain ⟨haA,haq⟩ := Finset.mem_filter.mp ha'
      simpa only [hab,haq] using hsupport a haA
  have hsum : A'.card = ∑ q ∈ Q, c q := Finset.card_eq_sum_card_fiberwise hg
  have hR : R ⊆ Q := Finset.filter_subset _ _
  have hsplit : Q = R ∪ (Q \ R) := (Finset.union_sdiff_of_subset hR).symm
  have hdis : Disjoint R (Q \ R) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (Finset.mem_sdiff.mp hq').2 hq
  have hrep : (∑ q ∈ R, c q) ≤ R.card * (r*C.card) := by
    calc
      _ ≤ ∑ q ∈ R, r*C.card := Finset.sum_le_sum (fun q _ => hc q)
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
  have hbound : h*r*C.card^3 ≤ R.card*(r*C.card) := by omega
  have hCpos : 0 < C.card := Finset.card_pos.mpr hC
  have hr : 0 < r := by omega
  have hbound' : h*C.card^2 ≤ R.card := by
    have H : (h*C.card^2)*(r*C.card) ≤ R.card*(r*C.card) := by
      convert hbound using 1 ; ring
    exact Nat.le_of_mul_le_mul_right H (Nat.mul_pos hr hCpos)
  have hex : ∀ q ∈ R, ∃ x ∈ C, ∃ y ∈ C,
      ∃ a ∈ A', ∃ a' ∈ A', a ≠ a' ∧ g a = q ∧ g a' = q ∧ b a = x ∧ b a' = y := by
    intro q hq
    have hf : 1 < (A'.filter (fun a => g a = q)).card :=
      (Finset.mem_filter.mp hq).2
    obtain ⟨a,ha,a',ha',hne⟩ := Finset.one_lt_card.mp hf
    obtain ⟨haA,haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha'A,ha'q⟩ := Finset.mem_filter.mp ha'
    exact ⟨b a,hb a haA,b a',hb a' ha'A,a,haA,a',ha'A,hne,haq,ha'q,rfl,rfl⟩
  let pair : ℕ → Finset ℕ × Finset ℕ := fun q =>
    if hq : q ∈ R then
      (Classical.choose (hex q hq), Classical.choose (Classical.choose_spec (hex q hq)).2)
    else (∅,∅)
  have hpair : ∀ q ∈ R, (pair q).1 ∈ C ∧ (pair q).2 ∈ C ∧
      ∃ a ∈ A', ∃ a' ∈ A', a ≠ a' ∧ g a = q ∧ g a' = q ∧
        b a = (pair q).1 ∧ b a' = (pair q).2 := by
    intro q hq
    have H := Classical.choose_spec (hex q hq)
    have H' := Classical.choose_spec H.2
    simpa [pair,dite_eq_left hq] using And.intro H.1 (And.intro H'.1 H'.2)
  have hpmap : ∀ q ∈ R, pair q ∈ C ×ˢ C := by
    intro q hq
    exact Finset.mem_product.mpr ⟨(hpair q hq).1,(hpair q hq).2.1⟩
  have hbigfiber : ∃ xy ∈ C ×ˢ C, h ≤ (R.filter (fun q => pair q = xy)).card := by
    by_contra! hno'
    have hlim := Finset.card_le_mul_card_image_of_maps_to hpmap (h-1)
      (fun xy hxy => by have := hno' xy hxy; omega)
    rw [Finset.card_product,← pow_two] at hlim
    have hC2 : 0 < C.card^2 := by exact Nat.pow_pos hCpos
    have H : (h-1)*C.card^2 < h*C.card^2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) hC2
    omega
  obtain ⟨xy,hxy,hlarge'⟩ := hbigfiber
  obtain ⟨U,hUR,hU⟩ := Finset.exists_subset_card_eq hlarge'
  have huR := hUR.trans (Finset.filter_subset _ _)
  have hxy' := Finset.mem_product.mp hxy
  let V := A'.filter (fun a => g a ∈ U ∧ (b a = xy.1 ∨ b a = xy.2))
  have hVA : V ⊆ A' := Finset.filter_subset _ _
  have hmap : ∀ a ∈ V, g a ∈ U := fun a ha => (Finset.mem_filter.mp ha).2.1
  have hfib2 : ∀ q ∈ U, 2 ≤ (V.filter (fun a => g a = q)).card := by
    intro q hq
    have H := hpair q (huR hq)
    rw [(Finset.mem_filter.mp (hUR hq)).2] at H
    obtain ⟨a,ha,a',ha',hne,haq,ha'q,hab,ha'b⟩ := H.2.2
    have H₁ : a ∈ V.filter (fun a => g a = q) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, haq.symm ▸ hq,Or.inl hab⟩,haq⟩
    have H₂ : a' ∈ V.filter (fun a => g a = q) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha', ha'q.symm ▸ hq,Or.inr ha'b⟩,ha'q⟩
    exact Finset.one_lt_card.mpr ⟨a,H₁,a',H₂,hne⟩
  have hV : 2*h ≤ V.card := by
    simpa [hU] using Finset.mul_card_image_le_card_of_maps_to hmap 2 hfib2
  let E := U ∪ xy.1 ∪ xy.2
  have hEc : E.card ≤ r := by
    have J := Finset.card_union_le U xy.1
    have L := Finset.card_union_le (U ∪ xy.1) xy.2
    have hxc := hsmall xy.1 hxy'.1
    have hyc := hsmall xy.2 hxy'.2
    dsimp [E]
    omega
  apply hno
  apply witness_of_small_cover hA (hVA.trans hAA) (by omega : r < V.card) hEc hrn
  intro a ha l hl
  have hVa := Finset.mem_filter.mp ha
  have H := Finset.mem_insert.mp (hsupport a hVa.1 hl)
  rcases H with he|hf
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (he.symm ▸ hVa.2.1))
  · rcases hVa.2.2 with he|he
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ hf))
    · exact Finset.mem_union_right _ (he ▸ hf)

end Erdos983Intermediate.Finite
