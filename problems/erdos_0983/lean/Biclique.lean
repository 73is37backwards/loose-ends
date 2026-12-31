module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace Erdos983Intermediate.Biclique

variable {α β : Type*}

private theorem card_neighbor_subsets (L : Finset α) (R : Finset β)
    (E : α → β → Prop) [DecidableRel E] (h : ℕ) :
    ∑ y ∈ R, ((L.filter (fun x => E x y)).card.choose h) =
      ∑ S ∈ L.powersetCard h, (R.filter (fun y => ∀ x ∈ S, E x y)).card := by
  classical
  have hf (y : β) : (L.filter (fun x => E x y)).powersetCard h =
      (L.powersetCard h).filter (fun S => ∀ x ∈ S, E x y) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨⟨fun x hx => (hs hx).1, hc⟩, fun x hx => (hs hx).2⟩
    · rintro ⟨⟨hs, hc⟩, he⟩
      exact ⟨fun x hx => ⟨hs hx, he x hx⟩, hc⟩
  simp_rw [← Finset.card_powersetCard, hf, Finset.card_filter]
  rw [Finset.sum_comm]

/-- A finite elementary common-neighbor counting criterion. `d*N+M*G ≤ edges`
ensures at least `G` right vertices have at least `d` neighbors. -/
theorem exists_biclique_of_count (L : Finset α) (R : Finset β)
    (E : α → β → Prop) [DecidableRel E]
    (h d G : ℕ) (hL : 0 < L.card)
    (hdensity : d * R.card + L.card * G ≤ ∑ y ∈ R, (L.filter (fun x => E x y)).card)
    (hchoose : (h-1) * L.card.choose h < G * d.choose h) :
    ∃ S : Finset α, S ⊆ L ∧ S.card = h ∧
      ∃ T : Finset β, T ⊆ R ∧ T.card = h ∧ ∀ x ∈ S, ∀ y ∈ T, E x y := by
  classical
  let H := R.filter (fun y => d ≤ (L.filter (fun x => E x y)).card)
  have hsum : ∑ y ∈ R, (L.filter (fun x => E x y)).card ≤
      d * R.card + L.card * H.card := by
    calc
      _ ≤ ∑ y ∈ R, (d + if d ≤ (L.filter (fun x => E x y)).card then L.card else 0) := by
        apply Finset.sum_le_sum
        intro y hy
        split_ifs with h
        · have := Finset.card_filter_le L (fun x => E x y)
          omega
        · omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [H, Nat.mul_comm]
  have hG : G ≤ H.card := by
    have hh := le_trans hdensity hsum
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hh) hL
  have hlower : G * d.choose h ≤ ∑ y ∈ R, (L.filter (fun x => E x y)).card.choose h := by
    calc
      _ ≤ H.card * d.choose h := Nat.mul_le_mul_right _ hG
      _ = ∑ _y ∈ H, d.choose h := by simp
      _ ≤ ∑ y ∈ H, (L.filter (fun x => E x y)).card.choose h := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.choose_le_choose h (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y ∈ R, (L.filter (fun x => E x y)).card.choose h := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        simp
  by_contra hn
  have hupper : ∑ S ∈ L.powersetCard h, (R.filter (fun y => ∀ x ∈ S, E x y)).card ≤
      (h-1) * L.card.choose h := by
    calc
      _ ≤ ∑ _S ∈ L.powersetCard h, (h-1) := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hS
        by_contra! hbig
        have hle : h ≤ (R.filter (fun y => ∀ x ∈ S, E x y)).card := by omega
        obtain ⟨T, ht, hTc⟩ := Finset.exists_subset_card_eq hle
        have hTR := ht.trans (Finset.filter_subset _ _)
        have hE : ∀ x ∈ S, ∀ y ∈ T, E x y := by
          intro x hx y hy
          exact (Finset.mem_filter.mp (ht hy)).2 x hx
        exact hn ⟨S, hs, hc, T, hTR, hTc, hE⟩
      _ = _ := by simp [Nat.mul_comm]
  rw [card_neighbor_subsets L R E h] at hlower
  omega

/-- Binomial threshold follows from a simpler bound involving powers. -/
theorem choose_threshold_of_power (M G d h : ℕ)
    (H : (h-1) * M^h < G * (d+1-h)^h) :
    (h-1) * M.choose h < G * d.choose h := by
  have hm := Nat.descFactorial_le_pow M h
  have hd := Nat.pow_sub_le_descFactorial d h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hm hd
  have H' : (h-1) * (h.factorial * M.choose h) < G * (h.factorial * d.choose h) :=
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) (lt_of_lt_of_le H (Nat.mul_le_mul_left _ hd)))
  have H'' : h.factorial * ((h-1) * M.choose h) < h.factorial * (G * d.choose h) := by
    simpa only [Nat.mul_left_comm] using H'
  exact Nat.lt_of_mul_lt_mul_left H''

end Erdos983Intermediate.Biclique

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

/-- An ordered complete grid of products of two prime labels with a fixed
positive cofactor supplies distinct integers supported on the cofactor's
primes and the two sets of labels. No coprimality with the cofactor is needed. -/
theorem two_prime_grid (A X Y : Finset ℕ) {b : ℕ} (hb : b ≠ 0)
    (hX : ∀ p ∈ X, Nat.Prime p) (hY : ∀ q ∈ Y, Nat.Prime q)
    (hord : ∀ p ∈ X, ∀ q ∈ Y, p < q)
    (hmem : ∀ p ∈ X, ∀ q ∈ Y, b * p * q ∈ A) :
    ∃ B S : Finset ℕ, B ⊆ A ∧ B.card = X.card * Y.card ∧
      (∀ p ∈ S, Nat.Prime p) ∧ S.card ≤ b.primeFactors.card + X.card + Y.card ∧
      (∀ a ∈ B, a.primeFactors ⊆ S) := by
  classical
  let f : ℕ × ℕ → ℕ := fun x => b * x.1 * x.2
  have hinj : Set.InjOn f (↑(X ×ˢ Y) : Set (ℕ × ℕ)) := by
    intro x hx z hz heq
    have hx' := Finset.mem_product.mp hx
    have hz' := Finset.mem_product.mp hz
    have hp := hX x.1 hx'.1
    have hq := hY x.2 hx'.2
    have hp' := hX z.1 hz'.1
    have hq' := hY z.2 hz'.2
    have he : x.1 * x.2 = z.1 * z.2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb)
      simpa [f, Nat.mul_assoc] using heq
    have hs : x.1 ∣ z.1 * z.2 := he ▸ dvd_mul_right x.1 x.2
    have hleft : x.1 = z.1 := by
      rcases hp.dvd_mul.mp hs with h | h
      · exact ((hp'.dvd_iff_eq hp.ne_one).mp h).symm
      · have : z.2 = x.1 := (hq'.dvd_iff_eq hp.ne_one).mp h
        have := hord x.1 hx'.1 z.2 hz'.2
        omega
    have hright : x.2 = z.2 := by
      rw [hleft] at he
      exact Nat.eq_of_mul_eq_mul_left hp'.pos he
    exact Prod.ext hleft hright
  let B := (X ×ˢ Y).image f
  let S := (b.primeFactors ∪ X) ∪ Y
  have hBcard : B.card = X.card * Y.card := by
    dsimp [B]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  refine ⟨B, S, ?_, hBcard, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hx
    exact hmem x.1 hp x.2 hq
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact Nat.prime_of_mem_primeFactors hp
      · exact hX p hp
    · exact hY p hp
  · calc
      S.card ≤ (b.primeFactors ∪ X).card + Y.card := Finset.card_union_le _ _
      _ ≤ b.primeFactors.card + X.card + Y.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  · intro a ha p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
    have hpx := hX x.1 hx
    have hqy := hY x.2 hy
    change p ∈ (b * x.1 * x.2).primeFactors at hp
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero hb hpx.ne_zero) hqy.ne_zero,
      Nat.primeFactors_mul hb hpx.ne_zero, hpx.primeFactors, hqy.primeFactors] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · rw [Finset.mem_singleton] at hp
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hp.symm ▸ hx))
    · rw [Finset.mem_singleton] at hp
      exact Finset.mem_union_right _ (hp.symm ▸ hy)

end Erdos983Intermediate.Finite

namespace Erdos983Intermediate

/-- An integral version of the elementary dense-cell threshold. -/
theorem density_gate {D M N E h : ℕ} (hD : 0 < D) (hh : 0 < h)
    (hM : 8*D*h ≤ M)
    (hN : 4*D*((h-1)*(8*D)^h+1) ≤ N)
    (he : M*N ≤ D*E) :
    ∃ d G : ℕ, d*N+M*G ≤ E ∧ (h-1)*M^h < G*(d+1-h)^h := by
  let d := M/(4*D)
  let G := N/(4*D)
  have h4 : 0 < 4*D := by omega
  have hd : 4*D*d ≤ M := by
    simpa [d, Nat.mul_comm] using Nat.div_mul_le_self M (4*D)
  have hG : 4*D*G ≤ N := by
    simpa [G, Nat.mul_comm] using Nat.div_mul_le_self N (4*D)
  have hd2 : 2*h ≤ d := by
    apply (Nat.le_div_iff_mul_le h4).2
    simpa [d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hM
  have hG2 : (h-1)*(8*D)^h+1 ≤ G := by
    apply (Nat.le_div_iff_mul_le h4).2
    simpa [G, Nat.mul_comm] using hN
  have hdivlt : M < 4*D*(d+1) := by
    have H := Nat.mod_add_div M (4*D)
    have H' := Nat.mod_lt M h4
    dsimp [d]
    nlinarith
  have hbridge : M ≤ 8*D*(d+1-h) := by
    have H : d+1 ≤ 2*(d+1-h) := by omega
    have H' := Nat.mul_le_mul_left (4*D) H
    nlinarith
  have hmPow := Nat.pow_le_pow_left hbridge h
  have hsmall : D*(d*N+M*G) ≤ M*N := by
    have H := Nat.mul_le_mul_right N hd
    have J := Nat.mul_le_mul_right M hG
    nlinarith
  refine ⟨d,G,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_left (hsmall.trans he) hD
  · have H : (h-1)*M^h ≤ (h-1)*((8*D)*(d+1-h))^h :=
      Nat.mul_le_mul_left (h-1) hmPow
    rw [mul_pow] at H
    have hpos : 0 < (d+1-h)^h := pow_pos (by omega) _
    have J := Nat.mul_lt_mul_of_pos_right (show (h-1)*(8*D)^h < G by omega) hpos
    exact H.trans_lt (by simpa [Nat.mul_assoc] using J)

end Erdos983Intermediate
