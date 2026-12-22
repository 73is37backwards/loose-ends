module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace KimberlingMoses

/-- Agreement of the ranges of two strictly increasing sequences below a
bound forces agreement, index by index, on the corresponding prefix. -/
theorem prefix_eq (f g : ℕ → ℕ) (hf : StrictMono f) (hg : StrictMono g)
    (N : ℕ) (hr : ∀ z < N, (∃ i, f i = z) ↔ ∃ i, g i = z) :
    ∀ i, f i < N → f i = g i := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨j,hj⟩ := (hr (f 0) hi).mp ⟨0,rfl⟩
    have hle : g 0 ≤ f 0 := by rw [← hj]; exact hg.monotone (Nat.zero_le j)
    obtain ⟨k,hk⟩ := (hr (g 0) (lt_of_le_of_lt hle hi)).mpr ⟨0,rfl⟩
    have hge : f 0 ≤ g 0 := by rw [← hk]; exact hf.monotone (Nat.zero_le k)
    omega
  | succ i ih =>
    intro hi
    have hi0 : f i < N := lt_trans (hf (Nat.lt_succ_self i)) hi
    have hp := ih hi0
    obtain ⟨j,hj⟩ := (hr (f (i+1)) hi).mp ⟨i+1,rfl⟩
    have hjgt : i < j := by
      by_contra hn
      have hh := hg.monotone (Nat.le_of_not_gt hn)
      rw [hj, ← hp] at hh
      exact (not_le_of_gt (hf (Nat.lt_succ_self i))) hh
    have hle : g (i+1) ≤ f (i+1) := by rw [← hj]; exact hg.monotone (by omega)
    obtain ⟨k,hk⟩ := (hr (g (i+1)) (lt_of_le_of_lt hle hi)).mpr ⟨i+1,rfl⟩
    have hkgt : i < k := by
      by_contra hn
      have hh := hf.monotone (Nat.le_of_not_gt hn)
      rw [hk, hp] at hh
      exact (not_le_of_gt (hg (Nat.lt_succ_self i))) hh
    have hge : f (i+1) ≤ g (i+1) := by rw [← hk]; exact hf.monotone (by omega)
    exact le_antisymm hge hle

/-- Uniqueness for complementary sequences where every term of A is a sum
of two already smaller B terms; the index maps themselves may be arbitrary. -/
theorem complementary_sum_unique (u v : ℕ → ℕ) (a b c d : ℕ → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (hd : StrictMono d)
    (_pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (_pc : ∀ i, 0 < c i) (pd : ∀ i, 0 < d i)
    (hab : ∀ z > 0, (∃ i, a i = z) ↔ ¬ (∃ j, b j = z))
    (hcd : ∀ z > 0, (∃ i, c i = z) ↔ ¬ (∃ j, d j = z))
    (ea : ∀ i, a i = b (u i) + b (v i))
    (ec : ∀ i, c i = d (u i) + d (v i)) : a = c ∧ b = d := by
  classical
  have br (z : ℕ) (ar : (∃ i, a i = z) ↔ ∃ i, c i = z) :
      (∃ i, b i = z) ↔ ∃ i, d i = z := by
    by_cases hz : 0 < z
    · have hnot : (¬ (∃ j, b j = z)) ↔ ¬ (∃ j, d j = z) :=
        (hab z hz).symm.trans (ar.trans (hcd z hz))
      constructor
      · intro h; by_contra hn; exact (hnot.mpr hn) h
      · intro h; by_contra hn; exact (hnot.mp hn) h
    · have hb0 : ¬ (∃ i, b i = z) := by rintro ⟨i,hi⟩; have := pb i; omega
      have hd0 : ¬ (∃ i, d i = z) := by rintro ⟨i,hi⟩; have := pd i; omega
      exact ⟨fun h => False.elim (hb0 h), fun h => False.elim (hd0 h)⟩
  have ar (z : ℕ) : (∃ i, a i = z) ↔ ∃ i, c i = z := by
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      have hr : ∀ t < z, (∃ i, b i = t) ↔ ∃ i, d i = t := fun t ht => br t (ih t ht)
      constructor
      · rintro ⟨i,hi⟩
        have h1 : b (u i) < z := by rw [← hi, ea]; have := pb (v i); omega
        have h2 : b (v i) < z := by rw [← hi, ea]; have := pb (u i); omega
        have hbu := prefix_eq b d hb hd z hr (u i) h1
        have hbv := prefix_eq b d hb hd z hr (v i) h2
        exact ⟨i,by rw [ec, ← hbu, ← hbv, ← ea,hi]⟩
      · rintro ⟨i,hi⟩
        have h1 : d (u i) < z := by rw [← hi, ec]; have := pd (v i); omega
        have h2 : d (v i) < z := by rw [← hi, ec]; have := pd (u i); omega
        have hdu := prefix_eq d b hd hb z (fun t ht => (hr t ht).symm) (u i) h1
        have hdv := prefix_eq d b hd hb z (fun t ht => (hr t ht).symm) (v i) h2
        exact ⟨i,by rw [ea, ← hdu, ← hdv, ← ec,hi]⟩
  constructor
  · funext i
    exact prefix_eq a c ha hc (a i+1) (fun t _ => ar t) i (Nat.lt_succ_self _)
  · funext i
    exact prefix_eq b d hb hd (b i+1) (fun t _ => br t (ar t)) i (Nat.lt_succ_self _)

end KimberlingMoses
#print axioms KimberlingMoses.complementary_sum_unique
