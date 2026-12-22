module

public import Lean

@[expose] public section

namespace HosoyaFinite

/-- The recurrence with initial terms a,b, enumerated from index zero. -/
def recurrence (a b : Nat) : Nat → Nat
  | 0 => a
  | t+1 => recurrence b (a+b) t

/-- The paper enumerates its sequence from index one. -/
def G (a b n : Nat) : Nat := recurrence a b (n-1)

def gcdA (a b s m n : Nat) : Nat :=
  Nat.gcd (Nat.gcd (G a b (m+s) * G a b (n-2*s)) (G a b m * G a b n))
    (G a b (m+2*s) * G a b (n-s))

def gcdB (a b s m n : Nat) : Nat :=
  Nat.gcd (Nat.gcd (G a b m * G a b (n-s)) (G a b (m+2*s) * G a b (n-2*s)))
    (G a b (m+s) * G a b n)

/-- The two unequal and equal comparisons used for the literal refutation. -/
theorem literal_witness_values :
    gcdA 1 8 3 2 26 = 32 ∧ gcdB 1 8 3 2 26 = 16 ∧
    gcdA 1 1 3 7 17 = 1 ∧ gcdB 1 1 3 7 17 = 1 ∧
    Nat.gcd (G 1 1 12) (G 1 1 12) = 144 := by decide

/-- All seven diagonal gcds in the first literal witness. -/
theorem literal_witness_diagonals :
    (List.range 7).map (fun i => Nat.gcd (G 1 8 (2+i)) (G 1 8 (26-i))) =
      [8, 1, 1, 2, 1, 1, 16] := by decide

/-- Modulus conjecture at stride s. Initial terms are restricted to positive
    coprime numbers, already sufficient to refute the claim. -/
def proposed (s Q : Nat) : Prop :=
  ∀ a b m n : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 →
    0 < m → 2*s < n →
    ((∀ i : Nat, i ≤ 2*s → Nat.gcd (Nat.gcd (G a b (m+i)) (G a b (n-i))) Q ≠ Q) ↔
      gcdA a b s m n = gcdB a b s m n)

theorem no_modulus_length_four : ¬ ∃ Q : Nat, 0 < Q ∧ proposed 3 Q := by
  rintro ⟨Q, hQ, h⟩
  have hfirst := h 1 8 2 26 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hneq : gcdA 1 8 3 2 26 ≠ gcdB 1 8 3 2 26 := by
    decide
  have hi : ∃ i : Nat, i ≤ 6 ∧ Nat.gcd (Nat.gcd (G 1 8 (2+i)) (G 1 8 (26-i))) Q = Q := by
    apply Classical.byContradiction
    intro hn
    apply hneq
    apply hfirst.mp
    intro i hi hq
    exact hn ⟨i, hi, hq⟩
  obtain ⟨i, hi, hq⟩ := hi
  have hQd : Q ∣ Nat.gcd (G 1 8 (2+i)) (G 1 8 (26-i)) := by
    rw [← hq]
    apply Nat.gcd_dvd_left
  have hD : Nat.gcd (G 1 8 (2+i)) (G 1 8 (26-i)) ∣ 16 := by
    have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hQ16 := Nat.dvd_trans hQd hD
  have hsecond := h 1 1 7 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have heq : gcdA 1 1 3 7 17 = gcdB 1 1 3 7 17 := by
    decide
  have hfail := hsecond.mpr heq 5 (by decide)
  apply hfail
  apply Nat.gcd_eq_right
  exact Nat.dvd_trans hQ16 (by decide)

/-- Even if the intended statement tested only the two extreme offsets,
    a single modulus does not suffice in general. -/
def proposedEndpoints (s Q : Nat) : Prop :=
  ∀ a b m n : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 →
    0 < m → 2*s < n →
    ((Nat.gcd (Nat.gcd (G a b m) (G a b n)) Q ≠ Q ∧
        Nat.gcd (Nat.gcd (G a b (m+2*s)) (G a b (n-2*s))) Q ≠ Q) ↔
      gcdA a b s m n = gcdB a b s m n)

/-- Exact arithmetic in the two endpoint-only witnesses. -/
theorem endpoint_witness_values :
    gcdA 1 4 6 16 40 = 27 ∧ gcdB 1 4 6 16 40 = 9 ∧
    Nat.gcd (G 1 4 16) (G 1 4 40) = 9 ∧
    Nat.gcd (G 1 4 28) (G 1 4 28) = 907065 ∧
    gcdA 1 7 6 9 33 = 128 ∧ gcdB 1 7 6 9 33 = 256 ∧
    Nat.gcd (G 1 7 9) (G 1 7 33) = 32 ∧
    Nat.gcd (G 1 7 21) (G 1 7 21) = 51536 := by decide

private theorem div_from_neq {Q a b X Y : Nat}
    (h : (Nat.gcd a Q ≠ Q ∧ Nat.gcd b Q ≠ Q ↔ X = Y)) (hn : X ≠ Y) :
    Q ∣ a * b := by
  apply Classical.byContradiction
  intro hc
  apply hn
  apply h.mp
  constructor
  · intro hg
    apply hc
    have hh : Q ∣ a := hg ▸ Nat.gcd_dvd_left a Q
    exact Nat.dvd_mul_right_of_dvd hh b
  · intro hg
    apply hc
    have hh : Q ∣ b := hg ▸ Nat.gcd_dvd_left b Q
    exact Nat.dvd_mul_left_of_dvd hh a

theorem no_endpoint_modulus_length_seven : ¬ ∃ Q : Nat, 0 < Q ∧ proposedEndpoints 6 Q := by
  rintro ⟨Q, hQ, h⟩
  have ha := h 1 4 16 40 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb := h 1 7 9 33 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd1 := div_from_neq ha (by decide)
  have hd2 := div_from_neq hb (by decide)
  have hd1' : Q ∣ 9 * 907065 := hd1
  have hd2' : Q ∣ 32 * 51536 := hd2
  have hQ1 : Q=1 := Nat.dvd_one.mp (show Q ∣ 1 from Nat.dvd_gcd hd1' hd2')
  subst Q
  have he := h 1 1 1 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad := (he.mpr (by decide)).1
  exact hbad (by decide)

/-- The excluded degenerate modulus 0 fails as well. -/
theorem no_natural_modulus_length_four : ¬ ∃ Q : Nat, proposed 3 Q := by
  rintro ⟨Q, h⟩
  by_cases hQ : 0 < Q
  · exact no_modulus_length_four ⟨Q, hQ, h⟩
  · have h0 : Q = 0 := by omega
    subst Q
    have hfirst := h 1 8 2 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hneq : gcdA 1 8 3 2 26 ≠ gcdB 1 8 3 2 26 := by decide
    apply hneq
    apply hfirst.mp
    intro i hi
    have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem no_natural_endpoint_modulus_length_seven : ¬ ∃ Q : Nat, proposedEndpoints 6 Q := by
  rintro ⟨Q, h⟩
  by_cases hQ : 0 < Q
  · exact no_endpoint_modulus_length_seven ⟨Q, hQ, h⟩
  · have h0 : Q = 0 := by omega
    subst Q
    have hfirst := h 1 4 16 40 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hneq : gcdA 1 4 6 16 40 ≠ gcdB 1 4 6 16 40 := by decide
    apply hneq
    apply hfirst.mp
    decide

/-- The compact ordinary-Fibonacci example from the paper. -/
theorem paper_literal_example :
    gcdA 1 1 3 11 13 = 1 ∧ gcdB 1 1 3 11 13 = 1 ∧
    G 1 1 12 = 144 ∧
    Nat.gcd (Nat.gcd (G 1 1 (11+1)) (G 1 1 (13-1))) 16 = 16 := by decide

/-- Two length-seven examples centred at the same diagonal coordinates. -/
theorem paper_endpoint_examples :
    gcdA 9 1 6 13 13 = 9 ∧ gcdB 9 1 6 13 13 = 27 ∧
    Nat.gcd (G 9 1 13) (G 9 1 13) = 945 ∧
    Nat.gcd (G 9 1 25) (G 9 1 1) = 9 ∧
    gcdA 16 3 6 13 13 = 128 ∧ gcdB 16 3 6 13 13 = 256 ∧
    Nat.gcd (G 16 3 13) (G 16 3 13) = 1856 ∧
    Nat.gcd (G 16 3 25) (G 16 3 1) = 16 := by decide

private theorem div_from_neq_of_dvd {Q a b X Y : Nat}
    (h : (Nat.gcd a Q ≠ Q ∧ Nat.gcd b Q ≠ Q ↔ X = Y)) (hn : X ≠ Y)
    (hba : b ∣ a) : Q ∣ a := by
  apply Classical.byContradiction
  intro hc
  apply hn
  apply h.mp
  constructor
  · intro hg
    apply hc
    exact hg ▸ Nat.gcd_dvd_left a Q
  · intro hg
    apply hc
    exact Nat.dvd_trans (hg ▸ Nat.gcd_dvd_left b Q) hba

/-- The shorter endpoint-only refutation uses precisely the paper's examples. -/
theorem no_endpoint_modulus_paper_examples : ¬ ∃ Q : Nat, 0 < Q ∧ proposedEndpoints 6 Q := by
  rintro ⟨Q, hQ, h⟩
  have ha := h 9 1 13 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb := h 16 3 13 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd1 := div_from_neq_of_dvd ha (by decide) (by decide)
  have hd2 := div_from_neq_of_dvd hb (by decide) (by decide)
  have hd1' : Q ∣ 945 := hd1
  have hd2' : Q ∣ 1856 := hd2
  have hQ1 : Q=1 := Nat.dvd_one.mp (show Q ∣ 1 from Nat.dvd_gcd hd1' hd2')
  subst Q
  have he := h 1 1 1 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ((he.mpr (by decide)).1) (by decide)

#print axioms HosoyaFinite.paper_literal_example
#print axioms HosoyaFinite.paper_endpoint_examples
#print axioms HosoyaFinite.no_endpoint_modulus_paper_examples
#print axioms HosoyaFinite.no_natural_modulus_length_four
#print axioms HosoyaFinite.no_natural_endpoint_modulus_length_seven

end HosoyaFinite
