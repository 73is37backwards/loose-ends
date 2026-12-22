module

public import problems.kimberling_moses_complementary.lean.Construction
public import problems.kimberling_moses_complementary.lean.Uniqueness

@[expose] public section

namespace KimberlingMoses

/-- The general closed form is the unique positive complementary solution
when the two index multipliers have a common divisor at least two. -/
theorem general_unique (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hd : 2 ≤ Nat.gcd p q) (a b : ℕ → ℕ)
    (ha : StrictMono a) (hb : StrictMono b)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (hab : ∀ z > 0, (∃ i, a i = z) ↔ ¬ (∃ j, b j = z))
    (he : ∀ i, a i = b (p*i) + b (q*i)) :
    a = KMComplement.A p q ∧ b = KMComplement.B p q := by
  exact complementary_sum_unique (fun n => p*n) (fun n => q*n) a b
    (KMComplement.A p q) (KMComplement.B p q)
    ha hb (KMComplement.A_strictMono p q hp hq) (KMComplement.B_strictMono p q hp hq)
    pa pb (KMComplement.A_pos p q) (KMComplement.B_pos p q) hab
    (fun z hz => KMComplement.complementary p q z hp hq hz) he
    (fun i => KMComplement.equation p q i hp hq hd)

/-- Existence and uniqueness in the full generality of the closed form. -/
theorem exists_unique_general (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ Nat.gcd p q) :
    ∃! pair : (ℕ → ℕ) × (ℕ → ℕ),
      StrictMono pair.1 ∧ StrictMono pair.2 ∧
      (∀ i, 0 < pair.1 i) ∧ (∀ i, 0 < pair.2 i) ∧
      (∀ z > 0, (∃ i, pair.1 i = z) ↔ ¬ (∃ j, pair.2 j = z)) ∧
      (∀ i, pair.1 i = pair.2 (p*i) + pair.2 (q*i)) := by
  refine ⟨(KMComplement.A p q, KMComplement.B p q), ⟨?_,?_,?_,?_,?_,?_⟩, ?_⟩
  · exact KMComplement.A_strictMono p q hp hq
  · exact KMComplement.B_strictMono p q hp hq
  · exact KMComplement.A_pos p q
  · exact KMComplement.B_pos p q
  · exact fun z hz => KMComplement.complementary p q z hp hq hz
  · exact fun i => KMComplement.equation p q i hp hq hd
  · rintro ⟨a,b⟩ ⟨ha,hb,pa,pb,hab,he⟩
    obtain ⟨haa,hbb⟩ := general_unique p q hp hq hd a b ha hb pa pb hab he
    exact Prod.ext haa hbb

end KimberlingMoses
#print axioms KimberlingMoses.general_unique
#print axioms KimberlingMoses.exists_unique_general
