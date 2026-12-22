module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace HosoyaLiteral

/-- Every positive modulus divides a Fibonacci number with positive index. -/
theorem exists_positive_fib_multiple (Q : ℕ) (hQ : 0 < Q) :
    ∃ r : ℕ, 0 < r ∧ Q ∣ Nat.fib r := by
  let : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  let T : ZMod Q × ZMod Q → ZMod Q × ZMod Q := fun x => (x.2, x.1 + x.2)
  have hT : Function.Injective T := by
    intro x y h
    have h₁ : x.2 = y.2 := congrArg Prod.fst h
    have h₂ : x.1 + x.2 = y.1 + y.2 := congrArg Prod.snd h
    rw [h₁] at h₂
    exact Prod.ext (add_right_cancel h₂) h₁
  have hiter : ∀ n : ℕ, (T^[n]) (0, 1) =
      ((Nat.fib n : ZMod Q), (Nat.fib (n+1) : ZMod Q)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [T, ← Nat.cast_add]
      rw [show n + 1 + 1 = n + 2 by omega, Nat.fib_add_two]
  let r := (Fintype.card (ZMod Q × ZMod Q)).factorial
  have hf : T^[r] = id :=
    Function.injective_iff_iterate_factorial_card_eq_id.mp hT
  have hf' : T^[r] (0, 1) = ((0, 1) : ZMod Q × ZMod Q) := congrFun hf (0, 1)
  rw [hiter] at hf'
  refine ⟨r, Nat.factorial_pos _, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  exact congrArg Prod.fst hf'

/-- The positive index may additionally be required to be a large multiple of 2s. -/
theorem exists_center (s Q : ℕ) (hs : 1 ≤ s) (hQ : 0 < Q) :
    ∃ k : ℕ, 2*s+2 ≤ k ∧ 2*s ∣ k ∧ Q ∣ Nat.fib k := by
  obtain ⟨r, hr, hdiv⟩ := exists_positive_fib_multiple Q hQ
  let k := 2*s*(2*r)
  refine ⟨k, ?_, ⟨2*r, rfl⟩, dvd_trans hdiv (Nat.fib_dvd r k ?_)⟩
  · have hmul := Nat.mul_le_mul_left (2*s) (show 2 ≤ 2*r by omega)
    dsimp [k]
    omega
  · refine ⟨(2*s)*2, ?_⟩
    dsimp [k]
    ac_rfl

private theorem coprime_minus_one (s k : ℕ) (hk : 2*s ∣ k) (hkpos : 1 ≤ k) :
    Nat.Coprime (k-1) (2*s) := by
  change Nat.gcd (k-1) (2*s) = 1
  let d := Nat.gcd (k-1) (2*s)
  have hdk : d ∣ k := dvd_trans (Nat.gcd_dvd_right _ _) hk
  have hdm : d ∣ k-1 := Nat.gcd_dvd_left _ _
  have h1 : d ∣ 1 := by
    have hh := Nat.dvd_sub hdk hdm
    rw [show k-(k-1) = 1 by omega] at hh
    exact hh
  exact Nat.dvd_one.mp h1

private theorem coprime_plus_one_offset (s k : ℕ) (hk : 2*s ∣ k) (hkpos : 2*s ≤ k+1) :
    Nat.Coprime (k+1-2*s) (2*s) := by
  change Nat.gcd (k+1-2*s) (2*s) = 1
  let d := Nat.gcd (k+1-2*s) (2*s)
  have hds : d ∣ 2*s := Nat.gcd_dvd_right _ _
  have hdk : d ∣ k := dvd_trans hds hk
  have hdm : d ∣ k+1-2*s := Nat.gcd_dvd_left _ _
  have hdplus : d ∣ k+1 := by
    have hh := Nat.dvd_add hdm hds
    rw [show k+1-2*s+2*s = k+1 by omega] at hh
    exact hh
  have h1 : d ∣ 1 := by
    have hh := Nat.dvd_sub hdplus hdk
    rwa [show k+1-k=1 by omega] at hh
  exact Nat.dvd_one.mp h1

/-- A pairwise coprime index triple follows from coprimality with 2s. -/
private theorem index_triple (r s : ℕ) (h : Nat.Coprime r (2*s)) :
    Nat.Coprime r (r+s) ∧ Nat.Coprime r (r+2*s) ∧
      Nat.Coprime (r+s) (r+2*s) := by
  have hs : Nat.Coprime r s := by
    change Nat.gcd r s = 1
    have hh := Nat.gcd_dvd_gcd_of_dvd_right r (show s ∣ 2*s from dvd_mul_left _ _)
    change Nat.gcd r (2*s) = 1 at h
    rw [h] at hh
    exact Nat.dvd_one.mp hh
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.coprime_self_add_right] using hs
  · simpa only [Nat.coprime_self_add_right] using h
  · rw [show r+2*s = (r+s)+s by omega, Nat.coprime_self_add_right,
      Nat.coprime_add_self_left]
    exact hs

private theorem fib_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime (Nat.fib a) (Nat.fib b) := by
  change Nat.gcd (Nat.fib a) (Nat.fib b) = 1
  rw [← Nat.fib_gcd, h]
  rfl

/-- Matching two pairwise coprime triples produces three products of gcd one. -/
theorem triple_products_coprime {a b c u v w : ℕ}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (huv : Nat.Coprime u v) (huw : Nat.Coprime u w) (hvw : Nat.Coprime v w) :
    Nat.gcd (Nat.gcd (a*u) (b*v)) (c*w) = 1 := by
  let d := Nat.gcd (Nat.gcd (a*u) (b*v)) (c*w)
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have hpa : p ∣ a*u := dvd_trans (dvd_trans hpd (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ b*v := dvd_trans (dvd_trans hpd (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  have hpc : p ∣ c*w := dvd_trans hpd (Nat.gcd_dvd_right _ _)
  have forbid : ∀ {i j : ℕ}, Nat.Coprime i j → ¬ (p ∣ i ∧ p ∣ j) := by
    intro i j hij hpij
    have h1 := Nat.dvd_gcd hpij.1 hpij.2
    change Nat.gcd i j = 1 at hij
    rw [hij] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hnab := forbid hab
  have hnac := forbid hac
  have hnbc := forbid hbc
  have hnuv := forbid huv
  have hnuw := forbid huw
  have hnvw := forbid hvw
  have h₁ := hp.dvd_mul.mp hpa
  have h₂ := hp.dvd_mul.mp hpb
  have h₃ := hp.dvd_mul.mp hpc
  tauto

/-- The triangles at length s+1, in the coordinates of the cited paper.
    The term G_j is the ordinary Fibonacci number F_j. -/
def gcdA (s m n : ℕ) : ℕ :=
  Nat.gcd (Nat.gcd (Nat.fib (m+s) * Nat.fib (n-2*s))
                       (Nat.fib m * Nat.fib n))
          (Nat.fib (m+2*s) * Nat.fib (n-s))

def gcdB (s m n : ℕ) : ℕ :=
  Nat.gcd (Nat.gcd (Nat.fib m * Nat.fib (n-s))
                       (Nat.fib (m+2*s) * Nat.fib (n-2*s)))
          (Nat.fib (m+s) * Nat.fib n)

/-- At every length >=2, for every positive modulus Q, an ordinary Fibonacci
    star has equal triangle gcds (indeed both 1) even though Q divides two
    aligned diagonal coordinates at an intermediate offset.

    Taking s >= 3 disproves the literal Conjecture 13 of Flórez, Higuita,
    and Junes (J. Integer Sequences 17, 2014, Article 14.3.6), which
    quantifies over each integer offset 0,...,2(s). -/
theorem no_modulus (s Q : ℕ) (hs : 1 ≤ s) (hQ : 0 < Q) :
    ∃ m n : ℕ, 0 < m ∧ 2*s < n ∧ gcdA s m n = 1 ∧ gcdB s m n = 1 ∧
      ∃ i : ℕ, i ≤ 2*s ∧ Nat.gcd (Nat.gcd (Nat.fib (m+i)) (Nat.fib (n-i))) Q = Q := by
  obtain ⟨k, hk, hkd, hQd⟩ := exists_center s Q hs hQ
  let m := k-1
  let n := k+1
  let r := n-2*s
  have hm : 0 < m := by dsimp [m]; omega
  have hn : 2*s < n := by dsimp [n]; omega
  have hx := index_triple m s (coprime_minus_one s k hkd (by omega))
  have hy := index_triple r s (coprime_plus_one_offset s k hkd (by omega))
  have hys : r+s = n-s := by dsimp [r]; omega
  have hyt : r+2*s = n := by dsimp [r]; omega
  rw [hys, hyt] at hy
  have hx01 := fib_coprime hx.1
  have hx02 := fib_coprime hx.2.1
  have hx12 := fib_coprime hx.2.2
  have hy21 := fib_coprime hy.1
  have hy20 := fib_coprime hy.2.1
  have hy10 := fib_coprime hy.2.2
  refine ⟨m, n, hm, hn, ?_, ?_, 1, by omega, ?_⟩
  · exact triple_products_coprime hx01.symm hx12 hx02 hy20 hy21 hy10.symm
  · exact triple_products_coprime hx02 hx01 hx12.symm hy21.symm hy10 hy20
  · have hmi : m+1=k := by dsimp [m]; omega
    have hni : n-1=k := by dsimp [n]
    rw [hmi, hni, Nat.gcd_self, Nat.gcd_eq_right hQd]

/-- The asserted equivalence restricted to the ordinary Fibonacci sequence. -/
def validModulus (s Q : ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → 2*s < n →
    ((∀ i : ℕ, i ≤ 2*s → Nat.gcd (Nat.gcd (Nat.fib (m+i)) (Nat.fib (n-i))) Q ≠ Q)
      ↔ gcdA s m n = gcdB s m n)

theorem no_positive_modulus (s : ℕ) (hs : 1 ≤ s) :
    ¬ ∃ Q : ℕ, 0 < Q ∧ validModulus s Q := by
  rintro ⟨Q, hQ, hv⟩
  obtain ⟨m, n, hm, hn, hA, hB, i, hi, hbad⟩ := no_modulus s Q hs hQ
  exact ((hv m n hm hn).mpr (hA.trans hB.symm) i hi) hbad

#print axioms HosoyaLiteral.no_modulus
#print axioms HosoyaLiteral.no_positive_modulus

end HosoyaLiteral
