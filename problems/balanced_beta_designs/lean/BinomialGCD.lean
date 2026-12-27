module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta.Binomial

/-- Every positive modulus not exceeding the upper endpoint has a multiple in the central interval. -/
private theorem central_multiple {M ell d : ℕ} (hM : 3 * ell - 1 ≤ M)
    (hell : 0 < ell) (hd : 0 < d) (hu : d ≤ M - ell) :
    ∃ r : ℕ, ell ≤ r ∧ r ≤ M - ell ∧ d ∣ r := by
  by_cases h : ell ≤ d
  · exact ⟨d, h, hu, dvd_refl d⟩
  · let r := d * ((ell - 1) / d + 1)
    have he : (ell - 1) % d + d * ((ell - 1) / d) = ell - 1 := Nat.mod_add_div _ _
    have hm : (ell - 1) % d < d := Nat.mod_lt _ hd
    have hr : r = d * ((ell - 1) / d) + d := by simp [r, Nat.mul_add]
    exact ⟨r, by omega, by omega, ⟨_, rfl⟩⟩

/-- Prime divisors common to the central binomial coefficients must have a prime power
in the last `ell` places, and cannot divide all of the coefficients to the second power.
This is the localization and multiplicity content of EZŽ, Lemma 4.4. -/
theorem prime_dvd_all_choose {M ell p : ℕ} (hM : 3 * ell - 1 ≤ M)
    (hell : 0 < ell) (hp : p.Prime)
    (hdvd : ∀ r : ℕ, ell ≤ r → r ≤ M - ell → p ∣ M.choose r) :
    (∃ s : ℕ, 0 < s ∧ M - ell < p ^ s ∧ p ^ s ≤ M) ∧
      (∃ r : ℕ, ell ≤ r ∧ r ≤ M - ell ∧ ¬ p ^ 2 ∣ M.choose r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hMp : 0 < M := by omega
  let s := Nat.log p M
  have hqM : p ^ s ≤ M := Nat.pow_log_le_self p hMp.ne'
  have hpp : 0 < p := hp.pos
  have hl : M - ell < p ^ s := by
    by_contra! h
    obtain ⟨r, hre, hrM, hrdvd⟩ := central_multiple hM hell (pow_pos hpp s) h
    have hrle : r ≤ M := by omega
    have hmult : multiplicity p (M.choose r) = 0 := by
      rw [multiplicity_choose (b := s + 1) hrle (by dsimp [s]; omega), Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      have his : i ≤ s := by simp only [Finset.mem_Ico] at hi; omega
      have hz : r % p ^ i = 0 := Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p his).trans hrdvd)
      rw [hz, zero_add]
      exact not_le.mpr (Nat.mod_lt _ (pow_pos hpp i))
    have hv : 1 ≤ multiplicity p (M.choose r) :=
      (multiplicity_dvd_iff_le (p := p) (n := 1) (Nat.choose_ne_zero hrle)).mp (by simpa using hdvd r hre hrM)
    omega
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    rw [he, pow_zero] at hl
    omega
  refine ⟨⟨s, hs, hl, hqM⟩, ?_⟩
  have hq : p ^ s = p * p ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s), pow_succ']
  have hD : 2 * p ^ (s - 1) ≤ M := by
    calc
      _ ≤ p * p ^ (s - 1) := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ s := hq.symm
      _ ≤ M := hqM
  have hDu : p ^ (s - 1) ≤ M - ell := by omega
  obtain ⟨r, hre, hrM, hrdvd⟩ := central_multiple hM hell (pow_pos hpp (s - 1)) hDu
  have hrle : r ≤ M := by omega
  have hmult : multiplicity p (M.choose r) = 1 := by
    rw [multiplicity_choose (b := s + 1) hrle (by dsimp [s]; omega), Finset.card_eq_one]
    refine ⟨s, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      have hrq : r < p ^ s := lt_of_le_of_lt hrM hl
      have hrq' : M - r < p ^ s := by omega
      rw [Nat.mod_eq_of_lt hrq, Nat.mod_eq_of_lt hrq', Nat.add_sub_of_le hrle]
      exact ⟨⟨by omega, by omega⟩, hqM⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      by_contra! he
      have his : i ≤ s - 1 := by omega
      have hz : r % p ^ i = 0 := Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p his).trans hrdvd)
      have hm := Nat.mod_lt (M-r) (pow_pos hpp i)
      rw [hz, zero_add] at hi
      omega
  refine ⟨r, hre, hrM, ?_⟩
  intro hd
  have hv := (multiplicity_dvd_iff_le (p := p) (n := 2) (Nat.choose_ne_zero hrle)).mp hd
  omega

/-- Every common divisor of the indicated central binomial coefficients is squarefree. -/
theorem squarefree_of_dvd_all_choose {M ell F : ℕ} (hM : 3 * ell - 1 ≤ M)
    (hell : 0 < ell) (hdvd : ∀ r : ℕ, ell ≤ r → r ≤ M - ell → F ∣ M.choose r) :
    Squarefree F := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpsq
  have hpd : p ∣ F := (dvd_mul_right p p).trans hpsq
  obtain ⟨_, r, hrel, hrM, hn⟩ :=
    prime_dvd_all_choose hM hell hp (fun k hkel hkM => hpd.trans (hdvd k hkel hkM))
  exact hn ((by simpa [pow_two] using hpsq : p ^ 2 ∣ F).trans (hdvd r hrel hrM))


end BalancedBeta.Binomial
