module
public import problems.erdos_straus_consecutive_products.lean.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace ErdosStrausProducts

open Finset
open scoped BigOperators Nat

lemma blockProd_pos (n k : ℕ) : 0 < blockProd n k := by
  unfold blockProd
  exact prod_pos fun i _ => by omega

lemma blockProd_eq_factorial_quotient (n k : ℕ) :
    blockProd n k = (n+k)! / n ! := by
  have he : blockProd n k = (n+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_prod_range]
    unfold blockProd
    exact prod_congr rfl fun i _ => by omega
  rw [he, ← Nat.factorial_mul_ascFactorial]
  exact (Nat.mul_div_cancel_left _ (Nat.factorial_pos n)).symm

lemma exists_later_block (n k : ℕ) : ∃ m, n < m ∧ blockProd n k ∣ blockProd m k := by
  have hpos := blockProd_pos n k
  refine ⟨n+blockProd n k,by omega,?_⟩
  let P := blockProd n k
  change blockProd n k ∣ blockProd (n+P) k
  unfold blockProd
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  have hd : n+i+1 ∣ P := by
    unfold P blockProd
    exact Finset.dvd_prod_of_mem _ hi
  have hh : n+i+1 ∣ n+i+1+P := Nat.dvd_add (dvd_refl _) hd
  convert hh using 1; omega

/-- Literal Erdős–Straus f(n,k): least m>n for which A(n,k) divides A(m,k). -/
noncomputable def f (n k : ℕ) : ℕ := Nat.find (exists_later_block n k)

lemma f_spec (n k : ℕ) :
    n < f n k ∧ blockProd n k ∣ blockProd (f n k) k :=
  Nat.find_spec (exists_later_block n k)

lemma f_le_of_later {n k m : ℕ} (hm : n < m) (hd : blockProd n k ∣ blockProd m k) :
    f n k ≤ m :=
  Nat.find_min' (exists_later_block n k) ⟨hm,hd⟩

lemma power_gap {n k m : ℕ} (hk : k ≥ 6) (hnk : n ≥ k)
    (hn : ((k-1)*2^(k-1))^2 < n)
    (hm : m ≤ (k-1)*(n+k)^(k-1)) :
    m^2 < n^(2*k-1) := by
  let C := (k-1)*2^(k-1)
  have hc : C^2 < n := hn
  have hpow : (n+k)^(k-1) ≤ (2*n)^(k-1) :=
    Nat.pow_le_pow_left (by omega) _
  have hm' : m ≤ C*n^(k-1) := by
    calc
      m ≤ (k-1)*(n+k)^(k-1) := hm
      _ ≤ (k-1)*(2*n)^(k-1) := Nat.mul_le_mul_left _ hpow
      _ = C*n^(k-1) := by rw [mul_pow]; unfold C; ac_rfl
  calc
    m^2 ≤ (C*n^(k-1))^2 := Nat.pow_le_pow_left hm' _
    _ = C^2*n^(2*(k-1)) := by rw [mul_pow, ← pow_mul]; ring
    _ < n*n^(2*(k-1)) := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by omega))
    _ = n^(2*k-1) := by
      rw [← pow_succ']
      congr 1
      omega

lemma real_power_gap {n k m : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hm : m^2 < n^(2*k-1)) :
    (m : ℝ) < (n : ℝ) ^ ((k : ℝ)-(1/2 : ℝ)) := by
  have hm' : (m:ℝ)^2 < (n:ℝ)^(2*k-1) := by exact_mod_cast hm
  have hb : ((2*k-1 : ℕ) : ℝ) = 2*(k:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have he : ((n:ℝ)^((k:ℝ)-(1/2:ℝ)))^2 = (n:ℝ)^(2*k-1) := by
    calc
      _ = (n:ℝ)^(((k:ℝ)-(1/2:ℝ))*(2:ℝ)) := by
        rw [Real.rpow_mul (by positivity)]
        norm_num
      _ = (n:ℝ)^((2*k-1:ℕ):ℝ) := by
        congr 1
        rw [hb]
        ring
      _ = _ := Real.rpow_natCast _ _
  have hpos : 0 ≤ (m : ℝ) := by positivity
  have hpos' : 0 ≤ (n:ℝ)^((k:ℝ)-(1/2:ℝ)) := by positivity
  nlinarith [hm']

end ErdosStrausProducts
