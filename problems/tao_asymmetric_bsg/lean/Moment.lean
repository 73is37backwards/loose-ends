module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootBSG

abbrev Word (n L : ℕ) := Fin n → Fin L

def zeroDigit {n L : ℕ} (a : Word n L) (i : Fin n) : ℤ :=
  if (a i).val = 0 then 1 else 0

def zeroCount {n L : ℕ} (J : Finset (Fin n)) (a : Word n L) : ℤ :=
  ∑ i ∈ J, zeroDigit a i

theorem cube_card (n L : ℕ) : (Finset.univ : Finset (Word n L)).card = L^n := by
  simp [Word]

theorem single_zero_card {n L : ℕ} (hL : 0 < L) (i : Fin n) :
    (Finset.univ.filter (fun a : Word n L => (a i).val = 0)).card = L^(n-1) := by
  classical
  let z : Fin L := ⟨0,hL⟩
  have H := Fintype.card_filter_piFinset_const_eq_of_mem
    (Finset.univ : Finset (Fin L)) i (Finset.mem_univ z)
  simpa [Word, z, Fin.ext_iff] using H

theorem double_zero_card {n L : ℕ} (hL : 0 < L) (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ.filter (fun a : Word n L => (a i).val = 0 ∧ (a j).val = 0)).card = L^(n-2) := by
  classical
  let z : Fin L := ⟨0,hL⟩
  let s : Fin n → Finset (Fin L) := fun k => if k = i then {z} else univ
  have hz : z ∈ s j := by simp [s, Ne.symm hij]
  have H := Fintype.card_filter_piFinset_eq_of_mem s j hz
  have hf : (Finset.univ.filter (fun a : Word n L => (a i).val = 0 ∧ (a j).val = 0)) =
      (Fintype.piFinset s).filter (fun a => a j = z) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hi,hj⟩
      refine ⟨?_,Fin.ext hj⟩
      intro k
      by_cases hk : k = i
      · subst k
        simpa [s,z,Fin.ext_iff] using hi
      · simp [s,hk]
    · rintro ⟨hs,hj⟩
      have hi := hs i
      exact ⟨by simpa [s,z,Fin.ext_iff] using hi, by simpa [z,Fin.ext_iff] using hj⟩
  rw [hf,H]
  have hi : i ∈ (Finset.univ : Finset (Fin n)).erase j := by simp [hij]
  rw [← Finset.prod_erase_mul _ _ hi]
  have Hrest : ∏ k ∈ ((Finset.univ : Finset (Fin n)).erase j).erase i, #(s k) = L^(n-2) := by
    calc
      _ = ∏ k ∈ ((Finset.univ : Finset (Fin n)).erase j).erase i, L := by
        apply Finset.prod_congr rfl
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [s,hki]
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hi,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; congr 1
  rw [Hrest]
  simp [s]


theorem single_zero_sum {n L : ℕ} (hL : 0 < L) (i : Fin n) :
    (∑ a : Word n L, zeroDigit a i) = (L : ℤ)^(n-1) := by
  classical
  simp [zeroDigit, single_zero_card hL i]

theorem double_zero_sum {n L : ℕ} (hL : 0 < L) (i j : Fin n) :
    (∑ a : Word n L, zeroDigit a i * zeroDigit a j) =
    if i = j then (L : ℤ)^(n-1) else (L : ℤ)^(n-2) := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    calc
      _ = ∑ a : Word n L, zeroDigit a i := by
        apply Finset.sum_congr rfl
        intro a ha
        unfold zeroDigit
        split_ifs <;> norm_num
      _ = _ := single_zero_sum hL i
  · simp only [hij, ite_false]
    calc
      _ = ∑ a : Word n L, (if (a i).val = 0 ∧ (a j).val = 0 then (1:ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        unfold zeroDigit
        split_ifs <;> simp_all
      _ = _ := by
        simp [double_zero_card hL i j hij]

def centered {n L : ℕ} (a : Word n L) (i : Fin n) : ℤ :=
  (L:ℤ)*zeroDigit a i-1

theorem centered_pair_sum {n L : ℕ} (hn : 2 ≤ n) (hL : 0 < L) (i j : Fin n) :
    (∑ a : Word n L, centered a i * centered a j) =
    if i = j then (L-1:ℤ)*(L:ℤ)^n else 0 := by
  classical
  have H : (∑ a : Word n L, centered a i * centered a j) =
      (L:ℤ)^2 * (∑ a : Word n L, zeroDigit a i * zeroDigit a j) -
      (L:ℤ) * (∑ a : Word n L, zeroDigit a i) -
      (L:ℤ) * (∑ a : Word n L, zeroDigit a j) + (L:ℤ)^n := by
    calc
      _ = ∑ a : Word n L, ((L:ℤ)^2*(zeroDigit a i*zeroDigit a j) -
          (L:ℤ)*zeroDigit a i - (L:ℤ)*zeroDigit a j + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        unfold centered
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [H, double_zero_sum hL, single_zero_sum hL, single_zero_sum hL]
  have hpow1 : (L:ℤ)^(n-1) * L = (L:ℤ)^n := by
    rw [← pow_succ]
    congr 1
    omega
  have hpow2 : (L:ℤ)^(n-2) * L^2 = (L:ℤ)^n := by
    rw [← pow_add]
    congr 1
    omega
  by_cases hij : i=j
  · simp only [hij, ite_true]
    linear_combination (L:ℤ)*hpow1 - 2*hpow1
  · simp only [hij, ite_false]
    linear_combination hpow2 - 2*hpow1

theorem variance_bound {n L : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    (J : Finset (Fin n)) :
    (∑ a : Word n L, ((L:ℤ)*zeroCount J a - J.card)^2) =
      (L:ℤ)^n * J.card * (L-1) := by
  classical
  have H (a : Word n L) : ((L:ℤ)*zeroCount J a - J.card) =
      ∑ i ∈ J, centered a i := by
    simp [zeroCount, centered, Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ = ∑ a : Word n L, ∑ i ∈ J, ∑ j ∈ J, centered a i * centered a j := by
      simp only [H, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ i ∈ J, ∑ j ∈ J, ∑ a : Word n L, centered a i * centered a j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      simp [centered_pair_sum hn hL, mul_comm, mul_left_comm, mul_assoc]

end CrootBSG
