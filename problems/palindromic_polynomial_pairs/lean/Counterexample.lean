module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
namespace DecimalReverse
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse
def carryFree (a b : ℕ) : Prop :=
  ∀ k : ℕ, (∑ i ∈ Finset.range (k+1), (Nat.digits 10 a).getD i 0 * (Nat.digits 10 b).getD (k-i) 0) < 10
theorem counterexample :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a%10≠0 ∧ b%10≠0 ∧
      rev a ≠ a ∧ rev b ≠ b ∧ rev (a*b) = rev a * rev b ∧ ¬ carryFree a b := by
  refine ⟨78, 87542917, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hh := h 0
  have hv : (∑ i ∈ Finset.range (0+1), (Nat.digits 10 78).getD i 0 *
      (Nat.digits 10 87542917).getD (0-i) 0) = 56 := by decide
  omega
open Polynomial
noncomputable def digitsPoly : List ℕ → Polynomial ℚ
  | [] => 0
  | d :: ds => C (d:ℚ) + X * digitsPoly ds
noncomputable def P (n : ℕ) : Polynomial ℚ := digitsPoly (Nat.digits 10 n)
@[simp] theorem eval_zero_digitsPoly (d : ℕ) (ds : List ℕ) :
    (digitsPoly (d :: ds)).eval 0 = d := by simp [digitsPoly]
theorem literal_counterexample :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a%10≠0 ∧ b%10≠0 ∧
      rev a ≠ a ∧ rev b ≠ b ∧ rev (a*b) = rev a * rev b ∧ P a * P b ≠ P (a*b) := by
  refine ⟨78, 87542917, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  intro h
  have he := congrArg (Polynomial.eval (0:ℚ)) h
  rw [Polynomial.eval_mul] at he
  have hA : Nat.digits 10 78 = 8 :: [7] := by decide
  have hB : Nat.digits 10 87542917 = 7 :: [1,9,2,4,5,7,8] := by decide
  have hC : Nat.digits 10 (78*87542917) = 6 :: [2,5,7,4,3,8,2,8,6] := by decide
  simp only [P, hA, hB, hC, eval_zero_digitsPoly] at he
  norm_num at he
def pad (n k : ℕ) := n * (1 + 10^k + 10^(3*k))
theorem digits_pad (n k : ℕ) (hn : 0<n) (hk : (Nat.digits 10 n).length ≤ k) :
    Nat.digits 10 (pad n k) = Nat.digits 10 n ++ List.replicate (k - (Nat.digits 10 n).length) 0 ++ Nat.digits 10 n ++ List.replicate (2*k - (Nat.digits 10 n).length) 0 ++ Nat.digits 10 n := by
  let l := (Nat.digits 10 n).length
  have h₁ : l + (k-l) = k := by omega
  have h₂ : l + (2*k-l) = 2*k := by omega
  have eq₁ := Nat.digits_append_zeroes_append_digits (b:=10) (k:=2*k-l) (m:=n) (n:=n) (by decide) hn
  change _ = Nat.digits 10 (n + 10^(l+(2*k-l))*n) at eq₁
  rw [h₂] at eq₁
  have eq₂ := Nat.digits_append_zeroes_append_digits (b:=10) (k:=k-l) (m:=n+10^(2*k)*n) (n:=n) (by decide) (by positivity)
  change _ = Nat.digits 10 (n + 10^(l+(k-l))*(n+10^(2*k)*n)) at eq₂
  rw [h₁, ← eq₁] at eq₂
  have hp : pad n k = n + 10^k*(n+10^(2*k)*n) := by
    simp only [pad, show 3*k = k+2*k by omega, pow_add]
    ring
  rw [hp, ← eq₂]
  simp [l,List.append_assoc]
theorem rev_pad (n k : ℕ) (hn : 0<n) (hk : (Nat.digits 10 n).length ≤ k) :
    rev (pad n k) = rev n * (1+10^(2*k)+10^(3*k)) := by
  let l := (Nat.digits 10 n).length
  have h₁ : l + (k-l) = k := by omega
  have h₂ : l + (2*k-l) = 2*k := by omega
  unfold rev
  rw [digits_pad n k hn hk]
  simp only [List.reverse_append, List.reverse_replicate, List.length_reverse,
    Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_replicate, zero_add]
  set z := Nat.ofDigits 10 (Nat.digits 10 n).reverse
  change z+10^l*(10^(2*k-l)*(z+10^l*(10^(k-l)*z))) = z*(1+10^(2*k)+10^(3*k))
  calc
    _ = z+ (10^l*10^(2*k-l))*(z+(10^l*10^(k-l))*z) := by ring
    _ = _ := by rw [←pow_add, ←pow_add, h₁, h₂]; rw [show 3*k=2*k+k by omega,pow_add]; ring
theorem padded_counterexamples (k : ℕ) (hk : 10≤k) :
    let a := pad 78 k
    let b := 87542917
    0<a ∧ 0<b ∧ rev a ≠ a ∧ rev b ≠ b ∧ rev (a*b) = rev a * rev b ∧ P a * P b ≠ P (a*b) := by
  dsimp
  have ha := rev_pad 78 k (by decide) (by change 2≤k; omega)
  have hc := rev_pad (78*87542917) k (by decide) (by change 10≤k; omega)
  have hA : rev 78 = 87 := by decide
  have hB : rev 87542917 = 71924578 := by decide
  have hC : rev (78*87542917) = 87*71924578 := by decide
  have hp : pad 78 k * 87542917 = pad (78*87542917) k := by unfold pad; ring
  have hAunits : (Nat.digits 10 78) = 8 :: [7] := by decide
  have hBunits : (Nat.digits 10 87542917) = 7 :: [1,9,2,4,5,7,8] := by decide
  have hCunits : Nat.digits 10 (78*87542917) = 6 :: [2,5,7,4,3,8,2,8,6] := by decide
  have hka : 0<k := by omega
  have hk2 : 0<2*k := by omega
  have hk3 : 0<3*k := by omega
  have hpow (d : ℕ) (hd : 0<d) : 10^d % 10 = 0 := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    simp [pow_succ]
  refine ⟨by unfold pad; positivity, by decide, ?_, by decide, ?_, ?_⟩
  · intro hn
    rw [ha,hA] at hn
    have hh := congrArg (fun x : ℕ => x%10) hn
    simp [pad, Nat.mul_mod, Nat.add_mod, hpow k hka, hpow (2*k) hk2, hpow (3*k) hk3] at hh
  · rw [hp,hc,ha,hA,hB,hC]
    ring
  · intro h
    have hh := congrArg (Polynomial.eval (0:ℚ)) h
    rw [Polynomial.eval_mul, hp] at hh
    simp only [P, digits_pad 78 k (by decide) (by change 2≤k; omega), digits_pad (78*87542917) k (by decide) (by change 10≤k; omega),hAunits,hBunits,hCunits,List.cons_append,eval_zero_digitsPoly] at hh
    norm_num at hh
theorem pow10_ge (k : ℕ) : k ≤ 10^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h : 0 < (10:ℕ)^k := by positivity
    omega
theorem unbounded_counterexamples (N : ℕ) :
    ∃ a b : ℕ, N≤a ∧ 0<a ∧ 0<b ∧ rev a ≠ a ∧ rev b ≠ b ∧ rev (a*b) = rev a * rev b ∧ P a * P b ≠ P (a*b) := by
  let k := N+10
  have H := padded_counterexamples k (by dsimp [k]; omega)
  refine ⟨pad 78 k, 87542917, ?_, H⟩
  have h := pow10_ge k
  unfold pad
  dsimp [k] at *
  have he : 0 < (10:ℕ)^(3*(N+10)) := by positivity
  omega
end DecimalReverse
