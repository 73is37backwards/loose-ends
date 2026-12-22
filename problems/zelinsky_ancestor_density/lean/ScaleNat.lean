module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

namespace ZelinskyAncestor
def iterSqrt : ℕ→ℕ→ℕ
| 0, n => n
| j+1,n => (iterSqrt j n).sqrt

theorem iterSqrt_bounds (j n : ℕ) :
    (iterSqrt j n)^(2^j) ≤ n ∧ n < (iterSqrt j n+1)^(2^j) := by
  induction j with
  | zero => simp [iterSqrt]
  | succ j ih =>
    simp only [iterSqrt,pow_succ]
    constructor
    · rw [mul_comm (2^j) 2,pow_mul]
      exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans ih.1
    · rw [mul_comm (2^j) 2,pow_mul]
      exact ih.2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ_sqrt' _) _)

theorem iterSqrt_pos {j n : ℕ} (hn : 0 < n) : 0 < iterSqrt j n := by
  induction j with
  | zero => exact hn
  | succ j ih => exact Nat.sqrt_pos.mpr ih

def cutoffB (X : ℕ) : ℕ := iterSqrt 3 X
def cutoffE (X : ℕ) : ℕ := Nat.log 2 (cutoffB X^2)+1

theorem cutoff_good (X e v : ℕ) (hX : 0 < X) (he : e < cutoffE X) (hv : v≤cutoffB X) :
    (2^e*v^2)^2≤X := by
  have hb : 0 < cutoffB X := iterSqrt_pos (j:=3) hX
  have hB : cutoffB X^8≤X := by simpa [cutoffB] using (iterSqrt_bounds 3 X).1
  have hE : 2^e≤cutoffB X^2 := Nat.pow_le_of_le_log (by positivity) (show e≤Nat.log 2 (cutoffB X^2) by
    exact Nat.le_of_lt_succ he)
  calc
    _ ≤ (cutoffB X^2*cutoffB X^2)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hE (Nat.pow_le_pow_left hv _)) _
    _ = _ := by ring
    _ ≤ _ := hB

theorem cutoff_bad_E (X : ℕ) : cutoffB X^2 < 2^cutoffE X :=
  Nat.lt_pow_succ_log_self (b:=2) (by decide) _
end ZelinskyAncestor
