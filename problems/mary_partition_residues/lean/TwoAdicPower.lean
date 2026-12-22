module

public import Mathlib.Algebra.Ring.Identities
public import Mathlib.Tactic

@[expose] public section

namespace TwoAdicPower
variable {R : Type*} [Ring R]

theorem add_nsmul_mul (n : ℕ) (A B : R) :
    (1+n•A)*(1+n•B) = 1+n•(A+B+n•(A*B)) := by
  rw [add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,smul_add,smul_smul]
  abel

theorem square_factor (n : ℕ) (hn : 4∣n) (A : R) :
    ∃ B : R, (1+n•A)^2 = 1+(2*n)•(A+2•B) := by
  obtain ⟨k,rfl⟩ := hn
  refine ⟨k•(A*A),?_⟩
  rw [pow_two,add_nsmul_mul]
  have h : A+A = 2•A := (two_nsmul A).symm
  rw [h,smul_add,smul_smul,smul_smul,smul_add,smul_smul,smul_smul]
  rw [show 4*k*2=2*(4*k) by ring, show 4*k*(4*k)=2*(4*k)*2*k by ring]

/-- After repeated squaring, the first nonzero 2-adic coefficient is unchanged modulo 2. -/
theorem power_two_factor (n : ℕ) (hn : 4∣n) (A : R) (k : ℕ) :
    ∃ B : R, (1+n•A)^(2^k) = 1+(n*2^k)•(A+2•B) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := square_factor (n*2^k) (dvd_mul_of_dvd_left hn _) (A+2•B)
    refine ⟨B+C,?_⟩
    rw [pow_succ,pow_mul,hB,hC,smul_add]
    rw [show 2*(n*2^k)=n*(2^k*2) by ring]
    simp [smul_add,add_assoc]

theorem any_power_factor (n : ℕ) (hn : 2∣n) (A : R) (k : ℕ) :
    ∃ B : R, (1+n•A)^k = 1+n•(k•A+2•B) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨l,hl⟩ := hn
    refine ⟨B+l•((k•A+2•B)*A),?_⟩
    rw [pow_succ,hB,add_nsmul_mul]
    congr 1
    congr 1
    rw [succ_nsmul,smul_add,smul_smul,← hl]
    rw [add_nsmul,one_nsmul]
    abel

theorem odd_power_factor (n : ℕ) (hn : 2∣n) (A : R) (h : ℕ) (hh : Odd h) :
    ∃ B : R, (1+n•A)^h = 1+n•(A+2•B) := by
  obtain ⟨B,hB⟩ := any_power_factor n hn A h
  obtain ⟨l,hl⟩ := hh
  refine ⟨l•A+B,?_⟩
  rw [hB,hl,add_nsmul,one_nsmul,mul_nsmul,smul_add]
  simp only [smul_smul, Nat.mul_comm l 2, smul_add]
  abel

/-- Difference lemma for a power whose exponent is 2^k times an odd number. -/
theorem exact_first_coefficient (n : ℕ) (hn : 4∣n) (A : R) (k h : ℕ) (hh : Odd h) :
    ∃ B : R, (1+n•A)^(2^k*h) = 1+(n*2^k)•(A+2•B) := by
  obtain ⟨B,hB⟩ := power_two_factor n hn A k
  obtain ⟨C,hC⟩ := odd_power_factor (n*2^k)
    (dvd_mul_of_dvd_left (dvd_trans (by decide : 2∣4) hn) _) (A+2•B) h hh
  refine ⟨B+C,?_⟩
  rw [pow_mul,hB,hC]
  simp [smul_add,add_assoc]

end TwoAdicPower
