module

public import problems.freiman_restricted_deficit.lean.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace FreimanRestricted

theorem power_to_real (n m D d : ℕ) (hm : 0<m) (hd : 0<d)
    (H : n^(d-1)<2*(16*m*m*D)^d) :
    (n:ℝ)^(1-1/(d:ℝ)) / (32*(m:ℝ)^2) < (D:ℝ) := by
  let B:=16*m*m*D
  have h2 : 2≤2^d := by
    calc
      2=2^1 := by norm_num
      _≤_ := Nat.pow_le_pow_right (by decide : 0<2) hd
  have H' : n^(d-1)<(32*m*m*D)^d := by
    apply H.trans_le
    have H2 := Nat.mul_le_mul_right (B^d) h2
    rw [← mul_pow] at H2
    convert H2 using 1; unfold B; ring
  have Hr : (n:ℝ)^(d-1)<((32*m*m*D:ℕ):ℝ)^d := by exact_mod_cast H'
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hdminus : ((d-1:ℕ):ℝ)/(d:ℝ)=1-1/(d:ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp
  have Hpow := Real.rpow_lt_rpow (by positivity : 0≤(n:ℝ)^(d-1)) Hr (by positivity : 0<1/(d:ℝ))
  rw [← Real.rpow_natCast_mul (by positivity : 0≤(n:ℝ)),
      ← Real.rpow_natCast_mul (by positivity : 0≤((32*m*m*D:ℕ):ℝ))] at Hpow
  rw [show ((d-1:ℕ):ℝ)*(1/(d:ℝ))=1-1/(d:ℝ) by
        rw [show ((d-1:ℕ):ℝ)*(1/(d:ℝ))=((d-1:ℕ):ℝ)/(d:ℝ) by ring,hdminus],
      show (d:ℝ)*(1/(d:ℝ))=1 by field_simp, Real.rpow_one] at Hpow
  apply (div_lt_iff₀ (by positivity : 0<32*(m:ℝ)^2)).2
  push_cast at Hpow
  nlinarith only [Hpow]

end FreimanRestricted
