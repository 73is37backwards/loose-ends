module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence
/-- A nonnegative subadditive interval functional has a geometric prefix bound
if its aligned base-four blocks obey such a bound.  The functional may be the
discrepancy seminorm of the interval's counting measure minus its mean. -/
theorem aligned_prefix_bound (F : ℕ → ℕ → ℝ) (C q K : ℝ)
    (hC : 0 ≤ C) (hq : 1 < q) (hK : C ≤ K) (hstep : 3*C+K ≤ K*q)
    (hzero : ∀ a, F a 0 = 0)
    (hadd : ∀ a r s, F a (r+s) ≤ F a r + F (a+r) s)
    (hblock : ∀ a m, F (a*4^m) (4^m) ≤ C*q^m) :
    ∀ m a r, r ≤ 4^m → F (a*4^m) r ≤ K*q^m := by
  intro m
  induction m with
  | zero =>
    intro a r hr
    simp only [pow_zero,mul_one] at hr ⊢
    have hh : r = 0 ∨ r = 1 := by omega
    rcases hh with rfl | rfl
    · rw [hzero]
      linarith
    · have h := hblock a 0
      simpa using h.trans (by simpa using hK)
  | succ m ih =>
    intro a r hr
    by_cases he : r=4^(m+1)
    · rw [he]
      exact (hblock a (m+1)).trans (mul_le_mul_of_nonneg_right hK (pow_nonneg (by linarith) _))
    let b : ℕ := 4^m
    let j : ℕ := r/b
    let s : ℕ := r%b
    have hb : 0 < b := by dsimp [b]; positivity
    have heq : r = j*b+s := by dsimp [j,s]; exact (Nat.div_add_mod r b).symm.trans (by ac_rfl)
    have hs : s < b := Nat.mod_lt _ hb
    have hr' : r<4*b := by
      have hh : 4^(m+1)=4*b := by dsimp [b]; rw [pow_succ]; ac_rfl
      omega
    have hj : j≤3 := by
      by_contra hn
      have h4 : 4≤j := by omega
      have ht := Nat.mul_le_mul_right b h4
      omega
    have hstart : a*4^(m+1) = (a*4)*b := by dsimp [b]; rw [pow_succ]; ring
    rw [hstart,heq]
    apply (hadd _ _ _).trans
    have hwhole : ∀ k, F ((a*4)*b) (k*b) ≤ (k:ℝ)*(C*q^m) := by
      intro k
      induction k with
      | zero => simp [hzero]
      | succ k hk =>
        rw [Nat.succ_mul]
        apply (hadd _ _ _).trans
        have hnext : (a*4)*b+k*b = (a*4+k)*b := by ring
        rw [hnext]
        have h := hblock (a*4+k) m
        change F ((a*4+k)*b) b ≤ C*q^m at h
        simp only [Nat.cast_succ]
        linarith
    have hrest := ih (a*4+j) s (Nat.le_of_lt hs)
    change F ((a*4+j)*b) s ≤ K*q^m at hrest
    rw [show (a*4)*b+j*b=(a*4+j)*b by ring]
    have hjs : (j:ℝ)≤3 := by exact_mod_cast hj
    have hpos : 0 ≤ q^m := pow_nonneg (by linarith) _
    have hwhole' := (hwhole j).trans (mul_le_mul_of_nonneg_right hjs (mul_nonneg hC hpos))
    rw [pow_succ]
    calc
      F (a*4*b) (j*b) + F ((a*4+j)*b) s ≤ (3*C+K)*q^m := by linarith
      _ ≤ (K*q)*q^m := mul_le_mul_of_nonneg_right hstep hpos
      _ = K*(q^m*q) := by ring

/-- The aligned estimate implies the same power for all prefixes. -/
theorem power_prefix (F : ℕ → ℕ → ℝ) (C β : ℝ)
    (hC : 0 ≤ C) (hβ : 0 < β)
    (hzero : ∀ a, F a 0 = 0)
    (hadd : ∀ a r s, F a (r+s) ≤ F a r + F (a+r) s)
    (hblock : ∀ a m, F (a*4^m) (4^m) ≤ C*((4:ℝ)^m)^β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, F 0 n ≤ B*(n:ℝ)^β := by
  let q : ℝ := (4:ℝ)^β
  have hq : 1<q := Real.one_lt_rpow (by norm_num) hβ
  have hqp : 0<q := by linarith
  let K : ℝ := C+3*C/(q-1)
  have hK : C ≤ K := by
    dsimp [K]
    have := div_nonneg (show 0≤3*C by positivity) (show 0≤q-1 by linarith)
    linarith
  have hstep : 3*C+K ≤ K*q := by
    have hne : q-1 ≠ 0 := by linarith
    have hEq : K*(q-1)=C*(q-1)+3*C := by
      dsimp [K]
      field_simp
    nlinarith
  have hpow (m : ℕ) : q^m = ((4:ℝ)^m)^β := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (4:ℝ))]
    rw [mul_comm, Real.rpow_natCast_mul (by norm_num : 0 ≤ (4:ℝ))]
  have hh (a m : ℕ) : F (a*4^m) (4^m) ≤ C*q^m := by rw [hpow]; exact hblock a m
  have H := aligned_prefix_bound F C q K hC hq hK hstep hzero hadd hh
  refine ⟨K*q, mul_nonneg (hC.trans hK) hqp.le, ?_⟩
  intro n
  by_cases hn : n=0
  · subst n
    rw [hzero, Nat.cast_zero, Real.zero_rpow hβ.ne', mul_zero]
  let m := Nat.log 4 n
  have hle : n ≤ 4^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(4:ℕ)) n).le
  have hlow : 4^m ≤ n := Nat.pow_log_le_self 4 hn
  have hf := H (m+1) 0 n hle
  rw [zero_mul, pow_succ] at hf
  have hpowle : q^m ≤ (n:ℝ)^β := by
    rw [hpow]
    apply Real.rpow_le_rpow (by positivity) _ hβ.le
    exact_mod_cast hlow
  apply hf.trans
  calc
    K*(q^m*q) = (K*q)*q^m := by ring
    _ ≤ (K*q)*(n:ℝ)^β := mul_le_mul_of_nonneg_left hpowle (mul_nonneg (hC.trans hK) hqp.le)

/-- A remainder of at most five points in a six-face cycling construction
does not affect the power estimate. -/
theorem six_face_prefix (F : ℕ → ℕ → ℝ) (C β R : ℝ)
    (hC : 0 ≤ C) (hβ : 0 < β) (hR : 0 ≤ R)
    (hzero : ∀ a, F a 0 = 0)
    (hadd : ∀ a r s, F a (r+s) ≤ F a r + F (a+r) s)
    (hblock : ∀ a m, F (6*(a*4^m)) (6*4^m) ≤ C*((4:ℝ)^m)^β)
    (htail : ∀ a r, r<6 → F a r ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, F 0 n ≤ B*(n:ℝ)^β := by
  let G (a r : ℕ) := F (6*a) (6*r)
  have hGzero (a : ℕ) : G a 0 = 0 := by simp [G,hzero]
  have hGadd (a r s : ℕ) : G a (r+s) ≤ G a r + G (a+r) s := by
    simp only [G, Nat.mul_add]; exact hadd _ _ _
  obtain ⟨B,hB,hG⟩ := power_prefix G C β hC hβ hGzero hGadd hblock
  refine ⟨B+R, add_nonneg hB hR, ?_⟩
  intro n
  by_cases hn : n=0
  · simp [hn,hzero, Real.zero_rpow hβ.ne']
  have hnpos : 1 ≤ n := by omega
  let m := n/6
  let r := n%6
  have hr : r<6 := Nat.mod_lt _ (by decide)
  have hnr : n=6*m+r := by
    dsimp [m,r]
    rw [add_comm]
    exact (Nat.mod_add_div n 6).symm
  have hF := hadd 0 (6*m) r
  rw [← hnr,zero_add] at hF
  have hm := hG m
  change F (6*0) (6*m) ≤ B*(m:ℝ)^β at hm
  rw [mul_zero] at hm
  have hml : m≤n := Nat.div_le_self _ _
  have hp := Real.rpow_le_rpow (show 0≤(m:ℝ) by positivity) (show (m:ℝ)≤n by exact_mod_cast hml) hβ.le
  have h1 : 1 ≤ (n:ℝ)^β := by
    have hh := Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) (show (1:ℝ)≤n by exact_mod_cast hnpos) hβ.le
    simpa using hh
  have ht := htail (6*m) r hr
  have hBP := mul_le_mul_of_nonneg_left hp hB
  have hRP := mul_le_mul_of_nonneg_left h1 hR
  calc
    F 0 n ≤ B*(m:ℝ)^β+R := by linarith
    _ ≤ (B+R)*(n:ℝ)^β := by rw [add_mul]; linarith

#print axioms aligned_prefix_bound
#print axioms power_prefix
#print axioms six_face_prefix
end SphereSequence
