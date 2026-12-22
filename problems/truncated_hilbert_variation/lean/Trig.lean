module

public import Mathlib

/-!
# A concentrated trigonometric polynomial

`kernel m` is the normalised Dirichlet-type kernel `sin (n t) / (n sin t)`, `n = 2 m + 1`, written
as a cosine sum, and `osc m t = cos (6 n t) * kernel m t ^ 2`.  The file records that `osc m` has
only high frequencies, together with the size of the function and of its derivative.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped Interval

namespace TruncatedHilbert

/-- `f` is continuous and orthogonal on `[-π, π]` to all frequencies larger than `d`. -/
structure LowFreq (d : ℕ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  cos_orth : ∀ M : ℤ, (d : ℤ) < |M| → ∫ t in (-π)..π, f t * cos (M * t) = 0
  sin_orth : ∀ M : ℤ, (d : ℤ) < |M| → ∫ t in (-π)..π, f t * sin (M * t) = 0

lemma integral_cos_int {M : ℤ} (hM : M ≠ 0) : ∫ t in (-π)..π, cos (M * t) = 0 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hM', integral_cos]
  simp [mul_neg, sin_neg, sin_int_mul_pi]

lemma integral_sin_int (M : ℤ) : ∫ t in (-π)..π, sin (M * t) = 0 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hM', integral_sin]
  simp [mul_neg, cos_neg]

lemma lowFreq_one : LowFreq 0 (fun _ => 1) where
  cont := continuous_const
  cos_orth M hM := by
    simpa using integral_cos_int (abs_pos.1 (by exact_mod_cast hM))
  sin_orth M _ := by simpa using integral_sin_int M

namespace LowFreq

variable {d e : ℕ} {f : ℝ → ℝ}

lemma const_mul (hf : LowFreq d f) (c : ℝ) : LowFreq d (fun t => c * f t) where
  cont := continuous_const.mul hf.cont
  cos_orth M hM := by simp [mul_assoc, hf.cos_orth M hM]
  sin_orth M hM := by simp [mul_assoc, hf.sin_orth M hM]

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, LowFreq d (F i)) :
    LowFreq d (fun t => ∑ i ∈ s, F i t) where
  cont := continuous_finsetSum s fun i hi => (hF i hi).cont
  cos_orth M hM := by
    simp only [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun i hi => ?_]
    · exact Finset.sum_eq_zero fun i hi => (hF i hi).cos_orth M hM
    · exact ((hF i hi).cont.mul (by fun_prop)).intervalIntegrable _ _
  sin_orth M hM := by
    simp only [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun i hi => ?_]
    · exact Finset.sum_eq_zero fun i hi => (hF i hi).sin_orth M hM
    · exact ((hF i hi).cont.mul (by fun_prop)).intervalIntegrable _ _

private lemma lt_abs_add {M j : ℤ} (hj : |j| ≤ e) (hM : ((d + e : ℕ) : ℤ) < |M|) :
    (d : ℤ) < |M + j| ∧ (d : ℤ) < |M - j| := by
  push_cast at hM
  constructor
  · have := abs_sub_abs_le_abs_sub M (-j)
    rw [abs_neg, sub_neg_eq_add] at this; omega
  · have := abs_sub_abs_le_abs_sub M j; omega

lemma mul_cos (hf : LowFreq d f) {j : ℤ} (hj : |j| ≤ e) :
    LowFreq (d + e) (fun t => f t * cos (j * t)) where
  cont := hf.cont.mul (by fun_prop)
  cos_orth M hM := by
    obtain ⟨h1, h2⟩ := lt_abs_add hj hM
    have e1 : ∀ t : ℝ, f t * cos (j * t) * cos (M * t) =
        (1 / 2) * (f t * cos ((M + j : ℤ) * t)) + (1 / 2) * (f t * cos ((M - j : ℤ) * t)) := by
      intro t; push_cast; rw [add_mul, sub_mul, cos_add, cos_sub]; ring
    have hc := hf.cont
    simp_rw [e1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf.cos_orth _ h1, hf.cos_orth _ h2]
    ring
  sin_orth M hM := by
    obtain ⟨h1, h2⟩ := lt_abs_add hj hM
    have e1 : ∀ t : ℝ, f t * cos (j * t) * sin (M * t) =
        (1 / 2) * (f t * sin ((M + j : ℤ) * t)) + (1 / 2) * (f t * sin ((M - j : ℤ) * t)) := by
      intro t; push_cast; rw [add_mul, sub_mul, sin_add, sin_sub]; ring
    have hc := hf.cont
    simp_rw [e1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf.sin_orth _ h1, hf.sin_orth _ h2]
    ring

lemma mul_sin (hf : LowFreq d f) : LowFreq (d + 1) (fun t => f t * sin t) where
  cont := hf.cont.mul continuous_sin
  cos_orth M hM := by
    obtain ⟨h1, h2⟩ := lt_abs_add (d := d) (e := 1) (j := 1) (by simp) hM
    have e1 : ∀ t : ℝ, f t * sin t * cos (M * t) =
        (1 / 2) * (f t * sin ((M + 1 : ℤ) * t)) + (-1 / 2) * (f t * sin ((M - 1 : ℤ) * t)) := by
      intro t; push_cast; rw [add_mul, sub_mul, sin_add, sin_sub, one_mul]; ring
    have hc := hf.cont
    simp_rw [e1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf.sin_orth _ h1, hf.sin_orth _ h2]
    ring
  sin_orth M hM := by
    obtain ⟨h1, h2⟩ := lt_abs_add (d := d) (e := 1) (j := 1) (by simp) hM
    have e1 : ∀ t : ℝ, f t * sin t * sin (M * t) =
        (-1 / 2) * (f t * cos ((M + 1 : ℤ) * t)) + (1 / 2) * (f t * cos ((M - 1 : ℤ) * t)) := by
      intro t; push_cast; rw [add_mul, sub_mul, cos_add, cos_sub, one_mul]; ring
    have hc := hf.cont
    simp_rw [e1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf.cos_orth _ h1, hf.cos_orth _ h2]
    ring

lemma mul_cos_pow (hf : LowFreq d f) (k : ℕ) : LowFreq (d + k) (fun t => f t * cos t ^ k) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := ih.mul_cos (e := 1) (j := 1) (by simp)
    simpa [pow_succ, mul_assoc, add_assoc] using this

lemma mul_sin_pow (hf : LowFreq d f) (k : ℕ) : LowFreq (d + k) (fun t => f t * sin t ^ k) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa [pow_succ, mul_assoc, add_assoc] using ih.mul_sin

end LowFreq

/-- The frequencies `2 (m - j)`, `0 ≤ j ≤ 2 m`. -/
def freq (m j : ℕ) : ℤ := 2 * ((m : ℤ) - j)

/-- The odd integer `2 m + 1`, as a real number. -/
noncomputable def deg (m : ℕ) : ℝ := 2 * m + 1

/-- The kernel `sin (n t) / (n sin t)`, `n = 2 m + 1`. -/
noncomputable def kernel (m : ℕ) (t : ℝ) : ℝ :=
  1 / deg m * ∑ j ∈ Finset.range (2 * m + 1), cos (freq m j * t)

/-- The derivative of `kernel m`. -/
noncomputable def kernel' (m : ℕ) (t : ℝ) : ℝ :=
  1 / deg m * ∑ j ∈ Finset.range (2 * m + 1), -(sin (freq m j * t) * freq m j)

/-- The oscillating bump on the circle. -/
noncomputable def osc (m : ℕ) (t : ℝ) : ℝ := cos ((6 * (2 * m + 1) : ℤ) * t) * kernel m t ^ 2

/-- The derivative of `osc m`. -/
noncomputable def osc' (m : ℕ) (t : ℝ) : ℝ :=
  -(sin ((6 * (2 * m + 1) : ℤ) * t) * (6 * deg m)) * kernel m t ^ 2 +
    cos ((6 * (2 * m + 1) : ℤ) * t) * (2 * kernel m t * kernel' m t)

lemma one_le_deg (m : ℕ) : 1 ≤ deg m := by unfold deg; linarith [Nat.cast_nonneg (α := ℝ) m]

lemma deg_pos (m : ℕ) : 0 < deg m := one_pos.trans_le (one_le_deg m)

lemma abs_freq_le {m j : ℕ} (hj : j ∈ Finset.range (2 * m + 1)) : |freq m j| ≤ (2 * m : ℕ) := by
  rw [Finset.mem_range] at hj
  rw [freq, abs_le]; push_cast; omega

lemma abs_freq_le_deg {m j : ℕ} (hj : j ∈ Finset.range (2 * m + 1)) :
    |(freq m j : ℝ)| ≤ deg m := by
  have h : |(freq m j : ℝ)| ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast abs_freq_le hj
  unfold deg; push_cast at h; linarith

lemma continuous_kernel (m : ℕ) : Continuous (kernel m) := by unfold kernel; fun_prop

lemma continuous_kernel' (m : ℕ) : Continuous (kernel' m) := by unfold kernel'; fun_prop

lemma continuous_osc (m : ℕ) : Continuous (osc m) := by
  have := continuous_kernel m; unfold osc; fun_prop

lemma continuous_osc' (m : ℕ) : Continuous (osc' m) := by
  have := continuous_kernel m; have := continuous_kernel' m; unfold osc'; fun_prop

lemma hasDerivAt_kernel (m : ℕ) (t : ℝ) : HasDerivAt (kernel m) (kernel' m t) t := by
  unfold kernel kernel'
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => ?_)
  have := ((hasDerivAt_id t).const_mul (freq m j : ℝ)).cos
  simpa using this

lemma hasDerivAt_osc (m : ℕ) (t : ℝ) : HasDerivAt (osc m) (osc' m t) t := by
  have h1 := ((hasDerivAt_id t).const_mul ((6 * (2 * m + 1) : ℤ) : ℝ)).cos
  have h2 := (hasDerivAt_kernel m t).pow 2
  have := h1.mul h2
  refine this.congr_deriv ?_
  simp only [osc', deg, id, Pi.pow_apply]
  push_cast; ring

lemma kernel_reflect (m : ℕ) (t : ℝ) : kernel m (π - t) = kernel m t := by
  unfold kernel
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (freq m j : ℝ) * (π - t) = ((m : ℤ) - j : ℤ) * (2 * π) - freq m j * t := by
    unfold freq; push_cast; ring
  rw [this, cos_int_mul_two_pi_sub]

lemma osc_reflect (m : ℕ) (t : ℝ) : osc m (π - t) = osc m t := by
  unfold osc
  have : ((6 * (2 * m + 1) : ℤ) : ℝ) * (π - t) =
      (3 * (2 * m + 1) : ℤ) * (2 * π) - ((6 * (2 * m + 1) : ℤ) : ℝ) * t := by push_cast; ring
  rw [kernel_reflect, this, cos_int_mul_two_pi_sub]

lemma osc_periodic (m : ℕ) : Function.Periodic (osc m) (2 * π) := by
  intro t
  have hk : kernel m (t + 2 * π) = kernel m t := by
    unfold kernel
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, cos_add_int_mul_two_pi]
  rw [osc, osc, hk, mul_add, cos_add_int_mul_two_pi]

lemma abs_kernel_le (m : ℕ) (t : ℝ) : |kernel m t| ≤ 1 := by
  have hd := deg_pos m
  rw [kernel, abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hd, mul_one]
  calc |∑ j ∈ Finset.range (2 * m + 1), cos (freq m j * t)|
      ≤ ∑ j ∈ Finset.range (2 * m + 1), |cos (freq m j * t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => abs_cos_le_one _
    _ = deg m := by simp [deg]

lemma abs_kernel'_le (m : ℕ) (t : ℝ) : |kernel' m t| ≤ deg m := by
  have hd := deg_pos m
  rw [kernel', abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hd]
  calc |∑ j ∈ Finset.range (2 * m + 1), -(sin (freq m j * t) * freq m j)|
      ≤ ∑ j ∈ Finset.range (2 * m + 1), |-(sin (freq m j * t) * freq m j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), deg m := Finset.sum_le_sum fun j hj => by
        rw [abs_neg, abs_mul]
        exact (mul_le_mul (abs_sin_le_one _) (abs_freq_le_deg hj) (abs_nonneg _) zero_le_one).trans
          (one_mul _).le
    _ = deg m * deg m := by simp [deg]; ring

/-- The kernel is at least `1 / 2` on an interval of length comparable to `1 / n`. -/
lemma half_le_kernel {m : ℕ} {t : ℝ} (ht : |t| ≤ π / 3 / deg m) : 1 / 2 ≤ kernel m t := by
  have hd := deg_pos m
  rw [kernel, one_div (deg m), le_inv_mul_iff₀ hd]
  calc deg m * (1 / 2) = ∑ j ∈ Finset.range (2 * m + 1), (1 / 2 : ℝ) := by simp [deg]
    _ ≤ _ := Finset.sum_le_sum fun j hj => ?_
  rw [← cos_abs, ← cos_pi_div_three]
  have h : |(freq m j : ℝ) * t| ≤ π / 3 := by
    rw [abs_mul]
    calc |(freq m j : ℝ)| * |t| ≤ deg m * (π / 3 / deg m) :=
          mul_le_mul (abs_freq_le_deg hj) ht (abs_nonneg _) hd.le
      _ = π / 3 := by field_simp
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h

/-- Parseval's identity for a finite sum with distinct integer frequencies. -/
lemma parseval (m : ℕ) (c : ℕ → ℝ) :
    ∫ t in (-π)..π, ((∑ j ∈ Finset.range (2 * m + 1), c j * cos (freq m j * t)) ^ 2 +
      (∑ j ∈ Finset.range (2 * m + 1), c j * sin (freq m j * t)) ^ 2) =
      2 * π * ∑ j ∈ Finset.range (2 * m + 1), c j ^ 2 := by
  have e1 : ∀ t : ℝ, (∑ j ∈ Finset.range (2 * m + 1), c j * cos (freq m j * t)) ^ 2 +
      (∑ j ∈ Finset.range (2 * m + 1), c j * sin (freq m j * t)) ^ 2 =
      ∑ i ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (2 * m + 1),
        c i * c j * cos ((freq m i - freq m j : ℤ) * t) := by
    intro t
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [sub_mul, cos_sub]; ring
  simp_rw [e1]
  rw [intervalIntegral.integral_finsetSum
    fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum
    fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _, Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hij
    rw [intervalIntegral.integral_const_mul, integral_cos_int, mul_zero]
    unfold freq; omega
  · exact fun h => absurd hi h

lemma integral_kernel_sq_le (m : ℕ) : ∫ t in (-π)..π, kernel m t ^ 2 ≤ 2 * π / deg m := by
  have hd := deg_pos m
  have h := parseval m fun _ => 1 / deg m
  calc ∫ t in (-π)..π, kernel m t ^ 2 ≤ _ := ?_
    _ = _ := h
    _ = 2 * π / deg m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ((2 * m + 1 : ℕ) : ℝ) = deg m := by simp [deg]
        rw [this]; field_simp
  refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (((continuous_kernel m).pow 2).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
  rw [kernel, Finset.mul_sum]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma integral_kernel'_sq_le (m : ℕ) : ∫ t in (-π)..π, kernel' m t ^ 2 ≤ 2 * π * deg m := by
  have hd := deg_pos m
  have h := parseval m fun j => 1 / deg m * freq m j
  calc ∫ t in (-π)..π, kernel' m t ^ 2 ≤ _ := ?_
    _ = _ := h
    _ ≤ 2 * π * ∑ j ∈ Finset.range (2 * m + 1), (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
        rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (by positivity), one_div,
          inv_mul_le_iff₀ hd, mul_one]
        exact abs_freq_le_deg hj
    _ = 2 * π * deg m := by simp [deg]
  refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (((continuous_kernel' m).pow 2).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
  have : kernel' m t =
      -∑ j ∈ Finset.range (2 * m + 1), 1 / deg m * freq m j * sin (freq m j * t) := by
    rw [kernel', Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, neg_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma lowFreq_kernel_mul {d : ℕ} {f : ℝ → ℝ} (hf : LowFreq d f) (m : ℕ) :
    LowFreq (d + 2 * m) (fun t => f t * kernel m t) := by
  have h : LowFreq (d + 2 * m) (fun t => 1 / deg m *
      ∑ j ∈ Finset.range (2 * m + 1), f t * cos (freq m j * t)) :=
    (LowFreq.sum _ fun j hj => hf.mul_cos (abs_freq_le hj)).const_mul _
  convert h using 2 with t
  rw [kernel, ← Finset.mul_sum]; ring

/-- The bump `osc m` is orthogonal to `cos ^ 4 * sin ^ k` for `k ≤ 2 m`. -/
lemma integral_osc_mul (m : ℕ) {k : ℕ} (hk : k ≤ 2 * m) :
    ∫ t in (-π)..π, osc m t * cos t ^ 4 * sin t ^ k = 0 := by
  have h := (((lowFreq_kernel_mul (lowFreq_kernel_mul lowFreq_one m) m).mul_cos_pow 4).mul_sin_pow
    k).cos_orth (6 * (2 * m + 1)) (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [osc]; ring

end TruncatedHilbert
