module

public import Mathlib

@[expose] public section

/-! Elementary lemmas used in the paper. The main theorem is NOT formalized. -/

open Real

namespace ReducedBodyMaxArea

/-- Contribution of a gap of length `g` to the area. -/
noncomputable def phi (g : ℝ) : ℝ := 2 * tan (g / 2) - g

/-- The two forms of the constant: `(π + φ(π/3)) / 4 = (π + √3) / 6`. -/
theorem limit_area : (π + phi (π / 3)) / 4 = (π + √3) / 6 := by
  have h : tan (π / 3 / 2) = 1 / √3 := by
    rw [show π / 3 / 2 = π / 6 by ring, tan_pi_div_six]
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have hp : √3 ≠ 0 := by positivity
  have h1 : 1 / √3 = √3 / 3 := by field_simp; nlinarith
  rw [phi, h, h1]; ring

/-- Lemma 8, for a sinusoid normalised to `sin` on `[a, b] ⊆ [0, π]`. -/
theorem gap_inequality {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) (hlt : b - a < π) :
    tan ((b - a) / 2) * |sin b - sin a| ≤ ∫ y in a..b, sin y := by
  rw [integral_sin]
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (b - a) / 2 := ⟨_, rfl⟩
  have ea : a = m - t := by linarith
  have eb : b = m + t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
  have h1 : 0 ≤ sin (m - t) := by rw [← ea]; exact sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  have h2 : 0 ≤ sin (m + t) := by rw [← eb]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) hb
  rw [sin_sub] at h1
  rw [sin_add] at h2
  have key : tan t * |cos m| ≤ sin m := by
    rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ hc]
    rcases abs_cases (cos m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have e1 : sin b - sin a = 2 * sin t * cos m := by rw [ea, eb, sin_add, sin_sub]; ring
  have e2 : cos a - cos b = 2 * sin t * sin m := by rw [ea, eb, cos_add, cos_sub]; ring
  rw [← ht, e1, e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * sin t)]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 * sin t)]

/-- `φ(g) ≤ tan(g/2)^2 * g`, used for short gaps in Section 6.1. -/
theorem phi_le {g : ℝ} (h0 : 0 ≤ g) (h1 : g < π) : phi g ≤ tan (g / 2) ^ 2 * g := by
  have hc : 0 < cos (g / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 2 * sin (g / 2) * cos (g / 2) ≤ g := by
    rw [← sin_two_mul, show 2 * (g / 2) = g by ring]; exact sin_le h0
  have h2 := sin_sq_add_cos_sq (g / 2)
  have key : 2 * tan (g / 2) ≤ (1 + tan (g / 2) ^ 2) * g := by
    have e : 1 + tan (g / 2) ^ 2 = 1 / cos (g / 2) ^ 2 := by
      rw [tan_eq_sin_div_cos]; field_simp; linarith
    rw [e, tan_eq_sin_div_cos, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc 2 * (sin (g / 2) / cos (g / 2)) * cos (g / 2) ^ 2
        = 2 * sin (g / 2) * cos (g / 2) := by field_simp
      _ ≤ g := hs
  rw [phi]; linarith

/-- Superadditivity of `φ` for two gaps. -/
theorem phi_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < π) :
    phi a + phi b ≤ phi (a + b) := by
  have hca : 0 < cos (a / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcb : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc : 0 < cos (a / 2 + b / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsa : 0 ≤ sin (a / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsb : 0 ≤ sin (b / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs : 0 ≤ sin (a / 2 + b / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : tan (a / 2) + tan (b / 2) = sin (a / 2 + b / 2) / (cos (a / 2) * cos (b / 2)) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_add]; field_simp
  have key : tan (a / 2) + tan (b / 2) ≤ tan (a / 2 + b / 2) := by
    rw [e, tan_eq_sin_div_cos (a / 2 + b / 2)]
    apply div_le_div_of_nonneg_left hs hc
    rw [cos_add]; nlinarith [mul_nonneg hsa hsb]
  rw [phi, phi, phi, add_div]; linarith

/-- The gaps contribute at most as much as one gap of the same total length. -/
theorem sum_phi_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ g i)
    (h1 : ∑ i ∈ s, g i < π) : ∑ i ∈ s, phi (g i) ≤ phi (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at h1 ⊢
    rw [Finset.sum_insert hi]
    have hg := h0 i (Finset.mem_insert_self i s)
    have hs : 0 ≤ ∑ j ∈ s, g j :=
      Finset.sum_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj)) (by linarith)
    linarith [phi_add hg hs h1]

end ReducedBodyMaxArea
