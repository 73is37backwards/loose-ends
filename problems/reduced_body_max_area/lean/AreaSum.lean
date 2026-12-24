module

public import problems.reduced_body_max_area.lean.Polygon

@[expose] public section

open Real Set MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

/-- Difference of the two support numbers in the directions `± u t`, measured from `o`. -/
noncomputable def dd (K : Set Plane) (o : Plane) (t : ℝ) : ℝ := 2 * supp K o t - 1

/-- Loss of an interval of directions of length `g` with end values `x`, `y`. -/
noncomputable def loss (x y g : ℝ) : ℝ := ((x ^ 2 + y ^ 2) * cos g - 2 * x * y) / sin g

theorem tan_half_eq {g : ℝ} (h0 : 0 < g) (h1 : g < π) : tan (g / 2) = (1 - cos g) / sin g := by
  have hs : 0 < sin (g / 2) := sin_pos' (by linarith) (by linarith)
  have hc : 0 < cos (g / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have e1 : cos g = 1 - 2 * sin (g / 2) ^ 2 := by
    rw [show g = 2 * (g / 2) by ring, cos_two_mul, show 2 * (g / 2) / 2 = g / 2 by ring]
    linarith [sin_sq_add_cos_sq (g / 2)]
  have e2 : sin g = 2 * sin (g / 2) * cos (g / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  rw [tan_eq_sin_div_cos, e1, e2]; field_simp; ring

theorem term_add {x y g : ℝ} (h0 : 0 < g) (h1 : g < π) :
    term x y g + term (1 - x) (1 - y) g =
      1 / 2 * (2 * tan (g / 2) - loss (2 * x - 1) (2 * y - 1) g) := by
  have hs : sin g ≠ 0 := (sin_pos' h0 h1).ne'
  rw [tan_half_eq h0 h1, term, term, loss]; field_simp; ring

theorem supp_opp {K : Set Plane} {t : ℝ} (hU : Unit1 K t) (o : Plane) :
    supp K o (t + π) = 1 - supp K o t := by
  unfold supp Unit1 at *; rw [u_pi, inner_neg_right]; linarith

/-- **Upper bound for the area** by directions of width one, with an arbitrary origin in `K`. -/
theorem area_le {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    {o : Plane} (ho : o ∈ K) {n : ℕ} {θ : ℕ → ℝ} (D : Dirs n θ) (hU : ∀ i, Unit1 K (θ i)) :
    volume K ≤ ENNReal.ofReal (1 / 4 * ∑ j ∈ range n,
      (2 * tan ((θ (j + 1) - θ j) / 2) - loss (dd K o (θ j)) (dd K o (θ (j + 1))) (θ (j + 1) - θ j))) := by
  set F : Plane → ℝ := fun o => 1 / 4 * ∑ j ∈ range n,
      (2 * tan ((θ (j + 1) - θ j) / 2) - loss (dd K o (θ j)) (dd K o (θ (j + 1))) (θ (j + 1) - θ j)) with hF
  have hcont : Continuous F := by
    simp only [hF, dd, loss, supp]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    refine continuous_const.sub (Continuous.div_const ?_ _)
    fun_prop
  have hcl : IsClosed {o | volume K ≤ ENNReal.ofReal (F o)} :=
    isClosed_le continuous_const (ENNReal.continuous_ofReal.comp hcont)
  have hsub : interior K ⊆ {o | volume K ≤ ENNReal.ofReal (F o)} := by
    intro o ho
    refine (polygon_area hK (hint.mono interior_subset) ho D).trans (le_of_eq ?_)
    congr 1
    rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib, hF]
    simp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : θ (n + j) = θ j + π := by rw [add_comm, D.per]
    have e2 : θ (n + j + 1) = θ (j + 1) + π := by rw [← D.per (j + 1)]; congr 1; ring
    rw [e1, e2, supp_opp (hU _), supp_opp (hU _), show θ (j + 1) + π - (θ j + π) = θ (j + 1) - θ j by ring,
      term_add (by linarith [D.lt j]) (D.gap j)]
    simp only [dd]; ring
  have h1 := closure_minimal hsub hcl
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hint] at h1
  exact h1 (subset_closure ho)

end ReducedBody
