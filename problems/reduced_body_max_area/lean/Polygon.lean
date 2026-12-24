module

public import problems.reduced_body_max_area.lean.Area

@[expose] public section

open Real Set MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

/-- A cyclic sequence of directions, symmetric under `t ↦ t + π`. -/
structure Dirs (n : ℕ) (θ : ℕ → ℝ) : Prop where
  pos : 0 < n
  lt : ∀ i, θ i < θ (i + 1)
  gap : ∀ i, θ (i + 1) - θ i < π
  per : ∀ i, θ (i + n) = θ i + π

/-- Support number measured from `o`. -/
noncomputable def supp (K : Set Plane) (o : Plane) (t : ℝ) : ℝ := h K t - ⟪o, u t⟫

/-- Half of this is the contribution of two consecutive support lines to the area. -/
noncomputable def term (x y g : ℝ) : ℝ := (2 * x * y - (x ^ 2 + y ^ 2) * cos g) / sin g

theorem u_frame (z : Plane) (t : ℝ) : z = ⟪z, u t⟫ • u t + ⟪z, u (t + π / 2)⟫ • u (t + π / 2) := by
  have := sin_sq_add_cos_sq t
  rw [inner_u z t, inner_u z (t + π / 2)]
  ext i; fin_cases i <;> simp only [cos_add_pi_div_two, sin_add_pi_div_two, u,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> simp
  · linear_combination (-(z 0)) * this
  · linear_combination (-(z 1)) * this

theorem inner_next (z : Plane) (s t : ℝ) :
    ⟪z, u s⟫ = cos (s - t) * ⟪z, u t⟫ + sin (s - t) * ⟪z, u (t + π / 2)⟫ := by
  simp only [inner_u, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, sin_sub]
  linear_combination (-(z 0 * cos s) - z 1 * sin s) * sin_sq_add_cos_sq t

theorem cross_frame (a b c d t : ℝ) :
    cross (a • u t + b • u (t + π / 2)) (c • u t + d • u (t + π / 2)) = a * d - b * c := by
  simp only [cross, u, cos_add_pi_div_two, sin_add_pi_div_two, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp
  linear_combination (a * d - b * c) * sin_sq_add_cos_sq t

theorem mem_tri {H s t x y m a : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hx : x = m * H)
    (h1 : y ≤ m * t) (h2 : -y ≤ m * s) (hl : 0 ≤ s + t) :
    x • u a + y • u (a + π / 2) ∈ tri (H • u a + (-s) • u (a + π / 2)) (H • u a + t • u (a + π / 2)) := by
  rcases hl.eq_or_lt with hl | hl
  · refine ⟨m, 0, hm0, le_rfl, by linarith, ?_⟩
    have : y = -(m * s) := by nlinarith
    rw [hx, this]; module
  · refine ⟨(m * t - y) / (s + t), (y + m * s) / (s + t), div_nonneg (by linarith) hl.le,
      div_nonneg (by linarith) hl.le, ?_, ?_⟩
    · rw [← add_div, div_le_one hl]; nlinarith
    · have hne := hl.ne'
      have e1 : x = (m * t - y) / (s + t) * H + (y + m * s) / (s + t) * H := by
        rw [hx]; field_simp; ring
      have e2 : y = (m * t - y) / (s + t) * (-s) + (y + m * s) / (s + t) * t := by field_simp; ring
      rw [show x • u a + y • u (a + π / 2) =
        ((m * t - y) / (s + t) * H + (y + m * s) / (s + t) * H) • u a +
        ((m * t - y) / (s + t) * (-s) + (y + m * s) / (s + t) * t) • u (a + π / 2) by
          rw [← e1, ← e2]]
      module

section
variable {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)

theorem supp_pos {o : Plane} (hK : IsCompact K) (ho : o ∈ interior K) (t : ℝ) : 0 < supp K o t := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
  have h1 : o + (r / 2) • u t ∈ K := interior_subset (hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
      Real.norm_of_nonneg (by linarith)]; linarith))
  have h2 := le_h hK h1 t
  rw [inner_add_left, real_inner_smul_left, u_inner, sub_self, cos_zero] at h2
  unfold supp; linarith

theorem supp_two_pi (K : Set Plane) (o : Plane) (t : ℝ) : supp K o (t + 2 * π) = supp K o t := by
  rw [supp, supp, h_two_pi, u_two_pi]

theorem Dirs.two {n : ℕ} {θ : ℕ → ℝ} (D : Dirs n θ) (i : ℕ) : θ (i + 2 * n) = θ i + 2 * π := by
  rw [show i + 2 * n = (i + n) + n by ring, D.per, D.per]; ring

include hK hne in
/-- Area of the circumscribed polygon. -/
theorem polygon_area {o : Plane} (ho : o ∈ interior K) {n : ℕ} {θ : ℕ → ℝ} (D : Dirs n θ) :
    volume K ≤ ENNReal.ofReal (1 / 2 * ∑ j ∈ range (2 * n),
      term (supp K o (θ j)) (supp K o (θ (j + 1))) (θ (j + 1) - θ j)) := by
  set H : ℕ → ℝ := fun i => supp K o (θ i) with hH
  have hHpos : ∀ i, 0 < H i := fun i => supp_pos hK ho _
  have hHper : ∀ i, H (i + 2 * n) = H i := fun i => by simp only [hH]; rw [D.two, supp_two_pi]
  have hsin : ∀ i, 0 < sin (θ (i + 1) - θ i) := fun i =>
    sin_pos' (by linarith [D.lt i]) (D.gap i)
  set t : ℕ → ℝ := fun i => (H (i + 1) - H i * cos (θ (i + 1) - θ i)) / sin (θ (i + 1) - θ i) with ht
  set s : ℕ → ℝ := fun i => (H i - H (i + 1) * cos (θ (i + 1) - θ i)) / sin (θ (i + 1) - θ i) with hs
  have hle : ∀ z ∈ K, ∀ i, ⟪z - o, u (θ i)⟫ ≤ H i := fun z hz i => by
    rw [inner_sub_left]; simp only [hH, supp]; linarith [le_h hK hz (θ i)]
  -- bounds for the second coordinate
  have hcoord : ∀ w : Plane, ∀ m, ∀ i, ⟪w, u (θ (i + 1))⟫ = m * H (i + 1) →
      ⟪w, u (θ i)⟫ ≤ m * H i → ⟪w, u (θ (i + 2))⟫ ≤ m * H (i + 2) →
      ⟪w, u (θ (i + 1) + π / 2)⟫ ≤ m * t (i + 1) ∧ -⟪w, u (θ (i + 1) + π / 2)⟫ ≤ m * s i := by
    intro w m i h1 h2 h3
    constructor
    · have h4 := inner_next w (θ (i + 2)) (θ (i + 1))
      have h5 := hsin (i + 1)
      simp only [ht]
      rw [mul_div_assoc', le_div_iff₀ h5]
      simp only [show i + 1 + 1 = i + 2 from rfl] at *
      rw [h1] at h4; nlinarith
    · have h4 := inner_next w (θ i) (θ (i + 1))
      have h5 := hsin i
      simp only [hs]
      rw [mul_div_assoc', le_div_iff₀ h5]
      rw [h1, ← neg_sub (θ (i + 1)), cos_neg, sin_neg] at h4; nlinarith
  have hl : ∀ i, 0 ≤ s i + t (i + 1) := by
    intro i
    obtain ⟨p, hp, hpe⟩ := exists_h hK hne (θ (i + 1))
    obtain ⟨h1, h2⟩ := hcoord (p - o) 1 i (by
      rw [inner_sub_left, hpe, one_mul]; rfl) (by rw [one_mul]; exact hle p hp i)
      (by rw [one_mul]; exact hle p hp _)
    linarith
  -- the triangles
  set T : ℕ → Set Plane := fun i => tri (H (i + 1) • u (θ (i + 1)) + (-s i) • u (θ (i + 1) + π / 2))
    (H (i + 1) • u (θ (i + 1)) + t (i + 1) • u (θ (i + 1) + π / 2)) with hT
  have hcover : K ⊆ ⋃ i ∈ range (2 * n), (fun z => o + z) '' T i := by
    intro z hz
    set f : ℕ → ℝ := fun j => ⟪z - o, u (θ (j + 1))⟫ / H (j + 1) with hf
    have hfper : Function.Periodic f (2 * n) := by
      intro j
      simp only [hf]
      rw [show j + 2 * n + 1 = (j + 1) + 2 * n by ring, hHper, D.two, u_two_pi]
    obtain ⟨i, hi, hmax⟩ := (range (2 * n)).exists_max_image f
      ⟨0, by have := D.pos; simp; omega⟩
    have hmax' : ∀ j, f j ≤ f i := fun j => by
      rw [← hfper.map_mod_nat j]
      exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ (by have := D.pos; omega)))
    set m := f i with hm
    have hall : ∀ j, ⟪z - o, u (θ j)⟫ ≤ m * H j := by
      intro j
      have h1 := hmax' (j + 2 * n - 1)
      have h2 : j + 2 * n - 1 + 1 = j + 2 * n := by have := D.pos; omega
      simp only [hf, h2] at h1
      rw [hHper, D.two, u_two_pi, div_le_iff₀ (hHpos j)] at h1
      exact h1
    have hx : ⟪z - o, u (θ (i + 1))⟫ = m * H (i + 1) := by
      rw [hm]; simp only [hf]; rw [div_mul_cancel₀ _ (hHpos _).ne']
    have hm1 : m ≤ 1 := by
      rw [hm]; simp only [hf]; rw [div_le_one (hHpos _)]; exact hle z hz _
    have hm0 : 0 ≤ m := by
      have h1 := hall 0; have h2 := hall (0 + n)
      rw [D.per, u_pi, inner_neg_right] at h2
      by_contra hcon; push Not at hcon
      nlinarith [hHpos 0, hHpos (0 + n)]
    obtain ⟨h1, h2⟩ := hcoord (z - o) m i hx (hall i) (hall _)
    simp only [mem_iUnion]
    refine ⟨i, hi, z - o, ?_, by simp⟩
    rw [u_frame (z - o) (θ (i + 1))]
    exact mem_tri hm0 hm1 hx h1 h2 (hl i)
  calc volume K ≤ ∑ i ∈ range (2 * n), volume ((fun z => o + z) '' T i) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ i ∈ range (2 * n), ENNReal.ofReal (1 / 2 * (H (i + 1) * (s i + t (i + 1)))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Set.image_add_left, measure_preimage_add]
        refine (volume_tri_le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [cross_frame, abs_of_nonneg]
        · linarith
        · nlinarith [hHpos (i + 1), hl i]
    _ = ENNReal.ofReal (1 / 2 * ∑ i ∈ range (2 * n), H (i + 1) * (s i + t (i + 1))) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro i _
        have := hHpos (i + 1); have := hl i; positivity
    _ = _ := by
        congr 2
        have hshift : ∑ i ∈ range (2 * n), H (i + 1) * t (i + 1) = ∑ i ∈ range (2 * n), H i * t i := by
          have h1 := Finset.sum_range_succ (fun i => H i * t i) (2 * n)
          have h2 := Finset.sum_range_succ' (fun i => H i * t i) (2 * n)
          have h3 : H (2 * n) * t (2 * n) = H 0 * t 0 := by
            have e1 := hHper 0; have e2 := hHper 1; have e3 := D.two 0; have e4 := D.two 1
            simp only [zero_add] at e1 e3
            rw [add_comm 1 (2 * n)] at e2 e4
            simp only [ht, zero_add]
            rw [e1, e2, e3, e4]; congr 3 <;> ring_nf
          rw [h1, h3] at h2; linarith
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hshift, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hsin i).ne'
        simp only [ht, hs, term]
        field_simp; ring
end
end ReducedBody
