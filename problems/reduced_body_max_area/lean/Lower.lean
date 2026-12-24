module

public import problems.reduced_body_max_area.lean.Hull

@[expose] public section

/-! Reduced bodies of thickness one with area close to `(π + √3) / 6`: the convex hull of a point,
an arc around it, and two further arcs of radius one. -/

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

/-- Parameters: the half angle `r` of the first arc; `T cos r = 1 / 2`, and `2 φ` is the length of
the gaps. -/
structure Par (r T φ : ℝ) : Prop where
  r0 : 0 < r
  r1 : r < π / 6
  hT : T * cos r = 1 / 2
  hφ : φ = arctan T

/-- The second arc, around `(T sin r, -1/2)`. -/
noncomputable def B (r T s : ℝ) : Plane := !₂[T * sin r + cos s, sin s - 1 / 2]

/-- The points spanning the body. -/
noncomputable def EE (r T φ : ℝ) : Set Plane :=
  {0} ∪ (u '' Icc (-r) r ∪ (B r T '' Icc (r + 2 * φ) (π / 2) ∪
    refl '' (B r T '' Icc (r + 2 * φ) (π / 2))))

namespace Par
variable {r T φ : ℝ} (P : Par r T φ)
include P

theorem c0 : √3 / 2 < cos r := by
  rw [← cos_pi_div_six]
  exact cos_lt_cos_of_nonneg_of_le_pi_div_two P.r0.le (by linarith [pi_pos]) P.r1

theorem cpos : 0 < cos r := lt_trans (by positivity) P.c0

theorem s0 : 0 < sin r := sin_pos_of_pos_of_lt_pi P.r0 (by linarith [P.r1, pi_pos])

theorem s1 : sin r < 1 / 2 := by
  rw [← sin_pi_div_six]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [P.r0, pi_pos]) (by linarith [pi_pos]) P.r1

theorem T0 : 1 / 2 ≤ T := by
  have h1 := P.hT; have h2 := cos_le_one r; have h3 := P.cpos
  by_contra hn
  nlinarith

theorem T1 : T < 0.6 := by
  have h1 := P.hT; have h2 := P.c0
  have h3 : (1.7 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  by_contra hn
  nlinarith

theorem φ0 : 0 < φ := by rw [P.hφ]; exact arctan_pos.2 (by linarith [P.T0])

theorem φ1 : φ < π / 4 := by
  rw [P.hφ, ← arctan_one]; exact arctan_strictMono (by linarith [P.T1])

theorem C0 : 0 < cos φ := by rw [P.hφ]; exact cos_arctan_pos T

theorem S : sin φ = T * cos φ := by
  have h := tan_arctan T
  rw [← P.hφ, tan_eq_sin_div_cos, div_eq_iff P.C0.ne'] at h
  exact h

theorem C2 : cos φ ^ 2 * (1 + T ^ 2) = 1 := by
  have h := sin_sq_add_cos_sq φ
  rw [P.S] at h; linarith

theorem c2φ : cos (2 * φ) = cos φ ^ 2 * (1 - T ^ 2) := by
  rw [cos_two_mul']; rw [P.S]; ring

theorem s2φ : sin (2 * φ) = 2 * T * cos φ ^ 2 := by
  rw [sin_two_mul, P.S]; ring

theorem C2lo : 1 / 2 ≤ cos φ ^ 2 := by
  have h1 := P.C2; have h2 := P.T1; have h3 := P.T0
  have : T ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (cos φ)]

/-- The second arc is not empty. -/
theorem ψ : r + 2 * φ < π / 2 := by
  have h0 := pi_pos; have h1 := P.r1; have h2 := P.φ1; have h3 := P.r0; have h4 := P.φ0
  by_contra hn
  have h5 : cos (r + 2 * φ) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn) (by linarith)
  rw [cos_add, P.c2φ, P.s2φ] at h5
  have h6 : cos φ ^ 2 * (cos r * (1 - T ^ 2) - 2 * T * sin r) ≤ 0 := by linarith
  have h7 : cos r * (1 - T ^ 2) - 2 * T * sin r ≤ 0 := by
    by_contra h
    have := mul_pos (pow_pos P.C0 2) (not_le.1 h)
    linarith
  have h8 := P.cpos; have h9 := P.hT; have h10 := P.s1; have h11 := P.s0
  have h12 := sin_sq_add_cos_sq r
  have h13 : cos r * (cos r * (1 - T ^ 2) - 2 * T * sin r) ≤ 0 := by nlinarith
  have e : cos r * (cos r * (1 - T ^ 2) - 2 * T * sin r) =
      cos r ^ 2 - (T * cos r) ^ 2 - 2 * (T * cos r) * sin r := by ring
  rw [e, h9] at h13
  nlinarith

theorem c4φ : cos (4 * φ) < 0 := by
  rw [show 4 * φ = 2 * (2 * φ) by ring, cos_two_mul, P.c2φ]
  have h1 := P.C2; have h2 := P.T0; have h3 := P.T1
  have h4 : 0 ≤ cos φ ^ 2 := sq_nonneg _
  have h5 : cos φ ^ 2 ≤ 4 / 5 := by nlinarith
  have h6 : 0 ≤ 1 - T ^ 2 := by nlinarith
  have h7 : cos φ ^ 2 * (1 - T ^ 2) ≤ 3 / 5 := by nlinarith
  have h8 : 0 ≤ cos φ ^ 2 * (1 - T ^ 2) := by positivity
  nlinarith

theorem inner_B (s t : ℝ) : ⟪B r T s, u t⟫ = T * sin (r - t) + cos (s - t) := by
  rw [inner_u, B, sin_sub, cos_sub]
  simp
  linear_combination sin t * P.hT

/-- Directions of the first arc, upper bound. -/
theorem upB {s t : ℝ} (hs : r + 2 * φ ≤ s) (hs' : s ≤ π / 2) (ht : -r < t) (ht' : t < r) :
    T * sin (r - t) + cos (s - t) < 1 := by
  have h0 := pi_pos; have h1 := P.r1; have h2 := P.φ1; have h3 := P.r0; have h4 := P.φ0
  have a1 : cos (s - t) ≤ cos (2 * φ + (r - t)) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have a2 : 0 ≤ sin (r - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have a3 := cos_le_one (r - t)
  have a4 : 0 < sin (2 * φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a5 : 0 < cos (2 * φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a6 : cos (2 * φ) < 1 := by nlinarith [sin_sq_add_cos_sq (2 * φ)]
  have a7 : T ≤ sin (2 * φ) := by rw [P.s2φ]; nlinarith [P.C2lo, P.T0]
  rw [cos_add] at a1
  have a8 := mul_le_mul_of_nonneg_right a7 a2
  have a9 := mul_le_mul_of_nonneg_left a3 a5.le
  linarith

theorem loB {s t : ℝ} (hs : r + 2 * φ ≤ s) (hs' : s ≤ π / 2) (ht : -r < t) (ht' : t < r) :
    0 < T * sin (r - t) + cos (s - t) := by
  have h0 := pi_pos; have h1 := P.r1; have h3 := P.r0; have h4 := P.φ0
  have a1 : cos (π / 2 - t) ≤ cos (s - t) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cos_pi_div_two_sub] at a1
  have a2 : 0 < sin (r + t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a3 : 0 < T * sin (r + t) := mul_pos (by linarith [P.T0]) a2
  have e : T * sin (r - t) + sin t = T * sin (r + t) := by
    rw [sin_add, sin_sub]; linear_combination (-2 * sin t) * P.hT
  linarith

omit P in
theorem mem_cases {e : Plane} (he : e ∈ EE r T φ) : e = 0 ∨ (∃ s ∈ Icc (-r) r, e = u s) ∨
    (∃ s ∈ Icc (r + 2 * φ) (π / 2), e = B r T s) ∨
    (∃ s ∈ Icc (r + 2 * φ) (π / 2), e = refl (B r T s)) := by
  rcases he with h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩))

omit P in
theorem mem0 : (0 : Plane) ∈ EE r T φ := Or.inl rfl
omit P in
theorem memu {s : ℝ} (h1 : -r ≤ s) (h2 : s ≤ r) : u s ∈ EE r T φ := Or.inr (Or.inl ⟨s, ⟨h1, h2⟩, rfl⟩)
omit P in
theorem memB {s : ℝ} (h1 : r + 2 * φ ≤ s) (h2 : s ≤ π / 2) : B r T s ∈ EE r T φ :=
  Or.inr (Or.inr (Or.inl ⟨s, ⟨h1, h2⟩, rfl⟩))

omit P in
theorem mem_refl {e : Plane} (he : e ∈ EE r T φ) : refl e ∈ EE r T φ := by
  rcases mem_cases he with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [map_zero]; exact mem0
  · have : refl (u s) = u (-s) := by ext i; fin_cases i <;> simp [u]
    rw [this]; exact memu (by linarith [hs.2]) (by linarith [hs.1])
  · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨s, hs, rfl⟩, rfl⟩))
  · rw [refl_refl]; exact memB hs.1 hs.2

/-- The centre of the second arc. -/
theorem inner_Q (t : ℝ) : ⟪refl (B r T (π / 2)), u t⟫ = T * sin (r - t) := by
  rw [refl_inner, P.inner_B, sub_neg_eq_add, sub_neg_eq_add, add_comm (π / 2), cos_add_pi_div_two,
    sin_add, sin_sub]
  linear_combination (2 * sin t) * P.hT

theorem memQ : refl (B r T (π / 2)) ∈ EE r T φ := mem_refl (memB P.ψ.le le_rfl)

/-- Directions of the first arc. -/
theorem first {t : ℝ} (ht : -r < t) (ht' : t < r) {e : Plane} (he : e ∈ EE r T φ) :
    (e ≠ 0 → 0 < ⟪e, u t⟫) ∧ (e ≠ u t → ⟪e, u t⟫ < 1) := by
  have h0 := pi_pos; have h1 := P.r1
  rcases mem_cases he with rfl | ⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨s, ⟨hs, hs'⟩, rfl⟩
  · simp
  · rw [u_inner]
    refine ⟨fun _ => cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, fun hne => ?_⟩
    refine lt_of_le_of_ne (cos_le_one _) fun h => hne ?_
    rw [cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at h
    rw [show s = t by linarith]
  · rw [P.inner_B]
    exact ⟨fun _ => P.loB hs hs' ht ht', fun _ => P.upB hs hs' ht ht'⟩
  · rw [refl_inner, P.inner_B]
    exact ⟨fun _ => P.loB hs hs' (by linarith) (by linarith),
      fun _ => P.upB hs hs' (by linarith) (by linarith)⟩

/-- Directions of the second arc, lower bound. -/
theorem second_lo {t : ℝ} (ht : r + 2 * φ ≤ t) (ht' : t ≤ π / 2) {e : Plane} (he : e ∈ EE r T φ) :
    T * sin (r - t) ≤ ⟪e, u t⟫ := by
  have h0 := pi_pos; have h1 := P.r1; have h2 := P.φ1; have h3 := P.r0; have h4 := P.φ0
  have hT := P.T0
  have a1 : sin (2 * φ) ≤ sin (t - r) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have a2 : sin (r - t) = -sin (t - r) := by rw [← sin_neg]; ring_nf
  have a3 : 0 < sin (2 * φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases mem_cases he with rfl | ⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨s, ⟨hs, hs'⟩, rfl⟩
  · rw [inner_zero_left, a2]; nlinarith
  · rw [u_inner, a2]
    have b1 : cos (r + π / 2) ≤ cos (s - t) := by
      rw [← cos_neg (s - t)]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_add_pi_div_two] at b1
    have b2 : sin r ≤ T * sin (2 * φ) := by
      rw [P.s2φ]
      have c1 := P.C2; have c2 := P.hT; have c3 := P.s0; have c4 := P.s1
      have c5 := sin_sq_add_cos_sq r
      have c6 : 0 < 1 + T ^ 2 := by positivity
      have c7 : sin r * (1 + T ^ 2) ≤ 2 * T ^ 2 := by
        have d1 : 0 < cos r ^ 2 := pow_pos P.cpos 2
        have d2 : T ^ 2 * cos r ^ 2 = 1 / 4 := by rw [← mul_pow, c2]; norm_num
        by_contra hn
        have d3 := mul_lt_mul_of_pos_right (not_le.1 hn) d1
        have d4 : sin r * (1 + T ^ 2) * cos r ^ 2 = sin r * (cos r ^ 2 + 1 / 4) := by
          linear_combination sin r * d2
        have d5 : 2 * T ^ 2 * cos r ^ 2 = 1 / 2 := by linarith
        rw [d4, d5, show cos r ^ 2 = 1 - sin r ^ 2 by linarith] at d3
        generalize sin r = σ at *
        nlinarith [mul_pos (by linarith : 0 < 1 - 2 * σ) (by nlinarith : 0 < 2 - σ - 2 * σ ^ 2)]
      have c8 : T * (2 * T * cos φ ^ 2) * (1 + T ^ 2) = 2 * T ^ 2 := by
        linear_combination (2 * T ^ 2) * c1
      refine le_of_mul_le_mul_right ?_ c6
      rw [c8]; exact c7
    have b3 : T * sin (2 * φ) ≤ T * sin (t - r) := by gcongr
    linarith
  · rw [P.inner_B]
    have : 0 ≤ cos (s - t) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  · rw [refl_inner, P.inner_B, sub_neg_eq_add, sub_neg_eq_add]
    have b1 : cos (t + π / 2) ≤ cos (s + t) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_add_pi_div_two] at b1
    have e : T * sin (r + t) = T * sin (r - t) + sin t := by
      rw [sin_add, sin_sub]; linear_combination (2 * sin t) * P.hT
    linarith

/-- Directions of the second arc, upper bound. -/
theorem second_up {t : ℝ} (ht : r + 2 * φ < t) (ht' : t < π / 2) {e : Plane} (he : e ∈ EE r T φ)
    (hne : e ≠ B r T t) : ⟪e, u t⟫ < T * sin (r - t) + 1 := by
  have h0 := pi_pos; have h1 := P.r1; have h2 := P.φ1; have h3 := P.r0; have h4 := P.φ0
  have hT := P.T0; have hT' := P.T1
  have a2 : sin (r - t) = -sin (t - r) := by rw [← sin_neg]; ring_nf
  have a3 : 0 < sin (t - r) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a4 := sin_le_one (t - r)
  rcases mem_cases he with rfl | ⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨s, ⟨hs, hs'⟩, rfl⟩
  · rw [inner_zero_left, a2]; nlinarith
  · rw [u_inner, a2]
    have b1 : cos (s - t) ≤ cos (t - r) := by
      rw [← cos_neg (s - t)]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have b2 : cos (t - r - φ) < cos φ :=
      cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_sub, P.S] at b2
    have b3 : cos (t - r) + T * sin (t - r) < 1 := by
      refine lt_of_mul_lt_mul_right (a := cos φ) ?_ P.C0.le
      linarith
    linarith
  · rw [P.inner_B]
    have : cos (s - t) < 1 := by
      refine lt_of_le_of_ne (cos_le_one _) fun h => hne ?_
      rw [cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at h
      rw [show s = t by linarith]
    linarith
  · rw [refl_inner, P.inner_B, sub_neg_eq_add, sub_neg_eq_add]
    have b1 : cos (s + t) ≤ cos (4 * φ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have e : T * sin (r + t) = T * sin (r - t) + sin t := by
      rw [sin_add, sin_sub]; linear_combination (2 * sin t) * P.hT
    linarith [P.c4φ, sin_le_one t]

theorem good_u {t : ℝ} (ht : -r < t) (ht' : t < r) : Good (EE r T φ) (u t) := by
  have e : ⟪u t, u t⟫ = 1 := by rw [u_inner, sub_self, cos_zero]
  refine ⟨memu ht.le ht'.le, t, fun e' he hne => ?_, 0, mem0, fun e' he => ?_, ?_⟩
  · rw [e]; exact (P.first ht ht' he).2 hne
  · rw [inner_zero_left]
    by_cases h : e' = 0
    · rw [h, inner_zero_left]
    · exact ((P.first ht ht' he).1 h).le
  · rw [e, inner_zero_left, sub_zero]

theorem good_0 : Good (EE r T φ) 0 := by
  have h0 := P.r0
  refine ⟨mem0, 0 + π, fun e he hne => ?_, u 0, memu (by linarith) h0.le, fun e he => ?_, ?_⟩
  · rw [u_pi, inner_neg_right, inner_neg_right, inner_zero_left]
    linarith [(P.first (by linarith) h0 he).1 hne]
  · rw [u_pi, inner_neg_right, inner_neg_right, u_inner, sub_self, cos_zero]
    by_cases h : e = u 0
    · rw [h, u_inner, sub_self, cos_zero]
    · linarith [(P.first (by linarith) h0 he).2 h]
  · rw [u_pi, inner_neg_right, inner_neg_right, inner_zero_left, u_inner, sub_self, cos_zero]; norm_num

theorem good_B {t : ℝ} (ht : r + 2 * φ < t) (ht' : t < π / 2) : Good (EE r T φ) (B r T t) := by
  have e : ⟪B r T t, u t⟫ = T * sin (r - t) + 1 := by rw [P.inner_B, sub_self, cos_zero]
  refine ⟨memB ht.le ht'.le, t, fun e' he hne => ?_, _, P.memQ, fun e' he => ?_, ?_⟩
  · rw [e]; exact P.second_up ht ht' he hne
  · rw [P.inner_Q]; exact P.second_lo ht.le ht'.le he
  · rw [e, P.inner_Q]; ring

omit P in
theorem good_refl {p : Plane} (h : Good (EE r T φ) p) : Good (EE r T φ) (refl p) := by
  obtain ⟨h1, t, h2, q, h3, h4, h5⟩ := h
  have e : ∀ x, ⟪refl x, u (-t)⟫ = ⟪x, u t⟫ := fun x => by rw [refl_inner, neg_neg]
  have e' : ∀ x, ⟪x, u (-t)⟫ = ⟪refl x, u t⟫ := fun x => by rw [refl_inner]
  refine ⟨mem_refl h1, -t, fun x hx hne => ?_, refl q, mem_refl h3, fun x hx => ?_, ?_⟩
  · rw [e, e']
    exact h2 _ (mem_refl hx) fun h => hne (by rw [← h, refl_refl])
  · rw [e, e']; exact h4 _ (mem_refl hx)
  · rw [e, e]; exact h5

omit P in
theorem continuous_B : Continuous (B r T) := by
  unfold B; fun_prop

theorem dense : EE r T φ ⊆ closure {p | Good (EE r T φ) p} := by
  have key : ∀ {f : ℝ → Plane} {a b s : ℝ}, Continuous f → a < b →
      (∀ t ∈ Ioo a b, Good (EE r T φ) (f t)) → s ∈ Icc a b → f s ∈ closure {p | Good (EE r T φ) p} := by
    intro f a b s hf hab h hs
    rw [← closure_Ioo hab.ne] at hs
    exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact h t ht) (image_closure_subset_closure_image hf ⟨s, hs, rfl⟩)
  intro e he
  rcases mem_cases he with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact subset_closure P.good_0
  · exact key continuous_u (by linarith [P.r0]) (fun t ht => P.good_u ht.1 ht.2) hs
  · exact key continuous_B P.ψ (fun t ht => P.good_B ht.1 ht.2) hs
  · exact key (f := fun s => refl (B r T s)) (continuous_refl.comp continuous_B) P.ψ
      (fun t ht => good_refl (P.good_B ht.1 ht.2)) hs

omit P in
theorem compact : IsCompact (EE r T φ) :=
  isCompact_singleton.union ((isCompact_Icc.image continuous_u).union
    ((isCompact_Icc.image continuous_B).union ((isCompact_Icc.image continuous_B).image continuous_refl)))

/-- All widths are at least one. -/
theorem wide (t : ℝ) : ∃ p ∈ EE r T φ, ∃ q ∈ EE r T φ, 1 ≤ ⟪p, u t⟫ - ⟪q, u t⟫ := by
  have h0 := pi_pos; have h1 := P.r1; have h2 := P.φ1; have h3 := P.r0; have h4 := P.φ0
  set W : ℝ → Prop := fun t => ∃ p ∈ EE r T φ, ∃ q ∈ EE r T φ, 1 ≤ ⟪p, u t⟫ - ⟪q, u t⟫ with hW
  have w1 : ∀ t, W t → W (t + π) := by
    rintro t ⟨p, hp, q, hq, h⟩
    exact ⟨q, hq, p, hp, by rw [u_pi, inner_neg_right, inner_neg_right]; linarith⟩
  have w2 : ∀ t, W (t + π) → W t := by
    rintro t ⟨p, hp, q, hq, h⟩
    exact ⟨q, hq, p, hp, by rw [u_pi, inner_neg_right, inner_neg_right] at h; linarith⟩
  have w3 : ∀ t, W (-t) → W t := by
    rintro t ⟨p, hp, q, hq, h⟩
    exact ⟨_, mem_refl hp, _, mem_refl hq, by rw [refl_inner, refl_inner]; exact h⟩
  have w4 : ∀ t, 0 ≤ t → t ≤ π / 2 → W t := by
    intro t a1 a2
    rcases le_total t r with h | h
    · exact ⟨_, memu (by linarith) h, 0, mem0, by
        rw [u_inner, sub_self, cos_zero, inner_zero_left]; norm_num⟩
    rcases le_total t (r + 2 * φ) with h' | h'
    · refine ⟨_, memu (by linarith) le_rfl, _, P.memQ, ?_⟩
      rw [u_inner, P.inner_Q]
      have b2 : cos φ ≤ cos (φ - (t - r)) := by
        rw [← cos_abs (φ - (t - r))]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [cos_sub, P.S] at b2
      have e1 : cos (r - t) = cos (t - r) := by rw [← cos_neg]; ring_nf
      have e2 : sin (r - t) = -sin (t - r) := by rw [← sin_neg]; ring_nf
      rw [e1, e2]
      refine le_of_mul_le_mul_left ?_ P.C0
      linarith
    · refine ⟨_, memB h' a2, _, P.memQ, ?_⟩
      rw [P.inner_B, P.inner_Q, sub_self, cos_zero]; linarith
  have w5 : Function.Periodic W π := fun t => propext ⟨w2 t, w1 t⟩
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := existsUnique_add_zsmul_mem_Ico h0 t (-(π / 2))
  have e : W (t + n • π) = W t := w5.zsmul n t
  show W t
  rw [← e]
  rcases le_total 0 (t + n • π) with h | h
  · exact w4 _ h (by linarith)
  · exact w3 _ (w4 _ (by linarith) (by linarith))

theorem volume_ge : ENNReal.ofReal (r + (cos r / 2 - T * sin r ^ 2)) ≤
    volume (convexHull ℝ (EE r T φ)) := by
  have h0 := pi_pos; have h1 := P.r1; have h3 := P.r0
  have hc := P.cpos; have hs := P.s0; have hT := P.T0; have hT' := P.hT
  set K := convexHull ℝ (EE r T φ) with hK
  have hKc : Convex ℝ K := convex_convexHull ℝ _
  have hE : EE r T φ ⊆ K := subset_convexHull ℝ _
  set p := B r T (π / 2) with hp
  have p0 : p 0 = T * sin r := by simp [hp, B]
  have p1 : p 1 = 1 / 2 := by simp [hp, B]; norm_num
  have u0 : u r 0 = cos r := by simp [u]
  have u1 : u r 1 = sin r := by simp [u]
  have sK : sector r ⊆ K := by
    rintro _ ⟨ρ, hρ, θ, hθ, rfl⟩
    exact hKc.smul_mem_of_zero_mem (hE mem0) (hE (memu hθ.1.le hθ.2.le)) ⟨hρ.1.le, hρ.2.le⟩
  have tK : ∀ {x y : Plane}, x ∈ K → y ∈ K → tri x y ⊆ K := by
    rintro x y hx hy _ ⟨a, b, ha, hb, hab, rfl⟩
    have := hKc.sum_mem (t := Finset.univ) (w := ![a, b, 1 - a - b]) (z := ![x, y, 0])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
      (by intro i _; fin_cases i <;> simp [hx, hy, hE mem0])
    simpa [Fin.sum_univ_three] using this
  set A := tri (u r) p with hA
  set A' := tri (refl (u r)) (refl p) with hA'
  have hcr : cross (u r) p = cos r / 2 - T * sin r ^ 2 := by rw [cross, p0, p1, u0, u1]; ring
  have hcr' : cross (refl (u r)) (refl p) = -(cos r / 2 - T * sin r ^ 2) := by
    rw [cross, refl_zero, refl_one, refl_zero, refl_one, p0, p1, u0, u1]; ring
  have hpos : 0 ≤ cos r / 2 - T * sin r ^ 2 := by
    have := P.s1; have := P.T1; have := P.c0
    have : (1.7 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
    nlinarith
  have tm : ∀ x y : Plane, MeasurableSet (tri x y) := by
    intro x y
    have : IsCompact (tri x y) := by
      have e : tri x y = (fun q : ℝ × ℝ => q.1 • x + q.2 • y) ''
          ((Icc 0 1 ×ˢ Icc 0 1) ∩ {q : ℝ × ℝ | q.1 + q.2 ≤ 1}) := by
        ext z; constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          exact ⟨(a, b), ⟨⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩, hab⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
          exact ⟨a, b, h1.1, h2.1, h3, rfl⟩
      rw [e]
      exact ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le (by fun_prop) continuous_const)).image (by fun_prop)
    exact this.measurableSet
  have d1 : volume (A ∪ A') = volume A + volume A' := by
    refine measure_union₀ (tm _ _).nullMeasurableSet ?_
    have : A ∩ A' ⊆ {0} := by
      rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', e⟩⟩
      have e1 := congrArg (fun v : Plane => v 1) e
      simp [p1, u1] at e1
      have : a = 0 := by nlinarith
      have : b = 0 := by nlinarith
      subst_vars; simp
    exact measure_mono_null this (measure_singleton _)
  have d2 : Disjoint (sector r) (A ∪ A') := by
    rw [Set.disjoint_left]
    rintro z ⟨ρ, hρ, θ, hθ, rfl⟩ h
    have q1 : 0 < sin (r - θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    have q2 : 0 < sin (r + θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [sin_sub] at q1; rw [sin_add] at q2
    have q3 := mul_pos hρ.1 q1; have q4 := mul_pos hρ.1 q2
    have q5 : 0 ≤ cos r * (cos r / 2 - T * sin r ^ 2) := mul_nonneg hc.le hpos
    rcases h with ⟨a, b, ha, hb, -, e⟩ | ⟨a, b, ha, hb, -, e⟩
    · have e1 := congrArg (fun v : Plane => v 0) e
      have e2 := congrArg (fun v : Plane => v 1) e
      simp [p0, p1, u0, u1] at e1 e2
      simp [u] at e1 e2
      have : ρ * (sin r * cos θ - cos r * sin θ) = -(b * (cos r / 2 - T * sin r ^ 2)) := by
        linear_combination sin r * e1 - cos r * e2
      nlinarith [mul_nonneg hb hpos]
    · have e1 := congrArg (fun v : Plane => v 0) e
      have e2 := congrArg (fun v : Plane => v 1) e
      simp [p0, p1, u0, u1] at e1 e2
      simp [u] at e1 e2
      have : ρ * (sin r * cos θ + cos r * sin θ) = -(b * (cos r / 2 - T * sin r ^ 2)) := by
        linear_combination sin r * e1 + cos r * e2
      nlinarith [mul_nonneg hb hpos]
  have hsub : sector r ∪ (A ∪ A') ⊆ K := union_subset sK (union_subset
    (tK (hE (memu (by linarith) le_rfl)) (hE (memB P.ψ.le le_rfl)))
    (tK (hE (mem_refl (memu (by linarith) le_rfl))) (hE P.memQ)))
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_union d2 ((tm _ _).union (tm _ _)), d1]
  have v1 := volume_sector_ge (r := r) (by linarith)
  have v2 := volume_tri_ge (u r) p
  have v3 := volume_tri_ge (refl (u r)) (refl p)
  rw [hcr, abs_of_nonneg hpos] at v2
  rw [hcr', abs_neg, abs_of_nonneg hpos] at v3
  refine le_trans (le_of_eq ?_) (add_le_add v1 (add_le_add v2 v3))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add h3.le (by positivity)]
  congr 1; ring

theorem reduced : IsReduced (convexHull ℝ (EE r T φ)) ∧ thickness (convexHull ℝ (EE r T φ)) = 1 := by
  refine reduced_hull compact ?_ P.wide P.dense
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have hc : Convex ℝ (convexHull ℝ (EE r T φ)) := convex_convexHull ℝ _
  have h1 : volume (convexHull ℝ (EE r T φ)) = 0 := by
    refine measure_mono_null ?_ (hc.addHaar_frontier volume)
    rw [frontier, hn, sdiff_empty]; exact subset_closure
  have h2 := P.volume_ge
  rw [h1, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
  have := P.s1; have := P.T1; have := P.c0; have := P.s0; have := P.r0; have := P.T0
  have : (1.7 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  nlinarith

end Par

/-- **The constant is optimal.** -/
theorem exists_reduced {ε : ℝ} (hε : 0 < ε) : ∃ K : Set Plane, IsReduced K ∧ thickness K = 1 ∧
    ENNReal.ofReal ((π + √3) / 6 - ε) ≤ volume K := by
  have h0 := pi_pos
  have hc : cos (π / 6) ≠ 0 := by rw [cos_pi_div_six]; positivity
  have hf : ContinuousAt (fun r : ℝ => r + (cos r / 2 - 1 / 2 / cos r * sin r ^ 2)) (π / 6) := by
    have : ContinuousAt (fun r : ℝ => 1 / 2 / cos r) (π / 6) :=
      continuousAt_const.div continuous_cos.continuousAt hc
    fun_prop
  have hv : π / 6 + (cos (π / 6) / 2 - 1 / 2 / cos (π / 6) * sin (π / 6) ^ 2) = (π + √3) / 6 := by
    have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    rw [cos_pi_div_six, sin_pi_div_six]; field_simp; nlinarith
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf ε hε
  set r := π / 6 - min (δ / 2) (π / 12) with hr
  have m1 : 0 < min (δ / 2) (π / 12) := by positivity
  have m2 := min_le_left (δ / 2) (π / 12)
  have m3 := min_le_right (δ / 2) (π / 12)
  have hcr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have P : Par r (1 / 2 / cos r) (arctan (1 / 2 / cos r)) :=
    ⟨by linarith, by linarith, by field_simp, rfl⟩
  refine ⟨_, P.reduced.1, P.reduced.2, (ENNReal.ofReal_le_ofReal ?_).trans P.volume_ge⟩
  have h1 := h (x := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [hv, Real.dist_eq, abs_lt] at h1
  linarith [h1.1]

end ReducedBody
