module
public import problems.kpz_busemann_petty_ovr.lean.Basic

@[expose] public section

open scoped ENNReal InnerProductSpace BigOperators
open Set MeasureTheory

namespace KPZ

noncomputable def lowBump {n : ℕ} (a : E n) (x : E n) : ℝ :=
  clamp ((n : ℝ) * (1 - dist x a))

theorem lowBump_continuous {n : ℕ} (a : E n) : Continuous (lowBump a) := by
  unfold lowBump
  exact continuous_clamp.comp (by fun_prop)

theorem lowBump_nonneg {n : ℕ} (a x : E n) : 0 ≤ lowBump a x :=
  clamp_nonneg _

theorem lowBump_le_one {n : ℕ} (a x : E n) : lowBump a x ≤ 1 :=
  clamp_le_one _

theorem lowBump_zero {n : ℕ} {a x : E n} (h : 1 ≤ dist x a) :
    lowBump a x = 0 := by
  apply clamp_zero
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem lowBump_one {n : ℕ} (hn : 0 < n) {a x : E n}
    (h : dist x a ≤ 1 - 1 / (n : ℝ)) : lowBump a x = 1 := by
  apply clamp_one
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    1 = (n : ℝ) * (1 / (n : ℝ)) := by field_simp
    _ ≤ (n : ℝ) * (1 - dist x a) := mul_le_mul_of_nonneg_left (by linarith) hn'.le

noncomputable def lowCenter {n : ℕ} (i : Fin n) (a : ℝ) : E n :=
  EuclideanSpace.single i a

theorem lowCenter_norm {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖lowCenter i a‖ = |a| := by
  simp [lowCenter]

theorem lowCenter_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    lowCenter i a j = (if j = i then a else 0) := by
  simp [lowCenter, PiLp.single_apply, eq_comm]

theorem lowCoord_le_norm {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem lowBump_cube_zero {n : ℕ} (i : Fin n) (a : ℝ) (ha : |a| = 2)
    {x : E n} (hx : x ∈ cube n 1) : lowBump (lowCenter i a) x = 0 := by
  apply lowBump_zero
  rw [dist_eq_norm]
  have h := lowCoord_le_norm (x - lowCenter i a) i
  have h' : |a| ≤ |x i| + |x i - a| := by
    calc
      |a| = |x i + -(x i - a)| := by congr 1; ring
      _ ≤ |x i| + |-(x i - a)| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hc : |x i| ≤ 1 := hx i
  simp [lowCenter_apply] at h
  linarith

theorem lowBump_outside_zero {n : ℕ} (i : Fin n) (a : ℝ) (ha : |a| = 2)
    {x : E n} (hx : x ∉ ball n 3) : lowBump (lowCenter i a) x = 0 := by
  apply lowBump_zero
  rw [dist_eq_norm]
  have h : ‖x‖ ≤ ‖x - lowCenter i a‖ + 2 := by
    calc
      ‖x‖ = ‖(x - lowCenter i a) + lowCenter i a‖ := by rw [sub_add_cancel]
      _ ≤ _ := by simpa [lowCenter_norm, ha] using norm_add_le (x - lowCenter i a) (lowCenter i a)
  have hn : 3 < ‖x‖ := by simpa [ball, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  linarith

theorem lowDist_sq {n : ℕ} (x : E n) (i : Fin n) (a : ℝ) :
    dist x (lowCenter i a)^2 = ‖x‖^2 - 2*a*x i + a^2 := by
  rw [dist_eq_norm, norm_sub_sq_real, lowCenter_norm, sq_abs]
  simp [lowCenter, EuclideanSpace.inner_single_right]
  ring

noncomputable def lowPair {n : ℕ} (i : Fin n) (x : E n) : ℝ :=
  lowBump (lowCenter i 2) x + lowBump (lowCenter i (-2)) x

theorem lowPair_unconditional {n : ℕ} (i : Fin n) : Unconditional (lowPair i) := by
  intro x y heq
  have hn : ‖x‖^2 = ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sq_abs, heq j, sq_abs]
  have hi : x i = y i ∨ x i = -(y i) := (abs_eq_abs.mp (heq i))
  have hd (a b : ℝ) (hs : a^2 = b^2) (hp : a*x i = b*y i) :
      dist x (lowCenter i a) = dist y (lowCenter i b) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [lowDist_sq, lowDist_sq, hn, hs]
    linarith
  rcases hi with hi | hi
  · have hpos := hd 2 2 rfl (by rw [hi])
    have hneg := hd (-2) (-2) rfl (by rw [hi])
    simp [lowPair, lowBump, hpos, hneg]
  · have hpos := hd 2 (-2) (by norm_num) (by rw [hi]; ring)
    have hneg := hd (-2) 2 (by norm_num) (by rw [hi]; ring)
    simp [lowPair, lowBump, hpos, hneg, add_comm]

/-- Every hyperplane contains a translated small disk inside each good bump's plateau. -/
theorem low_disk {n : ℕ} (hn : 40 ≤ n) (u : E n) (hu : ‖u‖ = 1)
    (i : Fin n) (a : ℝ) (ha : |a| = 2) (hi : (u i)^2 ≤ 2/(n : ℝ)) :
    ∃ z : plane u, ∀ x : plane u,
      dist x z ≤ 1 - 10/(n : ℝ) →
      lowBump (lowCenter i a) (x : E n) = 1 := by
  let c : E n := lowCenter i a
  let t : ℝ := a * u i
  have hinner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hc : ⟪u, c⟫_ℝ = t := by simp [c, t, lowCenter, EuclideanSpace.inner_single_right]
  let z : plane u := ⟨c - t • u, by
    rw [plane, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_right, real_inner_smul_right, hc, hinner]; ring⟩
  refine ⟨z, ?_⟩
  intro x hx
  apply lowBump_one (by omega)
  have hxz : ⟪(x : E n) - (z : E n), u⟫_ℝ = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    exact (plane u).sub_mem x.property z.property
  have he : (x : E n) - c = ((x : E n) - (z : E n)) + (-t) • u := by
    dsimp [z]
    module
  have ht : t^2 ≤ 8/(n : ℝ) := by
    have ha' : a^2 = 4 := by rw [← sq_abs, ha]; norm_num
    dsimp [t]
    rw [mul_pow, ha']
    calc
      _ ≤ 4 * (2/(n : ℝ)) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = _ := by ring
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hr : 0 ≤ 1-10/(n : ℝ) := by rw [sub_nonneg]; apply (div_le_iff₀ hp).mpr; linarith
  have hr2 : 0 ≤ 1-1/(n : ℝ) := by rw [sub_nonneg]; apply (div_le_iff₀ hp).mpr; linarith
  have hx' : ‖(x : E n) - (z : E n)‖ ≤ 1-10/(n : ℝ) := by
    exact hx
  have hpyt := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (x := ((x : E n) - (z : E n))) (y := (-t) • u)
    (by rw [real_inner_smul_right, hxz, mul_zero])
  simp only [← pow_two] at hpyt
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr2, he, hpyt,
    norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
  have hx2 := (sq_le_sq₀ (norm_nonneg _) hr).mpr hx'
  have hrad : (1-10/(n : ℝ))^2 + 8/(n : ℝ) ≤ (1-1/(n : ℝ))^2 := by
    field_simp
    nlinarith
  linarith

/-- At least half the coordinates have squared absolute value at most twice the mean. -/
theorem low_good_card {n : ℕ} (hn : 0<n) (u : E n) (hu : ‖u‖ = 1) :
    (n : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin n => (u i)^2 ≤ 2/(n : ℝ)).card : ℝ) := by
  classical
  let g : Finset (Fin n) := Finset.univ.filter fun i => (u i)^2 ≤ 2/(n : ℝ)
  let b : Finset (Fin n) := Finset.univ.filter fun i => ¬ (u i)^2 ≤ 2/(n : ℝ)
  have hb : (b.card : ℝ) * (2/(n : ℝ)) ≤ ∑ i ∈ b, (u i)^2 := by
    simpa using Finset.sum_le_sum (s := b) (f := fun _ => 2/(n : ℝ))
      (g := fun i => (u i)^2) (fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)
  have hsum : ∑ i ∈ b, (u i)^2 ≤ 1 := by
    calc
      _ ≤ ∑ i : Fin n, (u i)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
      _ = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu]; norm_num
  have hcard : g.card + b.card = n := by
    dsimp [g, b]
    simpa using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => (u i)^2 ≤ 2/(n : ℝ)))
  have hb' : (b.card : ℝ)*2 ≤ n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have e : (b.card : ℝ) * (2/(n : ℝ)) = ((b.card : ℝ) * 2)/(n : ℝ) := by ring
    rw [e] at hb
    simpa using (div_le_iff₀ hn').mp (hb.trans hsum)
  have hcard' : (g.card : ℝ) + (b.card : ℝ) = n := by exact_mod_cast hcard
  dsimp [g] at hcard' ⊢
  linarith

end KPZ
