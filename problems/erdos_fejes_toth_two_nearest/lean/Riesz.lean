module
public import problems.erdos_fejes_toth_two_nearest.lean.Extrema
public import problems.erdos_fejes_toth_two_nearest.lean.Boundary
@[expose] public section

namespace EFTNearest
open scoped BigOperators Topology
open Filter Set

/-- Directed two-nearest-neighbour Riesz energy; each of the two arcs is counted. -/
noncomputable def rieszEnergy {n : ℕ} {p : Fin n → Point} (d : NearestData p) (s : ℝ) : ℝ :=
  ∑ i, ((d.a i) ^ (-s) + (d.b i) ^ (-s))

private theorem convexOn_rpow_negative {q : ℝ} (hq : q < 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ q) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi _)
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [Real.deriv_rpow_const' q]
    exact ((Real.hasDerivAt_rpow_const (p := q-1) (Or.inl (ne_of_gt hx))).const_mul q).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_rpow_const' q]
    have h := ((Real.hasDerivAt_rpow_const (p := q-1) (Or.inl (ne_of_gt hx))).const_mul q).deriv
    rw [h]
    rw [← mul_assoc]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq.le (by linarith : q-1 ≤ 0)) (Real.rpow_nonneg hx.le _)

private noncomputable def twoDistances {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (i : Fin n × Bool) : ℝ := if i.2 then d.a i.1 else d.b i.1

private theorem twoDistances_pos {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (i : Fin n × Bool) : 0 < twoDistances d i := by
  unfold twoDistances
  split
  · exact d.a_pos _
  · exact (d.a_pos _).trans_le (d.a_le_b _)

private theorem sum_twoDistances {n : ℕ} {p : Fin n → Point} (d : NearestData p) :
    ∑ i : Fin n × Bool, twoDistances d i = 2 * nearestSum d := by
  rw [Fintype.sum_prod_type, nearestSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [twoDistances]
  ring

private theorem sum_twoDistances_rpow {n : ℕ} {p : Fin n → Point} (d : NearestData p) (s : ℝ) :
    (∑ i : Fin n × Bool, (twoDistances d i) ^ (-s)) = rieszEnergy d s := by
  rw [Fintype.sum_prod_type, rieszEnergy]
  apply Finset.sum_congr rfl
  intro i _
  simp [twoDistances]

private theorem mean_sum_twoDistances {n : ℕ} {p : Fin n → Point} (d : NearestData p) :
    (∑ i : Fin n × Bool, (1 / (2 * (n : ℝ))) • twoDistances d i) = nearestSum d / n := by
  simp only [smul_eq_mul, ← Finset.mul_sum, sum_twoDistances]
  ring

private theorem mean_sum_rpow {n : ℕ} {p : Fin n → Point} (d : NearestData p) (s : ℝ) :
    (∑ i : Fin n × Bool, (1 / (2 * (n : ℝ))) • ((twoDistances d i) ^ (-s))) =
      rieszEnergy d s / (2*n) := by
  simp only [smul_eq_mul, ← Finset.mul_sum, sum_twoDistances_rpow]
  ring

private theorem weights_sum {n : ℕ} (hn : 0 < n) :
    (∑ _i : Fin n × Bool, (1 / (2 * (n : ℝ)))) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Positive exponents: Jensen's inequality for the mean of the 2n directed distances. -/
theorem rieszEnergy_jensen_pos {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    (nearestSum d / (n:ℝ)) ^ (-s) ≤ rieszEnergy d s / (2*n) := by
  have h := (convexOn_rpow_negative (q := -s) (by linarith)).map_sum_le
    (t := (Finset.univ : Finset (Fin n × Bool))) (w := fun _ => 1 / (2 * (n : ℝ)))
    (p := twoDistances d) (fun _ _ => by positivity) (weights_sum hn)
    (fun i _ => twoDistances_pos d i)
  simpa only [mean_sum_twoDistances, mean_sum_rpow] using h

/-- Nonpositive exponents with concave distance powers: reversed Jensen inequality. -/
theorem rieszEnergy_jensen_neg {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) {s : ℝ} (hs : s < 0) (hs1 : -1 ≤ s) :
    rieszEnergy d s / (2*n) ≤ (nearestSum d / (n:ℝ)) ^ (-s) := by
  have h := (Real.concaveOn_rpow (p := -s) (by linarith) (by linarith)).le_map_sum
    (t := (Finset.univ : Finset (Fin n × Bool))) (w := fun _ => 1 / (2 * (n : ℝ)))
    (p := twoDistances d) (fun _ _ => by positivity) (weights_sum hn)
    (fun i _ => (twoDistances_pos d i).le)
  simpa only [mean_sum_twoDistances, mean_sum_rpow] using h

/-- Standard normalization for two-dimensional directed two-nearest energy. -/
noncomputable def normalizedRiesz {n : ℕ} {p : Fin n → Point}
    (d : NearestData p) (s : ℝ) : ℝ :=
  (n : ℝ) ^ (-1 - s / 2) * rieszEnergy d s

private theorem normalizedRiesz_identity {n : ℕ} {p : Fin n → Point}
    (d : NearestData p) (s : ℝ) (hn : 0 < n) :
    normalizedRiesz d s = 2 * (Real.sqrt (n : ℝ)) ^ (-s) * (rieszEnergy d s / (2*n)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold normalizedRiesz
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le,
    show -1-s/2 = (1/2:ℝ)*(-s) + (-1) by ring, Real.rpow_add hnR, Real.rpow_neg_one]
  ring

private theorem sqrt_mul_average {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) :
    Real.sqrt (n : ℝ) * (nearestSum d / n) = nearestSum d / Real.sqrt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := Real.sqrt_pos.2 hnR
  apply (eq_div_iff ht.ne').2
  rw [mul_comm (Real.sqrt (n : ℝ)), mul_assoc, ← pow_two, Real.sq_sqrt hnR.le]
  exact div_mul_cancel₀ _ hnR.ne'

private theorem mean_pos {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) : 0 < nearestSum d / (n:ℝ) := by
  have h : 0 < nearestSum d := by
    unfold nearestSum
    apply Finset.sum_pos
    · intro i _
      exact div_pos (add_pos (d.a_pos i) ((d.a_pos i).trans_le (d.a_le_b i))) (by norm_num)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact div_pos h (by exact_mod_cast hn)

/-- Jensen, with the planar normalization included. -/
theorem normalizedRiesz_jensen_pos {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    2 * (nearestSum d / Real.sqrt n) ^ (-s) ≤ normalizedRiesz d s := by
  rw [normalizedRiesz_identity d s hn, ← sqrt_mul_average d hn, Real.mul_rpow (by positivity) (mean_pos d hn).le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rieszEnergy_jensen_pos d hn hs) (by positivity)

/-- Concave powers give the reversed normalized inequality. -/
theorem normalizedRiesz_jensen_neg {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) {s : ℝ} (hs : s < 0) (hs1 : -1 ≤ s) :
    normalizedRiesz d s ≤ 2 * (nearestSum d / Real.sqrt n) ^ (-s) := by
  rw [normalizedRiesz_identity d s hn, ← sqrt_mul_average d hn, Real.mul_rpow (by positivity) (mean_pos d hn).le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rieszEnergy_jensen_neg d hn hs hs1) (by positivity)

private theorem twoDistances_ge_of_separated {n : ℕ} {p : Fin n → Point}
    (d : NearestData p) {δ : ℝ} (hsep : ∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j))
    (i : Fin n × Bool) : δ ≤ twoDistances d i := by
  unfold twoDistances
  split
  · rw [d.a_eq]
    exact hsep _ _ (d.first_ne _)
  · obtain ⟨j,hji,_,hb⟩ := d.attained i.1
    rw [hb]
    exact hsep _ _ hji

private theorem normalizedRiesz_sep_pos {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) :
    normalizedRiesz d s ≤ 2 * (Real.sqrt (n : ℝ) * δ) ^ (-s) := by
  have hh : rieszEnergy d s / (2*n) ≤ δ ^ (-s) := by
    rw [← mean_sum_rpow]
    calc
      _ ≤ ∑ _i : Fin n × Bool, (1 / (2 * (n:ℝ))) * δ ^ (-s) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ (twoDistances_ge_of_separated d hsep i) (by linarith)) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, weights_sum hn, one_mul]
  rw [normalizedRiesz_identity d s hn, Real.mul_rpow (by positivity) hδ.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem normalizedRiesz_sep_neg {n : ℕ} {p : Fin n → Point} (d : NearestData p)
    (hn : 0 < n) {s : ℝ} (hs : s < 0) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) :
    2 * (Real.sqrt (n : ℝ) * δ) ^ (-s) ≤ normalizedRiesz d s := by
  have hh : δ ^ (-s) ≤ rieszEnergy d s / (2*n) := by
    rw [← mean_sum_rpow]
    calc
      _ = ∑ _i : Fin n × Bool, (1 / (2 * (n:ℝ))) * δ ^ (-s) := by
        rw [← Finset.sum_mul, weights_sum hn, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (twoDistances_ge_of_separated d hsep i) (by linarith)) (by positivity)
  rw [normalizedRiesz_identity d s hn, Real.mul_rpow (by positivity) hδ.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- Values of the normalized Riesz objective over distinct configurations. -/
def normalizedRieszValues (D : Set Point) (n : ℕ) (s : ℝ) : Set ℝ :=
  {z | ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧
    ∃ d : NearestData p, z = normalizedRiesz d s}

/-- Rescaled minimum energy for positive s, as an infimum. -/
noncomputable def rieszInf (D : Set Point) (n : ℕ) (s : ℝ) : ℝ :=
  sInf (normalizedRieszValues D n s)

/-- Rescaled maximum energy for negative s, as a supremum. -/
noncomputable def rieszSup (D : Set Point) (n : ℕ) (s : ℝ) : ℝ :=
  sSup (normalizedRieszValues D n s)

private theorem nearestSum_div_sqrt_pos {n : ℕ} {p : Fin n → Point}
    (d : NearestData p) (hn : 0 < n) :
    0 < nearestSum d / Real.sqrt (n : ℝ) := by
  rw [← sqrt_mul_average d hn]
  exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) (mean_pos d hn)

theorem rieszInf_bounds (D : Set Point) (n : ℕ) (hn : 3 ≤ n) {s L U : ℝ}
    (hs : 0 < s) (hLp : 0 < L)
    (hU : ∀ p : Fin n → Point, (∀ i, p i ∈ D) → ∀ d : NearestData p,
      nearestSum d ≤ U * Real.sqrt n)
    (hL : ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧ ∃ δ : ℝ,
      (∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) ∧ L ≤ Real.sqrt n * δ) :
    2 * U ^ (-s) ≤ rieszInf D n s ∧ rieszInf D n s ≤ 2 * L ^ (-s) := by
  have hn' : 0 < n := by omega
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn')
  obtain ⟨p,hp,hmem,δ,hsep,hδ⟩ := hL
  obtain ⟨d⟩ := nearestData_exists hn p hp
  have hδp : 0 < δ := pos_of_mul_pos_right (hLp.trans_le hδ) hsqrt.le
  have hm : normalizedRiesz d s ∈ normalizedRieszValues D n s := ⟨p,hp,hmem,d,rfl⟩
  have hb : ∀ z ∈ normalizedRieszValues D n s, 2 * U ^ (-s) ≤ z := by
    rintro z ⟨q,_,hqm,e,rfl⟩
    have hu : nearestSum e / Real.sqrt n ≤ U := (div_le_iff₀ hsqrt).2 (hU q hqm e)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (nearestSum_div_sqrt_pos e hn') hu (by linarith)) (by norm_num)).trans
      (normalizedRiesz_jensen_pos e hn' hs)
  have hB : BddBelow (normalizedRieszValues D n s) := ⟨_, hb⟩
  refine ⟨le_csInf ⟨_, hm⟩ hb, ?_⟩
  calc
    _ ≤ normalizedRiesz d s := csInf_le hB hm
    _ ≤ 2 * (Real.sqrt (n:ℝ) * δ) ^ (-s) := normalizedRiesz_sep_pos d hn' hs hδp hsep
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hLp hδ (by linarith)) (by norm_num)

theorem rieszSup_bounds (D : Set Point) (n : ℕ) (hn : 3 ≤ n) {s L U : ℝ}
    (hs : s < 0) (hs1 : -1 ≤ s) (hLp : 0 < L)
    (hU : ∀ p : Fin n → Point, (∀ i, p i ∈ D) → ∀ d : NearestData p,
      nearestSum d ≤ U * Real.sqrt n)
    (hL : ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧ ∃ δ : ℝ,
      (∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) ∧ L ≤ Real.sqrt n * δ) :
    2 * L ^ (-s) ≤ rieszSup D n s ∧ rieszSup D n s ≤ 2 * U ^ (-s) := by
  have hn' : 0 < n := by omega
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn')
  obtain ⟨p,hp,hmem,δ,hsep,hδ⟩ := hL
  obtain ⟨d⟩ := nearestData_exists hn p hp
  have hδp : 0 < δ := pos_of_mul_pos_right (hLp.trans_le hδ) hsqrt.le
  have hm : normalizedRiesz d s ∈ normalizedRieszValues D n s := ⟨p,hp,hmem,d,rfl⟩
  have hb : ∀ z ∈ normalizedRieszValues D n s, z ≤ 2 * U ^ (-s) := by
    rintro z ⟨q,_,hqm,e,rfl⟩
    have hu : nearestSum e / Real.sqrt n ≤ U := (div_le_iff₀ hsqrt).2 (hU q hqm e)
    exact (normalizedRiesz_jensen_neg e hn' hs hs1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (nearestSum_div_sqrt_pos e hn').le hu (by linarith)) (by norm_num))
  have hB : BddAbove (normalizedRieszValues D n s) := ⟨_, hb⟩
  refine ⟨?_, csSup_le ⟨_, hm⟩ hb⟩
  calc
    _ ≤ 2 * (Real.sqrt (n:ℝ) * δ) ^ (-s) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLp.le hδ (by linarith)) (by norm_num)
    _ ≤ normalizedRiesz d s := normalizedRiesz_sep_neg d hn' hs hδp hsep
    _ ≤ _ := le_csSup hB hm

private theorem riesz_limit_of_symmetric_bounds {f : ℕ → ℝ} {C s : ℝ} (hC : 0 < C)
    (h : ∀ η : ℝ, 0 < η → η < C → ∀ᶠ n : ℕ in atTop,
      min (2 * (C-η)^(-s)) (2 * (C+η)^(-s)) ≤ f n ∧
      f n ≤ max (2 * (C-η)^(-s)) (2 * (C+η)^(-s))) :
    Tendsto f atTop (𝓝 (2*C^(-s))) := by
  let g : ℝ → ℝ := fun x => 2 * x^(-s)
  have hc : ContinuousAt g C :=
    continuousAt_const.mul (Real.continuousAt_rpow_const C (-s) (Or.inl hC.ne'))
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  let η := min (C/2) (δ/2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηC : η < C := (min_le_left _ _).trans_lt (by linarith)
  have hηδ : η < δ := (min_le_right _ _).trans_lt (by linarith)
  have hplus : dist (C+η) C < δ := by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; exact hηδ
  have hminus : dist (C-η) C < δ := by
    rw [Real.dist_eq, show C-η-C = -η by ring, abs_neg, abs_of_pos hη]
    exact hηδ
  have h1 := hd hplus
  have h2 := hd hminus
  change dist (2*(C+η)^(-s)) (2*C^(-s)) < ε at h1
  change dist (2*(C-η)^(-s)) (2*C^(-s)) < ε at h2
  rw [Real.dist_eq, abs_lt] at h1 h2
  filter_upwards [h η hη hηC] with n hn
  rw [Real.dist_eq, abs_lt]
  have hlo : 2*C^(-s)-ε < min (2*(C-η)^(-s)) (2*(C+η)^(-s)) :=
    lt_min (by linarith [h2.1]) (by linarith [h1.1])
  have hhi : max (2*(C-η)^(-s)) (2*(C+η)^(-s)) < 2*C^(-s)+ε :=
    max_lt (by linarith [h2.2]) (by linarith [h1.2])
  exact ⟨by linarith [hlo.trans_le hn.1], by linarith [hn.2.trans_lt hhi]⟩

private theorem sharpConstant_rpow {T : ℝ} (hT : 0 < T) (s : ℝ) :
    (sharpConstant T)^(-s) = (2*T/Real.sqrt 3)^(-s/2) := by
  rw [sharpConstant, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Sharp normalized directed two-nearest-neighbour Riesz energy for every
positive exponent. Only the same upper and separation lower bounds used
for the original distance conjecture are required. -/
theorem rieszInf_limit_of_bounds (D : Set Point) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (upper : UniformUpper D T) (lower : SeparationLower D T) :
    Tendsto (fun n : ℕ => rieszInf D n s) atTop (𝓝 (2 * (2*T/Real.sqrt 3)^(-s/2))) := by
  rw [← sharpConstant_rpow hT s]
  apply riesz_limit_of_symmetric_bounds (show 0 < sharpConstant T by unfold sharpConstant; positivity)
  intro η hη hηC
  obtain ⟨Nu, hu⟩ := upper η hη
  obtain ⟨Nl, hl⟩ := lower η hη
  refine eventually_atTop.2 ⟨max 3 (max Nu Nl), ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnu : Nu ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnl : Nl ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨ha,hb⟩ := rieszInf_bounds D n hn3 hs (sub_pos.2 hηC) (hu n hnu) (hl n hnl)
  exact ⟨(min_le_right _ _).trans ha, hb.trans (le_max_left _ _)⟩

/-- Sharp normalized directed two-nearest-neighbour maximal energy for
concave positive powers of distance, equivalently -1≤s<0. -/
theorem rieszSup_limit_of_bounds (D : Set Point) {T s : ℝ} (hT : 0 < T) (hs : s < 0)
    (hs1 : -1 ≤ s) (upper : UniformUpper D T) (lower : SeparationLower D T) :
    Tendsto (fun n : ℕ => rieszSup D n s) atTop (𝓝 (2 * (2*T/Real.sqrt 3)^(-s/2))) := by
  rw [← sharpConstant_rpow hT s]
  apply riesz_limit_of_symmetric_bounds (show 0 < sharpConstant T by unfold sharpConstant; positivity)
  intro η hη hηC
  obtain ⟨Nu, hu⟩ := upper η hη
  obtain ⟨Nl, hl⟩ := lower η hη
  refine eventually_atTop.2 ⟨max 3 (max Nu Nl), ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnu : Nu ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnl : Nl ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨ha,hb⟩ := rieszSup_bounds D n hn3 hs hs1 (sub_pos.2 hηC) (hu n hnu) (hl n hnl)
  exact ⟨(min_le_left _ _).trans ha, hb.trans (le_max_right _ _)⟩


/-- Explicit planar two-nearest-neighbour Riesz constant for all s>0,
under the same two published packing facts as the 1956 distance result. -/
theorem erdos_fejes_toth_riesz_positive (D : Set Point) (T s : ℝ)
    (J : JordanArea D T) (packing : SquarePackingPremise)
    (pairLimit : PublishedPairLimit D T) (hs : 0 < s) :
    Tendsto (fun n : ℕ => rieszInf D n s) atTop (𝓝 (2 * (2*T/Real.sqrt 3)^(-s/2))) :=
  rieszInf_limit_of_bounds D J.area_pos hs (nearest_upper_eventually packing J)
    (separationLower_of_pairLimit D T J.area_pos pairLimit)

/-- Explicit maximal constant for the concave range of distance powers,
under precisely the same packing facts. -/
theorem erdos_fejes_toth_riesz_negative (D : Set Point) (T s : ℝ)
    (J : JordanArea D T) (packing : SquarePackingPremise)
    (pairLimit : PublishedPairLimit D T) (hs : s < 0) (hs1 : -1 ≤ s) :
    Tendsto (fun n : ℕ => rieszSup D n s) atTop (𝓝 (2 * (2*T/Real.sqrt 3)^(-s/2))) :=
  rieszSup_limit_of_bounds D J.area_pos hs hs1 (nearest_upper_eventually packing J)
    (separationLower_of_pairLimit D T J.area_pos pairLimit)


end EFTNearest
