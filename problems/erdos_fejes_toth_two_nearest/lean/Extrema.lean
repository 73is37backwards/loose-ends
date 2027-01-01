module
public import problems.erdos_fejes_toth_two_nearest.lean.Path
@[expose] public section

namespace EFTNearest

open Filter
open scoped BigOperators Topology

/-- The paper's values of the sum of the two-neighbour arithmetic means. -/
def nearestValues (D : Set Point) (n : ℕ) : Set ℝ :=
  {x | ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧
    ∃ d : NearestData p, x = nearestSum d}

/-- The paper's values of the length of the shortest path through three vertices. -/
def path3Values (D : Set Point) (n : ℕ) : Set ℝ :=
  {x | ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧
    x = pathMin p}

/-- Supremum avoids imposing attainment for distinct configurations. -/
noncomputable def nearestExtremum (D : Set Point) (n : ℕ) : ℝ :=
  sSup (nearestValues D n)

noncomputable def path3Extremum (D : Set Point) (n : ℕ) : ℝ :=
  sSup (path3Values D n)

/-- Sharp triangular-lattice constant in the original article. -/
noncomputable def sharpConstant (T : ℝ) : ℝ := Real.sqrt (2 * T / Real.sqrt 3)

/-- Uniform upper bound (proved by the shifted disk construction and localization). -/
def UniformUpper (D : Set Point) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Point,
    (∀ i, p i ∈ D) → ∀ d : NearestData p,
      nearestSum d ≤ (sharpConstant T + ε) * Real.sqrt n

/-- The lower-bound consequence of Erdős–Fejes Tóth 1956, p. 185, Equation (1).
    It asserts the existence of asymptotically triangular-lattice-separated
    configurations, not either conjecture being proved. -/
def SeparationLower (D : Set Point) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ p : Fin n → Point,
    Function.Injective p ∧ (∀ i, p i ∈ D) ∧ ∃ δ : ℝ,
      (∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) ∧
      sharpConstant T - ε ≤ Real.sqrt n * δ

/-- Distances between distinct vertices of a configuration. -/
def pairDistances {n : ℕ} (p : Fin n → Point) : Set ℝ :=
  {x | ∃ i j : Fin n, j ≠ i ∧ x = dist (p i) (p j)}

/-- The minimum pair distance of a configuration. -/
noncomputable def pairMin {n : ℕ} (p : Fin n → Point) : ℝ := sInf (pairDistances p)

theorem pairMin_le_dist {n : ℕ} (p : Fin n → Point) (i j : Fin n) (hji : j ≠ i) :
    pairMin p ≤ dist (p i) (p j) := by
  have hb : BddBelow (pairDistances p) := by
    refine ⟨0, ?_⟩
    rintro z ⟨_, _, _, rfl⟩
    exact dist_nonneg
  exact csInf_le hb ⟨i, j, hji, rfl⟩

/-- Exactly the closest-pair maximization objective of the published Eq. (1). -/
def pairValues (D : Set Point) (n : ℕ) : Set ℝ :=
  {x | ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧ x = pairMin p}

noncomputable def pairExtremum (D : Set Point) (n : ℕ) : ℝ := sSup (pairValues D n)

/-- Erdős–Fejes Tóth 1956, p. 185, Equation (1): the sharp classical closest-pair
    packing asymptotic, written in the equivalent positive square-root form. -/
def PublishedPairLimit (D : Set Point) (T : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.sqrt n * pairExtremum D n) atTop (𝓝 (sharpConstant T))

/-- The existential separation lower bound follows from the literal published
    closest-pair extremum, without assuming its supremum is attained. -/
theorem separationLower_of_pairLimit (D : Set Point) (T : ℝ) (hT : 0 < T)
    (H : PublishedPairLimit D T) : SeparationLower D T := by
  intro ε hε
  have hC : 0 < sharpConstant T := by unfold sharpConstant; positivity
  let η := min (ε / 2) (sharpConstant T / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηC : η ≤ sharpConstant T / 2 := min_le_right _ _
  have hEv := Metric.tendsto_nhds.1 H η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEv
  refine ⟨max N 3, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) (le_trans (le_max_right _ _) hn))
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hc := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq] at hc
  have hz : 0 < Real.sqrt n * pairExtremum D n := by linarith [(abs_lt.1 hc).1]
  have hne : (pairValues D n).Nonempty := by
    by_contra h
    have he : pairValues D n = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [pairExtremum, he, Real.sSup_empty, mul_zero] at hz
    exact (lt_irrefl (0 : ℝ)) hz
  have hlt : (sharpConstant T - ε) / Real.sqrt n < pairExtremum D n :=
    (div_lt_iff₀ hs).2 (by linarith [(abs_lt.1 hc).1])
  obtain ⟨δ, ⟨p, hp, hmem, hδ⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
  refine ⟨p, hp, hmem, δ, ?_, ?_⟩
  · intro i j hji
    rw [hδ]
    exact pairMin_le_dist p i j hji
  · have hh := (div_lt_iff₀ hs).1 hgt
    linarith

/-- The normalized supremum lies between any compatible uniform upper and
    separated-configuration lower bounds. No maximum-attainment hypothesis. -/
theorem nearest_normalized_bounds (D : Set Point) (n : ℕ) (hn : 3 ≤ n) (L U : ℝ)
    (hU : ∀ p : Fin n → Point, (∀ i, p i ∈ D) → ∀ d : NearestData p,
      nearestSum d ≤ U * Real.sqrt n)
    (hL : ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧ ∃ δ : ℝ,
      (∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) ∧ L ≤ Real.sqrt n * δ) :
    L ≤ nearestExtremum D n / Real.sqrt n ∧
      nearestExtremum D n / Real.sqrt n ≤ U := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hnR.le
  obtain ⟨p, hp, hmem, δ, hsep, hl⟩ := hL
  obtain ⟨d⟩ := nearestData_exists hn p hp
  have hm : nearestSum d ∈ nearestValues D n := ⟨p, hp, hmem, d, rfl⟩
  have hB : BddAbove (nearestValues D n) := by
    refine ⟨U * Real.sqrt n, ?_⟩
    rintro z ⟨q, _, hq, e, rfl⟩
    exact hU q hq e
  constructor
  · apply (le_div_iff₀ hs).2
    calc
      L * Real.sqrt n ≤ (Real.sqrt n * δ) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hl hs.le
      _ = (Real.sqrt (n : ℝ)) ^ 2 * δ := by ring
      _ = (n : ℝ) * δ := by rw [hsq]
      _ ≤ nearestSum d := nearestSum_ge_of_separated d δ hsep
      _ ≤ nearestExtremum D n := le_csSup hB hm
  · apply (div_le_iff₀ hs).2
    refine csSup_le ⟨_, hm⟩ ?_
    rintro z ⟨q, _, hq, e, rfl⟩
    exact hU q hq e

/-- For three vertices the exact finite reduction multiplies the normalized
    two-neighbour envelope by two. -/
theorem path3_normalized_bounds (D : Set Point) (n : ℕ) (hn : 3 ≤ n) (L U : ℝ)
    (hU : ∀ p : Fin n → Point, (∀ i, p i ∈ D) → ∀ d : NearestData p,
      nearestSum d ≤ U * Real.sqrt n)
    (hL : ∃ p : Fin n → Point, Function.Injective p ∧ (∀ i, p i ∈ D) ∧ ∃ δ : ℝ,
      (∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) ∧ L ≤ Real.sqrt n * δ) :
    2 * L ≤ Real.sqrt n * path3Extremum D n ∧
      Real.sqrt n * path3Extremum D n ≤ 2 * U := by
  have hnN : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnN
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hnR.le
  obtain ⟨p, hp, hmem, δ, hsep, hl⟩ := hL
  obtain ⟨d⟩ := nearestData_exists hn p hp
  have hm : pathMin p ∈ path3Values D n := ⟨p, hp, hmem, rfl⟩
  have hup (q : Fin n → Point) (hq : Function.Injective q) (hqm : ∀ i, q i ∈ D) :
      pathMin q ≤ 2 * U / Real.sqrt n := by
    obtain ⟨e⟩ := nearestData_exists hn q hq
    have hpa : pathMin q * (n : ℝ) ≤ 2 * nearestSum e :=
      (le_div_iff₀ hnR).1 (pathMin_le_average e hnN)
    apply (le_div_iff₀ hs).2
    apply (mul_le_mul_iff_right₀ hs).1
    calc
      Real.sqrt n * (pathMin q * Real.sqrt n) = pathMin q * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = pathMin q * (n : ℝ) := by rw [hsq]
      _ ≤ 2 * nearestSum e := hpa
      _ ≤ Real.sqrt n * (2 * U) := by linarith [hU q hqm e]
  have hB : BddAbove (path3Values D n) := by
    refine ⟨2 * U / Real.sqrt n, ?_⟩
    rintro z ⟨q, hq, hqm, rfl⟩
    exact hup q hq hqm
  constructor
  · calc
      2 * L ≤ 2 * (Real.sqrt n * δ) := by linarith
      _ = Real.sqrt n * (2 * δ) := by ring
      _ ≤ Real.sqrt n * pathMin p :=
        mul_le_mul_of_nonneg_left (pathMin_ge_of_separated d hnN δ hsep) hs.le
      _ ≤ Real.sqrt n * path3Extremum D n := mul_le_mul_of_nonneg_left (le_csSup hB hm) hs.le
  · have hsup : path3Extremum D n ≤ 2 * U / Real.sqrt n := by
      refine csSup_le ⟨_, hm⟩ ?_
      rintro z ⟨q, hq, hqm, rfl⟩
      exact hup q hq hqm
    calc
      Real.sqrt n * path3Extremum D n ≤ Real.sqrt n * (2 * U / Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hsup hs.le
      _ = 2 * U := by field_simp

/-- Full first conjecture from p. 189, with the published separation lower bound
    and the independent geometric upper bound as named hypotheses. -/
theorem nearest_limit_of_bounds (D : Set Point) (T : ℝ)
    (upper : UniformUpper D T) (lower : SeparationLower D T) :
    Tendsto (fun n : ℕ => nearestExtremum D n / Real.sqrt n) atTop (𝓝 (sharpConstant T)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨Nu, hu⟩ := upper (ε / 2) (by linarith)
  obtain ⟨Nl, hl⟩ := lower (ε / 2) (by linarith)
  refine eventually_atTop.2 ⟨max 3 (max Nu Nl), ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnu : Nu ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnl : Nl ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hb := nearest_normalized_bounds D n hn3 _ _ (hu n hnu) (hl n hnl)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Exact answer to the explicitly unresolved case k=3 of the second question
    on p. 189. No statement for k≥4 is asserted. -/
theorem path3_limit_of_bounds (D : Set Point) (T : ℝ)
    (upper : UniformUpper D T) (lower : SeparationLower D T) :
    Tendsto (fun n : ℕ => Real.sqrt n * path3Extremum D n) atTop (𝓝 (2 * sharpConstant T)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨Nu, hu⟩ := upper (ε / 4) (by linarith)
  obtain ⟨Nl, hl⟩ := lower (ε / 4) (by linarith)
  refine eventually_atTop.2 ⟨max 3 (max Nu Nl), ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnu : Nu ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnl : Nl ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hb := path3_normalized_bounds D n hn3 _ _ (hu n hnu) (hl n hnl)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩


/-- Zero-area upper envelope gives zero limit, including empty configuration
    spaces under the real supremum convention. For an infinite D this is the
    ordinary limit over distinct configurations. -/
theorem nearest_limit_zero (D : Set Point) (upper : UniformUpper D 0) :
    Tendsto (fun n : ℕ => nearestExtremum D n / Real.sqrt n) atTop (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨N, hN⟩ := upper (ε / 2) (by linarith)
  refine eventually_atTop.2 ⟨max N 3, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) (le_trans (le_max_right _ _) hn))
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hnn : 0 ≤ nearestExtremum D n := by
    refine Real.sSup_nonneg ?_
    rintro z ⟨p, _, _, d, rfl⟩
    simpa using nearestSum_ge_of_separated d 0 (fun _ _ _ => dist_nonneg)
  have hsup : nearestExtremum D n ≤ (ε / 2) * Real.sqrt n := by
    refine Real.sSup_le ?_ (mul_nonneg (by linarith) hs.le)
    rintro z ⟨p, _, hp, d, rfl⟩
    have hh := hN n (le_trans (le_max_left _ _) hn) p hp d
    simpa [sharpConstant] using hh
  have hbound := (div_le_iff₀ hs).2 hsup
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn hs.le)]
  exact lt_of_le_of_lt hbound (by linarith)

/-- The same zero-area conclusion for the shortest path through three vertices. -/
theorem path3_limit_zero (D : Set Point) (upper : UniformUpper D 0) :
    Tendsto (fun n : ℕ => Real.sqrt n * path3Extremum D n) atTop (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨N, hN⟩ := upper (ε / 4) (by linarith)
  refine eventually_atTop.2 ⟨max N 3, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnN
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hnR.le
  have hnn : 0 ≤ path3Extremum D n := by
    refine Real.sSup_nonneg ?_
    rintro z ⟨p, hp, _, rfl⟩
    obtain ⟨d⟩ := nearestData_exists hn3 p hp
    simpa using pathMin_ge_of_separated d hnN 0 (fun _ _ _ => dist_nonneg)
  have hsup : path3Extremum D n ≤ (ε / 2) / Real.sqrt n := by
    refine Real.sSup_le ?_ (div_nonneg (by linarith) hs.le)
    rintro z ⟨p, hp, hmem, rfl⟩
    obtain ⟨d⟩ := nearestData_exists hn3 p hp
    have hb : nearestSum d ≤ (ε / 4) * Real.sqrt n := by
      simpa [sharpConstant] using hN n (le_trans (le_max_left _ _) hn) p hmem d
    have hpa : pathMin p * (n : ℝ) ≤ 2 * nearestSum d :=
      (le_div_iff₀ hnR).1 (pathMin_le_average d hnN)
    apply (le_div_iff₀ hs).2
    apply (mul_le_mul_iff_right₀ hs).1
    calc
      Real.sqrt n * (pathMin p * Real.sqrt n) = pathMin p * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = pathMin p * (n : ℝ) := by rw [hsq]
      _ ≤ 2 * nearestSum d := hpa
      _ ≤ Real.sqrt n * (ε / 2) := by linarith
  have hscaled : Real.sqrt n * path3Extremum D n ≤ ε / 2 := by
    calc
      Real.sqrt n * path3Extremum D n ≤ Real.sqrt n * ((ε / 2) / Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hsup hs.le
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs.le hnn)]
  exact lt_of_le_of_lt hscaled (by linarith)

end EFTNearest
