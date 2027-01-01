module
public import problems.erdos_fejes_toth_two_nearest.lean.Defs
@[expose] public section

namespace EFTNearest

open scoped BigOperators

variable {n : ℕ} {p : Fin n → Point}

/-- Lengths of paths visiting three distinct vertices, with the middle vertex first. -/
def pathLengths (p : Fin n → Point) : Set ℝ :=
  {t | ∃ i j k : Fin n, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    t = dist (p i) (p j) + dist (p i) (p k)}

/-- The shortest path visiting any three distinct points of the configuration. -/
noncomputable def pathMin (p : Fin n → Point) : ℝ :=
  sInf (pathLengths p)

/-- There are only finitely many possible three-vertex path lengths. -/
theorem pathLengths_finite (p : Fin n → Point) : (pathLengths p).Finite := by
  refine (Set.finite_range (fun ijk : Fin n × Fin n × Fin n =>
    dist (p ijk.1) (p ijk.2.1) + dist (p ijk.1) (p ijk.2.2))).subset ?_
  rintro t ⟨i, j, k, _, _, _, rfl⟩
  exact ⟨(i, j, k), rfl⟩

/-- A path through the two nearest distinct neighbours is available at each vertex. -/
theorem twoNearest_mem_pathLengths (d : NearestData p) (i : Fin n) :
    d.a i + d.b i ∈ pathLengths p := by
  obtain ⟨j, hji, hjfirst, hb⟩ := d.attained i
  exact ⟨i, d.first i, j, d.first_ne i, hji, Ne.symm hjfirst, by
    rw [d.a_eq i, hb]⟩

theorem pathLengths_nonempty (d : NearestData p) (hn : 0 < n) :
    (pathLengths p).Nonempty :=
  ⟨_, twoNearest_mem_pathLengths d ⟨0, hn⟩⟩

theorem pathLengths_bddBelow (p : Fin n → Point) : BddBelow (pathLengths p) := by
  refine ⟨0, ?_⟩
  rintro t ⟨i, j, k, _, _, _, rfl⟩
  exact add_nonneg dist_nonneg dist_nonneg

/-- The two-neighbour choice minimizes the sum of two distinct incident edges. -/
theorem twoNearest_le_incident (d : NearestData p) (i j k : Fin n)
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    d.a i + d.b i ≤ dist (p i) (p j) + dist (p i) (p k) := by
  by_cases hj : j = d.first i
  · subst j
    have hb := d.other_ge i k hki (Ne.symm hjk)
    rw [d.a_eq i]
    linarith
  · by_cases hk : k = d.first i
    · subst k
      have hb := d.other_ge i j hji hj
      rw [d.a_eq i]
      linarith
    · have h₁ := d.all_ge i j hji
      have h₂ := d.other_ge i k hki hk
      linarith

theorem pathMin_le_twoNearest (d : NearestData p) (i : Fin n) :
    pathMin p ≤ d.a i + d.b i := by
  exact csInf_le (pathLengths_bddBelow p) (twoNearest_mem_pathLengths d i)

/-- Exact reduction of the three-point path objective to the two nearest distances. -/
theorem pathMin_eq_twoNearest (d : NearestData p) (hn : 0 < n) :
    pathMin p = sInf (Set.range fun i : Fin n => d.a i + d.b i) := by
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩ ?_
    rintro t ⟨i, rfl⟩
    exact pathMin_le_twoNearest d i
  · refine le_csInf (pathLengths_nonempty d hn) ?_
    rintro t ⟨i, j, k, hji, hki, hjk, rfl⟩
    have hb : BddBelow (Set.range fun j : Fin n => d.a j + d.b j) := by
      refine ⟨0, ?_⟩
      rintro x ⟨j, rfl⟩
      exact add_nonneg (le_of_lt (d.a_pos j)) ((le_of_lt (d.a_pos j)).trans (d.a_le_b j))
    exact (csInf_le hb ⟨i, rfl⟩).trans (twoNearest_le_incident d i j k hji hki hjk)

/-- The shortest three-point path is at most twice the mean two-neighbour distance. -/
theorem pathMin_le_average (d : NearestData p) (hn : 0 < n) :
    pathMin p ≤ 2 * nearestSum d / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ _i : Fin n, pathMin p) ≤ (∑ i : Fin n, (d.a i + d.b i)) :=
    Finset.sum_le_sum (fun i _ => pathMin_le_twoNearest d i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsum_eq : (∑ i : Fin n, (d.a i + d.b i)) = 2 * nearestSum d := by
    simp only [nearestSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum_eq] at hsum
  exact (le_div_iff₀ hnR).2 (by linarith)

/-- A separated configuration supplies the required lower bound for three-point paths. -/
theorem pathMin_ge_of_separated (d : NearestData p) (hn : 0 < n) (δ : ℝ)
    (hsep : ∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) :
    2 * δ ≤ pathMin p := by
  refine le_csInf (pathLengths_nonempty d hn) ?_
  rintro t ⟨i, j, k, hji, hki, _, rfl⟩
  linarith [hsep i j hji, hsep i k hki]

/-- The same separated configuration supplies the lower bound for the distance sum. -/
theorem nearestSum_ge_of_separated (d : NearestData p) (δ : ℝ)
    (hsep : ∀ i j : Fin n, j ≠ i → δ ≤ dist (p i) (p j)) :
    (n : ℝ) * δ ≤ nearestSum d := by
  have hs : (∑ _i : Fin n, δ) ≤ ∑ i : Fin n, (d.a i + d.b i) / 2 := by
    apply Finset.sum_le_sum
    intro i _
    have ha := hsep i (d.first i) (d.first_ne i)
    obtain ⟨j, hji, _, hb⟩ := d.attained i
    have hbj := hsep i j hji
    rw [← d.a_eq i] at ha
    rw [← hb] at hbj
    linarith
  simpa only [nearestSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hs


end EFTNearest
