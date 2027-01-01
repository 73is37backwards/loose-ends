module
public import problems.kucheriaviy_log_density.lean.GeometricRankMoment
public import problems.kucheriaviy_log_density.lean.GeometricMassSandwich
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Kucheriaviy
open Finset WeightedSperner Filter
open scoped Topology
noncomputable section

/-- Finite product Markov bound, obtained by finite rank sums and their
already-computed geometric mass and first-moment limits. -/
theorem finite_good_cost_bound {d : ℕ} (q c : Fin d → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1) (hc : ∀ i, 0 ≤ c i)
    {L : ℝ} (hL : 0 < L) (G : Finset (Fin d → ℕ))
    (hG : ∀ e, rankCost c e ≤ L → e ∈ G) :
    normalizer q * (1 - geometricMean q c / L) ≤ ∑ e ∈ G, vectorWeight q e := by
  classical
  have hw (e : Fin d → ℕ) : 0 ≤ vectorWeight q e :=
    prod_nonneg fun i _ => pow_nonneg (hq0 i) _
  let good (k : ℕ) := (rankLayer d k).filter (fun e => rankCost c e ≤ L)
  let bad (k : ℕ) := (rankLayer d k).filter (fun e => ¬rankCost c e ≤ L)
  have hpart (k : ℕ) : rankMass q k =
      (∑ e ∈ good k, vectorWeight q e) + (∑ e ∈ bad k, vectorWeight q e) :=
    (sum_filter_add_sum_filter_not (s:=rankLayer d k) (p:=fun e => rankCost c e ≤ L)
      (vectorWeight q)).symm
  have hbad (k : ℕ) : (∑ e ∈ bad k, vectorWeight q e) ≤ rankMoment q c k / L := by
    calc
      _ ≤ ∑ e ∈ bad k, (vectorWeight q e * rankCost c e) / L := by
        apply sum_le_sum
        intro e he
        have hle : L ≤ rankCost c e := le_of_lt (lt_of_not_ge (mem_filter.mp he).2)
        exact (le_div_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hle (hw e))
      _ ≤ ∑ e ∈ rankLayer d k, (vectorWeight q e * rankCost c e) / L := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro e _ _
        exact div_nonneg (mul_nonneg (hw e) (rankCost_nonneg c hc e)) hL.le
      _ = _ := by rw [rankMoment,sum_div]
  have hgood (K : ℕ) : (∑ k ∈ range K, ∑ e ∈ good k, vectorWeight q e) ≤
      ∑ e ∈ G, vectorWeight q e := by
    let r : (Fin d → ℕ) → ℕ := fun e => ∑ i, e i
    calc
      _ ≤ ∑ k ∈ range K, ∑ e ∈ G.filter (fun e => r e = k), vectorWeight q e := by
        apply sum_le_sum
        intro k _
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨hl,hh⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨hG e hh,mem_rankLayer.mp hl⟩
        · intro e _ _
          exact hw e
      _ = ∑ e ∈ G.filter (fun e => r e ∈ range K), vectorWeight q e :=
        sum_fiberwise_eq_sum_filter _ _ r _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hw e)
  have hbadSum (K : ℕ) : (∑ k ∈ range K, ∑ e ∈ bad k, vectorWeight q e) ≤
      normalizer q * geometricMean q c / L := by
    calc
      _ ≤ ∑ k ∈ range K, rankMoment q c k / L := sum_le_sum (fun k _ => hbad k)
      _ = (∑ k ∈ range K, rankMoment q c k) / L := by rw [sum_div]
      _ ≤ (∑' k, rankMoment q c k) / L :=
        div_le_div_of_nonneg_right ((hasSum_rankMoment q c hq0 hq1 hc).summable.sum_le_tsum _
          fun k _ => rankMoment_nonneg q c hq0 hc k) hL.le
      _ = _ := by rw [(hasSum_rankMoment q c hq0 hq1 hc).tsum_eq]
  have hall (K : ℕ) : (∑ k ∈ range K, rankMass q k) ≤
      (∑ e ∈ G, vectorWeight q e) + normalizer q * geometricMean q c / L := by
    simp_rw [hpart,sum_add_distrib]
    exact add_le_add (hgood K) (hbadSum K)
  have hlim := le_of_tendsto (hasSum_rankMass q hq0 hq1).tendsto_sum_nat
    (Eventually.of_forall hall)
  rw [mul_sub,mul_one,←mul_div_assoc]
  linarith

def selectedExponentCutoff {d : ℕ} (p : Fin d → ℕ) (X : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin d → Fin (X+1))).image
    (fun e => fun i => (e i).val)).filter (fun e => primeMonomial p e ≤ X)

theorem mem_selectedExponentCutoff {d X : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) {e : Fin d → ℕ} :
    e ∈ selectedExponentCutoff p X ↔ primeMonomial p e ≤ X := by
  classical
  simp only [selectedExponentCutoff,mem_filter,mem_image,mem_univ,true_and]
  constructor
  · exact And.right
  · intro hm
    have hex : ∀ i, e i < X+1 := by
      intro i
      have hpow : p i ^ e i ≤ primeMonomial p e := by
        unfold primeMonomial
        exact single_le_prod (f:=fun j => p j ^ e j) (fun j _ => Nat.succ_le_of_lt (pow_pos (hp j).pos (e j))) (mem_univ i)
      have hlt : e i < p i ^ e i := Nat.lt_pow_self (hp i).one_lt
      omega
    exact ⟨⟨fun i => ⟨e i,hex i⟩,rfl⟩,hm⟩

theorem log_primeMonomial {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (e : Fin d → ℕ) :
    Real.log (primeMonomial p e : ℝ) = rankCost (fun i => Real.log (p i : ℝ)) e := by
  unfold primeMonomial rankCost
  rw [Nat.cast_prod,Real.log_prod]
  · simp [Nat.cast_pow,Real.log_pow]
  · intro i _
    exact_mod_cast (pow_ne_zero (e i) (hp i).ne_zero)

theorem selectedExponentCutoff_mass_lower {d X : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 0 ≤ z)
    (hq1 : ∀ i, selectedRatio z p i < 1) (hX : 1 < X) :
    normalizer (selectedRatio z p) *
      (1 - geometricMean (selectedRatio z p) (fun i => Real.log (p i : ℝ)) / Real.log (X:ℝ)) ≤
      ∑ e ∈ selectedExponentCutoff p X, vectorWeight (selectedRatio z p) e := by
  have hq0 : ∀ i, 0 ≤ selectedRatio z p i := fun i => div_nonneg hz (Nat.cast_nonneg _)
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  apply finite_good_cost_bound _ _ hq0 hq1 (fun i => (hp i).log_pos.le) hL
  intro e he
  rw [← log_primeMonomial hp] at he
  apply (mem_selectedExponentCutoff hp).mpr
  exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr (primeMonomial_pos hp e))
    (by exact_mod_cast (show 0<X by omega))).mp he

theorem selectedExponentCutoff_normalized_lower {d X : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 0 ≤ z)
    (hq1 : ∀ i, selectedRatio z p i < 1) (hX : 1 < X) :
    1 - geometricMean (selectedRatio z p) (fun i => Real.log (p i : ℝ)) / Real.log (X:ℝ) ≤
      (∑ e ∈ selectedExponentCutoff p X, vectorWeight (selectedRatio z p) e) /
        normalizer (selectedRatio z p) := by
  apply (le_div_iff₀ (normalizer_pos _ hq1)).mpr
  rw [mul_comm]
  exact selectedExponentCutoff_mass_lower hp hz hq1 hX

theorem selected_geometricMean_log {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) {z : ℝ} (hpz : ∀ i, z < (p i : ℝ)) :
    geometricMean (selectedRatio z p) (fun i => Real.log (p i : ℝ)) =
      ∑ i, z / ((p i : ℝ) - z) * Real.log (p i : ℝ) := by
  unfold geometricMean selectedRatio
  apply sum_congr rfl
  intro i _
  have hp0 : (p i:ℝ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
  have hdiff : (p i:ℝ) - z ≠ 0 := (sub_pos.mpr (hpz i)).ne'
  have hone : 1 - z/(p i:ℝ) ≠ 0 := (sub_pos.mpr ((div_lt_iff₀ (by exact_mod_cast (hp i).pos)).mpr (by simpa using hpz i))).ne'
  field_simp [hp0, hdiff, hone]

/-- Moving product cutoff retains full normalized mass whenever its
normalized first-moment loss tends to zero. -/
theorem selectedExponentCutoff_ratio_one (d X : ℕ → ℕ) (p : ∀ N, Fin (d N) → ℕ)
    (z : ℕ → ℝ) (hp : ∀ N i, (p N i).Prime) (hz : ∀ N, 0 ≤ z N)
    (hq1 : ∀ N i, selectedRatio (z N) (p N) i < 1)
    (hX : ∀ᶠ N in atTop, 1 < X N)
    (hmean : Tendsto (fun N => geometricMean (selectedRatio (z N) (p N))
      (fun i => Real.log (p N i : ℝ)) / Real.log (X N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ e ∈ selectedExponentCutoff (p N) (X N),
      vectorWeight (selectedRatio (z N) (p N)) e) /
      normalizer (selectedRatio (z N) (p N))) atTop (𝓝 1) := by
  have hl : Tendsto (fun N => 1 - geometricMean (selectedRatio (z N) (p N))
      (fun i => Real.log (p N i : ℝ)) / Real.log (X N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hmean)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hX] with N hXN
    exact selectedExponentCutoff_normalized_lower (hp N) (hz N) (hq1 N) hXN
  · exact Eventually.of_forall fun N => by
      apply (div_le_iff₀ (normalizer_pos _ (hq1 N))).mpr
      rw [one_mul]
      exact finite_exponent_mass_le_normalizer _ (fun i => div_nonneg (hz N) (Nat.cast_nonneg _))
        (hq1 N) _

end
end Kucheriaviy
