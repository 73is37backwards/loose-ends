module
public import problems.moreira_versteegen_sumset_growth.lean.GreedyRich
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace MoreiraVersteegenGrowth
noncomputable section
open Finset Filter Topology
open scoped ENNReal

/-- The number of elements of a set in the ordinary positive integer prefix [1,N]. -/
def prefixCount (B : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun b => b ∈ B)).card

/-- The source's ordinary prefix-ratio, with the harmless positive denominator convention. -/
def growthRatio (H : ℕ → ℕ) (B : Set ℕ) (N : ℕ) : ℝ≥0∞ :=
  (prefixCount B N : ℝ≥0∞) / (max 1 (H N) : ℕ)

/-- Ordinary upper density, not upper Banach density. -/
def ordinaryUpperDensity (A : Set ℕ) : ℝ≥0∞ :=
  limsup (fun N => (prefixCount A N : ℝ≥0∞) / (N : ℝ≥0∞)) atTop

lemma prefixCount_le (B : Set ℕ) (N : ℕ) : prefixCount B N ≤ N := by
  classical
  unfold prefixCount
  calc
    _ ≤ (Finset.Icc 1 N).card := card_filter_le _ _
    _ = N := by simp

/-- Finite subsets and the full filtered-prefix count encode the same unbounded growth. -/
theorem prefixRich_iff_count (H : ℕ → ℕ) (B : Set ℕ) :
    PrefixRich H B ↔
      ∀ r L : ℕ, ∃ M ≥ L, r * max 1 (H M) ≤ prefixCount B M := by
  classical
  constructor
  · intro h r L
    obtain ⟨M, hML, S, hSI, hSB, hcard⟩ := h r L
    refine ⟨M, hML, hcard.trans (card_le_card ?_)⟩
    intro x hx
    exact mem_filter.mpr ⟨hSI hx, hSB hx⟩
  · intro h r L
    obtain ⟨M, hML, hcard⟩ := h r L
    refine ⟨M, hML, (Finset.Icc 1 M).filter (fun b => b ∈ B), filter_subset _ _, ?_, hcard⟩
    intro x hx
    exact (mem_filter.mp hx).2

lemma count_growth_iff_le (H : ℕ → ℕ) (B : Set ℕ) (r N : ℕ) :
    r * max 1 (H N) ≤ prefixCount B N ↔ (r : ℝ≥0∞) ≤ growthRatio H B N := by
  have hn : (0 : ℝ≥0∞) < (max 1 (H N) : ℕ) := by
    exact_mod_cast (show 0 < max 1 (H N) from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  rw [growthRatio, ENNReal.le_div_iff_mul_le (Or.inl hn.ne') (Or.inl (by simp))]
  exact_mod_cast (Iff.rfl : r * max 1 (H N) ≤ prefixCount B N ↔
    r * max 1 (H N) ≤ prefixCount B N)

/-- The individual (not simultaneous across summands) extended-real limsup is infinite. -/
theorem prefixRich_iff_limsup (H : ℕ → ℕ) (B : Set ℕ) :
    PrefixRich H B ↔ limsup (growthRatio H B) atTop = ⊤ := by
  rw [prefixRich_iff_count]
  constructor
  · intro h
    by_contra ht
    obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt ht
    have hf : ∃ᶠ n in atTop, (r : ℝ≥0∞) ≤ growthRatio H B n := by
      rw [frequently_atTop]
      intro L
      obtain ⟨N, hN, hcount⟩ := h r L
      exact ⟨N, hN, (count_growth_iff_le H B r N).mp hcount⟩
    exact (not_le_of_gt hr) (le_limsup_of_frequently_le hf)
  · intro ht r L
    have hlt : (r : ℝ≥0∞) < limsup (growthRatio H B) atTop := by
      rw [ht]
      simp
    have hf : ∃ᶠ n in atTop, (r : ℝ≥0∞) < growthRatio H B n :=
      frequently_lt_of_lt_limsup (h := hlt)
    obtain ⟨N, hN, hratio⟩ := frequently_atTop.mp hf L
    exact ⟨N, hN, (count_growth_iff_le H B r N).mpr hratio.le⟩

/-- For a truly positive source function H, the max-one convention disappears. -/
theorem growthRatio_of_positive {H : ℕ → ℕ} (hH : ∀ n, 0 < H n)
    (B : Set ℕ) (N : ℕ) :
    growthRatio H B N = (prefixCount B N : ℝ≥0∞) / (H N : ℝ≥0∞) := by
  rw [growthRatio, max_eq_right (hH N)]

/-- Ordinary upper density is positive exactly when some fixed positive density occurs in
arbitrarily late ordinary prefixes. -/
theorem upperDensity_positive_iff (A : Set ℕ) :
    0 < ordinaryUpperDensity A ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, ∃ N ≥ K, 0 < N ∧
        δ * (N : ℝ) ≤ (prefixCount A N : ℝ) := by
  constructor
  · intro h
    obtain ⟨d, hd0, hd⟩ := exists_between h
    have hdtop : d ≠ ⊤ := ne_of_lt (hd.trans_le le_top)
    refine ⟨d.toReal, ENNReal.toReal_pos hd0.ne' hdtop, ?_⟩
    have hf : ∃ᶠ N in atTop, d < (prefixCount A N : ℝ≥0∞) / (N : ℝ≥0∞) :=
      frequently_lt_of_lt_limsup (h := hd)
    intro K
    obtain ⟨N, hN, hratio⟩ := frequently_atTop.mp hf (max K 1)
    have hNp : 0 < N := by omega
    have hmul : d * (N : ℝ≥0∞) ≤ (prefixCount A N : ℝ≥0∞) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hNp.ne')) (Or.inl (by simp))).mp hratio.le
    have hr := ENNReal.toReal_mono (by simp : (prefixCount A N : ℝ≥0∞) ≠ ⊤) hmul
    exact ⟨N, by omega, hNp, by simpa [ENNReal.toReal_mul] using hr⟩
  · rintro ⟨δ, hδ, h⟩
    have hf : ∃ᶠ N in atTop, ENNReal.ofReal δ ≤ (prefixCount A N : ℝ≥0∞) / (N : ℝ≥0∞) := by
      rw [frequently_atTop]
      intro K
      obtain ⟨N, hN, hNp, hcard⟩ := h K
      refine ⟨N, hN, (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hNp.ne')) (Or.inl (by simp))).mpr ?_⟩
      have hh := ENNReal.ofReal_le_ofReal hcard
      simpa [ENNReal.ofReal_mul hδ.le] using hh
    exact (ENNReal.ofReal_pos.mpr hδ).trans_le (le_limsup_of_frequently_le hf)

/-- Positive-upper-density ordinary prefixes can be chosen strictly increasing. -/
theorem positiveDensity_prefix_sequence (A : Set ℕ) (hA : 0 < ordinaryUpperDensity A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ → ℕ, StrictMono M ∧
      (∀ n, 0 < M n) ∧ ∀ n, δ * (M n : ℝ) ≤ (prefixCount A (M n) : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := (upperDensity_positive_iff A).mp hA
  have hf : ∃ᶠ N : ℕ in atTop, 0 < N ∧ δ * (N : ℝ) ≤ (prefixCount A N : ℝ) := by
    simpa [frequently_atTop] using h
  obtain ⟨M, hm, hM⟩ := extraction_of_frequently_atTop hf
  exact ⟨δ, hδ, M, hm, fun n => (hM n).1, fun n => (hM n).2⟩

/-- Positivity is needed only for the source's positive integer arguments.
The value of H at Lean's extra endpoint 0 has no effect on the limsup. -/
theorem prefixRich_limsup_positive (H : ℕ → ℕ) (B : Set ℕ)
    (hH : ∀ n : ℕ, 0 < n → 0 < H n) :
    PrefixRich H B ↔
      limsup (fun n => (prefixCount B n : ℝ≥0∞) / (H n : ℝ≥0∞)) atTop = ⊤ := by
  have he : ∀ᶠ n : ℕ in atTop,
      growthRatio H B n = (prefixCount B n : ℝ≥0∞) / (H n : ℝ≥0∞) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [growthRatio, max_eq_right (hH n hn)]
  rw [prefixRich_iff_limsup, limsup_congr he]

end
end MoreiraVersteegenGrowth
