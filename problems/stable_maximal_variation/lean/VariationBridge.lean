module

public import problems.stable_maximal_variation.lean.StableVariation
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section


set_option warningAsError true

open Set Filter Topology
namespace StableMaximal

def pathEnd (a : ℝ) : List ℝ → ℝ
  | [] => a
  | b::l => pathEnd b l

theorem pathCost_nonneg (f : ℝ → ℝ) (a : ℝ) (l : List ℝ) : 0≤pathCost f a l := by
  induction l generalizing a with
  | nil => simp [pathCost]
  | cons b l ih => simp only [pathCost]; exact add_nonneg (abs_nonneg _) (ih b)

theorem pathCost_le_variationFromTo (f : ℝ → ℝ) (hf : BoundedVariationOn f univ)
    (a : ℝ) (l : List ℝ) (ho : pathOrdered a l) :
    pathCost f a l≤variationOnFromTo f univ a (pathEnd a l) := by
  induction l generalizing a with
  | nil => simp [pathCost,pathEnd,variationOnFromTo.self]
  | cons b l ih =>
    have h := variationOnFromTo.abs_sub_le_sub_of_le hf.locallyBoundedVariationOn
      (mem_univ a) (mem_univ a) (mem_univ b) ho.1
    have h' := ih b ho.2
    have he := variationOnFromTo.add hf.locallyBoundedVariationOn
      (mem_univ a) (mem_univ b) (mem_univ (pathEnd b l))
    simp only [pathCost,pathEnd]
    rw [variationOnFromTo.self,sub_zero] at h
    linarith

theorem pathCost_le_eVariation (f : ℝ → ℝ) (hf : BoundedVariationOn f univ)
    (a : ℝ) (l : List ℝ) (ho : pathOrdered a l) :
    pathCost f a l≤(eVariationOn f univ).toReal :=
  (pathCost_le_variationFromTo f hf a l ho).trans <|
    (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hf)

def sample (u : ℕ → ℝ) (i : ℕ) : ℕ → List ℝ
  | 0 => []
  | n+1 => u (i+1)::sample u (i+1) n

theorem sample_ordered (u : ℕ → ℝ) (hu : Monotone u) (i n : ℕ) :
    pathOrdered (u i) (sample u i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨hu (Nat.le_succ i), ih (i+1)⟩

theorem sample_cost (f : ℝ → ℝ) (u : ℕ → ℝ) (i n : ℕ) :
    pathCost f (u i) (sample u i n) =
      ∑ j ∈ Finset.range n, |f (u (i+j+1))-f (u (i+j))| := by
  induction n generalizing i with
  | zero => simp [pathCost,sample]
  | succ n ih =>
    rw [sample,pathCost,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [Nat.add_comm,Nat.add_left_comm]

theorem eVariation_le_of_pathCost (f : ℝ → ℝ) (V : ℝ)
    (hV : ∀ a l, pathOrdered a l → pathCost f a l≤V) :
    eVariationOn f univ ≤ ENNReal.ofReal V := by
  rw [eVariationOn]
  apply iSup_le
  intro p
  let u := p.2.1
  have hn := hV (u 0) (sample u 0 p.1) (sample_ordered u p.2.2.1 0 p.1)
  rw [sample_cost] at hn
  simp only [Nat.zero_add] at hn
  simp only [edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hn

theorem eVariation_le_of_pathComparison (f g : ℝ → ℝ) (hf : BoundedVariationOn f univ)
    (h : ∀ a l, pathOrdered a l → pathCost g a l≤(eVariationOn f univ).toReal) :
    eVariationOn g univ≤eVariationOn f univ := by
  rw [← ENNReal.ofReal_toReal hf]
  exact eVariation_le_of_pathCost g _ (by simpa only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] using h)

end StableMaximal
