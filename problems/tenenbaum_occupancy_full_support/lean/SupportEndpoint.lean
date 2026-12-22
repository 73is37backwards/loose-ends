module

public import problems.tenenbaum_occupancy_full_support.lean.TailProbability
public import Mathlib.Probability.CDF

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Occupancy
open scoped ENNReal Topology
namespace OccupancySupport
noncomputable section

/-- It suffices that every finite-core value belongs to the support and
that those values are dense in [0,1]. -/
theorem fullSupport_of_dense_values (μ:Measure ℝ)
    (hfinite:∀ n:ℕ,0<n → ∀ ε:ℝ,0<ε → 0<μ (Ioo (occupancy n-ε) (occupancy n+ε)))
    (hdense:∀ x∈Ioo (0:ℝ) 1,∀ ε:ℝ,0<ε → ∃ n:ℕ,0<n ∧ |occupancy n-x|<ε) :
    ∀ a b:ℝ,0≤a → b≤1 → a<b → 0<μ (Ioo a b) := by
  intro a b ha hb hab
  let x:ℝ := (a+b)/2
  let ε:ℝ := (b-a)/4
  have hx : x∈Ioo (0:ℝ) 1 := ⟨by dsimp [x];linarith,by dsimp [x];linarith⟩
  have hε:0<ε := by dsimp [ε];linarith
  obtain ⟨n,hn,hN⟩:=hdense x hx ε hε
  obtain ⟨hl,hu⟩:=abs_lt.mp hN
  have hsub : Ioo (occupancy n-ε) (occupancy n+ε)⊆Ioo a b := by
    intro t ht
    dsimp [x,ε] at hl hu ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (hfinite n hn ε hε).trans_le (measure_mono hsub)

/-- Full support on the unit interval implies strict monotonicity of the CDF
there, including both endpoints. -/
theorem cdf_strictMono_of_fullSupport (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ a b:ℝ,0≤a → b≤1 → a<b → 0<μ (Ioo a b)) :
    StrictMonoOn (cdf μ : ℝ→ℝ) (Icc 0 1) := by
  intro a ha b hb hab
  have hp := h a b ha.1 hb.2 hab
  have hI : μ.real (Ioc a b)>0 := by
    have H := hp.trans_le (measure_mono (Ioo_subset_Ioc_self : Ioo a b⊆Ioc a b))
    exact ENNReal.toReal_pos H.ne' (measure_ne_top _ _)
  have he : Iic b \ Iic a = Ioc a b := by ext x; simp [and_comm]
  have H := measureReal_sdiff (μ:=μ) (Iic_subset_Iic.mpr hab.le) (measurableSet_Iic (a:=a))
  rw [he,←cdf_eq_real,←cdf_eq_real] at H
  linarith

#print axioms fullSupport_of_dense_values
#print axioms cdf_strictMono_of_fullSupport
end
end OccupancySupport
