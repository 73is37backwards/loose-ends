module
public import problems.kucheriaviy_log_density.lean.PoissonResidual
public import problems.kucheriaviy_log_density.lean.GeometricRankNormalization
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Nat

def MomentFinite (f : ℕ → ℝ) : Prop := Summable (fun n : ℕ => (n : ℝ)*f n)

theorem moment_nonneg {f : ℕ → ℝ} (hf : IsPMF f) :
    0 ≤ moment f := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) (hf.1 n)

theorem deltaZero_isPMF : IsPMF deltaZero := by
  refine ⟨?_, ?_⟩
  · intro n
    by_cases h : n = 0 <;> simp [deltaZero, h]
  · change HasSum (fun n : ℕ => if n=0 then (1:ℝ) else 0) 1
    exact hasSum_ite_eq (0:ℕ) (1:ℝ)

theorem deltaZero_moment (n : ℕ) : (n : ℝ) * deltaZero n = 0 := by
  by_cases h : n = 0 <;> simp [deltaZero, h]

theorem deltaZero_MomentFinite : MomentFinite deltaZero := by
  unfold MomentFinite
  simp [deltaZero_moment]

theorem moment_deltaZero : moment deltaZero = 0 := by
  unfold moment
  simp [deltaZero_moment]

theorem conv_moment_hasSum {f g : ℕ → ℝ} (hf : IsPMF f) (hg : IsPMF g)
    (hmf : MomentFinite f) (hmg : MomentFinite g) :
    HasSum (fun n : ℕ => (n : ℝ)*conv f g n) (moment f+moment g) := by
  have hfn : ∀ n : ℕ, (0:ℝ) ≤ (n:ℝ)*f n :=
    fun n => mul_nonneg (Nat.cast_nonneg _) (hf.1 _)
  have hgn : ∀ n : ℕ, (0:ℝ) ≤ (n:ℝ)*g n :=
    fun n => mul_nonneg (Nat.cast_nonneg _) (hg.1 _)
  have h₁ := conv_hasSum hfn hg.1 hmf.hasSum hg.2
  have h₂ := conv_hasSum hf.1 hgn hf.2 hmg.hasSum
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  convert h₁.add h₂ using 1
  funext n
  unfold conv
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Nat.cast_sub hj']
  ring
  rfl

theorem conv_MomentFinite {f g : ℕ → ℝ} (hf : IsPMF f) (hg : IsPMF g)
    (hmf : MomentFinite f) (hmg : MomentFinite g) : MomentFinite (conv f g) :=
  (conv_moment_hasSum hf hg hmf hmg).summable

theorem moment_conv {f g : ℕ → ℝ} (hf : IsPMF f) (hg : IsPMF g)
    (hmf : MomentFinite f) (hmg : MomentFinite g) :
    moment (conv f g) = moment f + moment g :=
  (conv_moment_hasSum hf hg hmf hmg).tsum_eq

/-- All finite products of geometrical variables split into one Poisson and
an independent residual with first moment controlled by the sum of squares. -/
theorem normalizedRank_poisson_residual {d : ℕ} (q : Fin d → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq2 : ∀ i, q i ≤ 2/3) :
    ∃ R : ℕ → ℝ, IsPMF R ∧ MomentFinite R ∧
      moment R ≤ residualBound * ∑ i, (q i)^2 ∧
      normalizedRank q = conv (poissonPMF (∑ i,q i)) R := by
  induction d with
  | zero =>
    refine ⟨deltaZero,deltaZero_isPMF,deltaZero_MomentFinite,?_,?_⟩
    · simp [moment_deltaZero]
    · ext n
      simp [normalizedRank_zero, deltaZero, poisson_zero, conv_deltaZero]
  | succ d ih =>
    obtain ⟨R,hR,hmR,hb,he⟩ :=
      ih (Fin.tail q) (fun i => hq0 i.succ) (fun i => hq2 i.succ)
    have hq1 : ∀ i, q i < 1 := fun i => by have := hq2 i; linarith
    have hR₀ := residual_isPMF (hq0 0) (hq1 0)
    have hmR₀ := residual_moment_summable (hq0 0) (hq1 0)
    refine ⟨conv R (residualPMF (q 0)), conv_isPMF hR hR₀,
      conv_MomentFinite hR hR₀ hmR hmR₀, ?_, ?_⟩
    · rw [moment_conv hR hR₀ hmR hmR₀, Fin.sum_univ_succ, mul_add]
      have h := add_le_add hb (residual_moment_bound (hq0 0) (hq2 0))
      simpa [Fin.tail, add_comm] using h
    · have hcons : normalizedRank q = conv (normalizedRank (Fin.tail q)) (geomPMF (q 0)) :=
        funext (normalizedRank_cons q hq1)
      have hperm (a b c d : ℕ → ℝ) : conv (conv a b) (conv c d) = conv (conv a c) (conv b d) := by
        have hp : PowerSeries.mk (conv (conv a b) (conv c d)) =
            PowerSeries.mk (conv (conv a c) (conv b d)) := by
          simp only [series_conv]
          ac_rfl
        funext n
        simpa using congrArg (PowerSeries.coeff n) hp
      rw [hcons, he, ← poisson_residual_geom (q 0), hperm, conv_poisson, Fin.sum_univ_succ]
      simp only [Fin.tail, add_comm]

end
end Kucheriaviy.WeightedSperner
