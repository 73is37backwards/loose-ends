module

public import problems.pure_sparse_gapsets_growth.lean.DominantAsymptotic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


open Real Filter Finset
open scoped Topology
namespace GapsetGrowth

/-- The cumulative count ratio also converges; this is the second column of
Almeida Filho–Bernardini's table of empirical ratios. -/
theorem cumulative_ratio_of_error (g : ℕ → ℝ) (C : ℝ) (hC : 0≤C)
    (h : Tendsto (fun n => g n/alpha^n) atTop (𝓝 (1/Real.sqrt 2)))
    (herr : ∀ n, |g n-alpha^n/Real.sqrt 2|≤C*(50/21:ℝ)^n) :
    Tendsto (fun n => (∑ i∈range (n+1),g i)/g n) atTop (𝓝 (1+1/Real.sqrt 2)) := by
  let c : ℝ := 1/Real.sqrt 2
  let μ : ℝ := 50/21
  let T : ℕ→ℝ := fun n => ∑ i∈range (n+1),g i
  let D : ℕ→ℝ := fun n => c*(∑ i∈range (n+1),alpha^i)
  have hα : 0<alpha := by linarith [alpha_gt_two]
  have hα1 : 1<alpha := by linarith [alpha_gt_two]
  have hc : c≠0 := by dsimp [c]; positivity
  have hμ : 1<μ := by norm_num [μ]
  have hμa : μ<alpha := by
    unfold μ alpha
    have hh : (29/21:ℝ)<Real.sqrt 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
    linarith
  have hr : |μ/alpha|<1 := by rw [abs_of_pos (by positivity),div_lt_one hα]; exact hμa
  have he (n : ℕ) : |T n-D n| ≤ C*μ^(n+1)/(μ-1) := by
    have hsum : T n-D n = ∑ i∈range (n+1), (g i-alpha^i/Real.sqrt 2) := by
      dsimp [T,D,c]; rw [sum_sub_distrib,mul_sum]
      congr 1; apply sum_congr rfl; intro i _; ring
    rw [hsum]
    calc
      _ ≤ ∑ i∈range (n+1), |g i-alpha^i/Real.sqrt 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈range (n+1), C*μ^i := sum_le_sum (fun i _=>herr i)
      _ = C*(μ^(n+1)-1)/(μ-1) := by rw [←mul_sum,geom_sum_eq (ne_of_gt hμ)]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith [pow_nonneg (by positivity : 0≤μ) (n+1)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (C*μ/(μ-1))
  have hzero : Tendsto (fun n : ℕ => T n/alpha^n-D n/alpha^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n => (C*μ/(μ-1))*(μ/alpha)^n)
    · intro n
      rw [Real.norm_eq_abs,←sub_div,abs_div,abs_of_pos (pow_pos hα _)]
      apply (div_le_div_of_nonneg_right (he n) (by positivity)).trans_eq
      rw [pow_succ,div_pow]
      simp only [μ,div_pow]
      ring
    · simpa using ht
  have hi : |1/alpha|<1 := by rw [abs_of_pos (by positivity),div_lt_one hα]; exact hα1
  have hD : Tendsto (fun n => D n/alpha^n) atTop (𝓝 (c*alpha/(alpha-1))) := by
    have hconst : Tendsto (fun _ : ℕ => alpha) atTop (𝓝 alpha) := tendsto_const_nhds
    have hlim := (hconst.sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hi)).const_mul c
    have hlim' := hlim.div_const (alpha-1)
    have heq : (fun n => D n/alpha^n) = (fun n => c*(alpha-(1/alpha)^n)/(alpha-1)) := by
      funext n
      dsimp [D]
      rw [geom_sum_eq (ne_of_gt hα1),pow_succ,div_pow,one_pow]
      field_simp [ne_of_gt hα, ne_of_gt (sub_pos.mpr hα1),pow_ne_zero _ (ne_of_gt hα)]
    rw [heq]
    simpa using hlim'
  have hs := hzero.add hD
  have hT : Tendsto (fun n => T n/alpha^n) atTop (𝓝 (c*alpha/(alpha-1))) := by
    simpa using hs
  have hz := hT.div h hc
  have hfun : (fun n => (T n/alpha^n)/(g n/alpha^n)) = (fun n => T n/g n) := by
    funext n
    by_cases hz : g n=0
    · simp [hz]
    · field_simp [ne_of_gt hα, pow_ne_zero _ (ne_of_gt hα),hz]
  change Tendsto (fun n => (T n/alpha^n)/(g n/alpha^n)) atTop (𝓝 ((c*alpha/(alpha-1))/c)) at hz
  rw [hfun] at hz
  have hconst : (c*alpha/(alpha-1))/c=1+1/Real.sqrt 2 := by
    unfold alpha
    field_simp [hc, show Real.sqrt 2≠0 by positivity]
    ring
  rw [hconst] at hz
  exact hz

#print axioms cumulative_ratio_of_error
end GapsetGrowth
