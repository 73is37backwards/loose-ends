module
public import problems.kucheriaviy_log_density.lean.DistributionDefs
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Nat
open scoped PowerSeries

/-- A nonnegative real probability mass function. -/
def IsPMF (f : ℕ → ℝ) : Prop := (∀ n, 0 ≤ f n) ∧ HasSum f 1

def deltaZero : ℕ → ℝ := fun k => if k = 0 then 1 else 0
def expCoeff (a : ℝ) (k : ℕ) : ℝ := a ^ k / (k.factorial : ℝ)
def poissonPMF (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * expCoeff a k

/-- Normalized derangement counts, i.e. alternating partial sums of e^(-1). -/
def derangementRatio (k : ℕ) : ℝ := numDerangements k / (k.factorial : ℝ)

theorem derangementRatio_nonneg (k : ℕ) : 0 ≤ derangementRatio k := by
  unfold derangementRatio
  positivity

theorem derangementRatio_le_one (k : ℕ) : derangementRatio k ≤ 1 := by
  classical
  have hc : numDerangements k ≤ k.factorial := by
    rw [← card_derangements_fin_eq_numDerangements]
    have h := Fintype.card_le_of_injective
      (fun x : derangements (Fin k) => (x : Equiv.Perm (Fin k))) Subtype.val_injective
    simpa [Fintype.card_perm] using h
  unfold derangementRatio
  apply (div_le_iff₀ (by positivity)).2
  simpa using (show (numDerangements k : ℝ) ≤ k.factorial by exact_mod_cast hc)

@[simp] theorem derangementRatio_zero : derangementRatio 0 = 1 := by
  simp [derangementRatio]

@[simp] theorem derangementRatio_one : derangementRatio 1 = 0 := by
  simp [derangementRatio]

theorem derangementRatio_succ (k : ℕ) :
    derangementRatio (k+1) = derangementRatio k + expCoeff (-1) (k+1) := by
  have hr : (numDerangements (k+1) : ℝ) =
      (k+1 : ℝ) * (numDerangements k : ℝ) - (-1 : ℝ)^k := by
    exact_mod_cast numDerangements_succ k
  unfold derangementRatio expCoeff
  rw [hr, factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp [show (k.factorial : ℝ) ≠ 0 by positivity,
    show (k : ℝ)+1 ≠ 0 by positivity]
  ring

theorem derangementRatio_sum (k : ℕ) :
    derangementRatio k = ∑ j ∈ range (k+1), expCoeff (-1) j := by
  induction k with
  | zero => simp [expCoeff, derangementRatio_zero]
  | succ k ih => rw [derangementRatio_succ, sum_range_succ, ih]

theorem series_conv (f g : ℕ → ℝ) :
    PowerSeries.mk (conv f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [← Finset.Nat.sum_antidiagonal_swap (f:=fun ij : ℕ × ℕ => f ij.1 * g ij.2)]
  simp only [Prod.swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem conv_comm (f g : ℕ → ℝ) : conv f g = conv g f := by
  have h : PowerSeries.mk (conv f g) = PowerSeries.mk (conv g f) := by
    rw [series_conv, series_conv, mul_comm]
  funext n
  simpa using congrArg (PowerSeries.coeff n) h

theorem conv_assoc (f g h : ℕ → ℝ) : conv (conv f g) h = conv f (conv g h) := by
  have hh : PowerSeries.mk (conv (conv f g) h) =
      PowerSeries.mk (conv f (conv g h)) := by
    simp only [series_conv, mul_assoc]
  funext n
  simpa using congrArg (PowerSeries.coeff n) hh

theorem conv_deltaZero (f : ℕ → ℝ) : conv f deltaZero = f := by
  funext n
  unfold conv deltaZero
  rw [sum_eq_single 0]
  · simp
  · intro j hj hne
    simp [hne]
  · simp

theorem conv_deltaZero_left (f : ℕ → ℝ) : conv deltaZero f = f := by
  rw [conv_comm, conv_deltaZero]

theorem conv_smul (a b : ℝ) (f g : ℕ → ℝ) :
    conv (fun n => a * f n) (fun n => b * g n) = fun n => (a*b) * conv f g n := by
  funext n
  unfold conv
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

theorem series_expCoeff (a : ℝ) :
    PowerSeries.mk (expCoeff a) = PowerSeries.rescale a (PowerSeries.exp ℝ) := by
  ext n
  simp [PowerSeries.coeff_rescale, expCoeff, div_eq_mul_inv, mul_comm]

theorem conv_expCoeff (a b : ℝ) :
    conv (expCoeff a) (expCoeff b) = expCoeff (a+b) := by
  have h : PowerSeries.mk (conv (expCoeff a) (expCoeff b)) =
      PowerSeries.mk (expCoeff (a+b)) := by
    rw [series_conv, series_expCoeff, series_expCoeff, series_expCoeff,
      PowerSeries.exp_mul_exp_eq_exp_add]
  funext n
  simpa using congrArg (PowerSeries.coeff n) h

theorem expCoeff_zero : expCoeff 0 = deltaZero := by
  funext n
  cases n <;> simp [expCoeff, deltaZero]

theorem conv_poisson (a b : ℝ) :
    conv (poissonPMF a) (poissonPMF b) = poissonPMF (a+b) := by
  unfold poissonPMF
  rw [conv_smul, conv_expCoeff, ← Real.exp_add, ← neg_add]

theorem poisson_zero : poissonPMF 0 = deltaZero := by
  funext n
  simp [poissonPMF, show expCoeff 0 n = deltaZero n from congrFun expCoeff_zero n]

/-- The factor left over after removing the Poisson(q) from Geom(q). -/
def residualPMF (q : ℝ) (k : ℕ) : ℝ :=
  (1-q) * Real.exp q * q^k * derangementRatio k

theorem residual_conv (q : ℝ) :
    residualPMF q = fun n => Real.exp q * conv (geomPMF q) (expCoeff (-q)) n := by
  funext n
  unfold residualPMF conv geomPMF
  rw [derangementRatio_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold expCoeff
  have hp : q^n = q^(n-j)*q^j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [hp, neg_pow]
  ring

theorem poisson_residual_geom (q : ℝ) :
    conv (poissonPMF q) (residualPMF q) = geomPMF q := by
  rw [residual_conv]
  unfold poissonPMF
  rw [conv_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [one_mul]
  rw [← conv_assoc, conv_comm (expCoeff q) (geomPMF q), conv_assoc,
    conv_expCoeff, add_neg_cancel, expCoeff_zero, conv_deltaZero]

theorem poissonPMF_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ poissonPMF a n := by unfold poissonPMF expCoeff; positivity

theorem poissonPMF_hasSum (a : ℝ) : HasSum (poissonPMF a) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-a)) using 1
  · ext n
    simp [poissonPMF, expCoeff]
  · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]

theorem poissonPMF_isPMF {a : ℝ} (ha : 0 ≤ a) : IsPMF (poissonPMF a) :=
  ⟨poissonPMF_nonneg ha, poissonPMF_hasSum a⟩

theorem geomPMF_isPMF {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    IsPMF (geomPMF q) := by
  refine ⟨fun n => by unfold geomPMF; positivity, ?_⟩
  have hs := (hasSum_geometric_of_lt_one hq hq1).mul_left (1-q)
  change HasSum (fun n : ℕ => (1-q)*q^n) 1
  simpa [ne_of_gt (sub_pos.mpr hq1)] using hs

theorem conv_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (n : ℕ) : 0 ≤ conv f g n :=
  sum_nonneg fun _j _ => mul_nonneg (hf _) (hg _)

theorem conv_hasSum {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hfa : HasSum f a) (hgb : HasSum g b) : HasSum (conv f g) (a*b) := by
  have hs := hasSum_sum_range_mul_of_summable_norm
    (f:=g) (g:=f)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (hg _)] using hgb.summable)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (hf _)] using hfa.summable)
  rw [hfa.tsum_eq, hgb.tsum_eq, mul_comm b a] at hs
  change HasSum (fun n => ∑ j ∈ range (n+1), f (n-j)*g j) (a*b)
  simpa only [mul_comm (g _) (f _)] using hs

theorem conv_isPMF {f g : ℕ → ℝ} (hf : IsPMF f) (hg : IsPMF g) :
    IsPMF (conv f g) := by
  refine ⟨conv_nonneg hf.1 hg.1, ?_⟩
  simpa using conv_hasSum hf.1 hg.1 hf.2 hg.2

theorem residual_nonneg {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 ≤ residualPMF q n := by
  unfold residualPMF
  have := derangementRatio_nonneg n
  positivity

theorem residual_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    residualPMF q n ≤ (1-q) * Real.exp q * q^n := by
  unfold residualPMF
  simpa using mul_le_mul_of_nonneg_left (derangementRatio_le_one n)
    (show 0 ≤ (1-q) * Real.exp q * q^n by positivity)

theorem residual_summable {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (residualPMF q) := by
  apply Summable.of_nonneg_of_le (residual_nonneg hq hq1) (residual_le hq hq1)
  exact (summable_geometric_of_lt_one hq hq1).mul_left _

theorem residual_isPMF {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) : IsPMF (residualPMF q) := by
  refine ⟨residual_nonneg hq hq1, ?_⟩
  have h := conv_hasSum (poissonPMF_nonneg hq) (residual_nonneg hq hq1)
    (poissonPMF_hasSum q) (residual_summable hq hq1).hasSum
  rw [poisson_residual_geom, one_mul] at h
  have hs := h.unique (geomPMF_isPMF hq hq1).2
  rw [← hs]
  exact (residual_summable hq hq1).hasSum

@[simp] theorem residual_one (q : ℝ) : residualPMF q 1 = 0 := by
  simp [residualPMF, derangementRatio_one]

/-- Derangement residuals have uniformly quadratic first moments for q≤2/3. -/
def moment (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, (n : ℝ)*f n

def residualBound : ℝ := Real.exp (2/3) *
  ∑' n : ℕ, ((n : ℝ)+2) * (2/3 : ℝ)^n

theorem residualBound_nonneg : 0 ≤ residualBound := by
  unfold residualBound
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => by positivity)

theorem residual_moment_summable {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (n : ℝ) * residualPMF q n) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg n) (residual_nonneg hq hq1 n))
    (fun n => mul_le_mul_of_nonneg_left (residual_le hq hq1 n) (Nat.cast_nonneg n))
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1
    (r:=q) (by rwa [Real.norm_eq_abs, abs_of_nonneg hq])
  convert hs.mul_left ((1-q)*Real.exp q) using 1
  ext n
  simp only [pow_one]
  ring

theorem residual_moment_bound {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2/3) :
    moment (residualPMF q) ≤ residualBound * q^2 := by
  have hq1 : q < 1 := by linarith
  have hs := residual_moment_summable hq hq1
  unfold moment residualBound
  rw [← hs.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, residual_one,
    mul_zero, zero_mul, add_zero, zero_add]
  rw [mul_comm (Real.exp (2/3) * _) (q^2), ← tsum_mul_left, ← tsum_mul_left]
  have hsum : Summable (fun n : ℕ => ((n : ℝ)+2) * (2/3 : ℝ)^n) := by
    have hg := summable_geometric_of_lt_one (r:=(2/3:ℝ)) (by norm_num) (by norm_num)
    have hn := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1
      (r:=(2/3:ℝ)) (by norm_num [Real.norm_eq_abs])
    simpa [pow_one, add_mul] using hn.add (hg.mul_left 2)
  apply (hs.comp_injective (fun a b h => Nat.add_right_cancel h)).tsum_le_tsum
    _ ((hsum.mul_left (Real.exp (2/3))).mul_left (q^2))
  intro n
  change ((n+2:ℕ):ℝ)*residualPMF q (n+2) ≤ _
  push_cast
  have hpow : q^n ≤ (2/3 : ℝ)^n := pow_le_pow_left₀ hq hq2 _
  have he : Real.exp q ≤ Real.exp (2/3) := Real.exp_le_exp.mpr hq2
  have hr := residual_le hq hq1 (n+2)
  calc ((n : ℝ)+2)*residualPMF q (n+2)
      ≤ ((n : ℝ)+2)*((1-q)*Real.exp q*q^(n+2)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ q^2 * (Real.exp (2/3)*(((n : ℝ)+2)*(2/3 : ℝ)^n)) := by
      rw [pow_add]
      have h₁ : (1-q)*Real.exp q ≤ Real.exp (2/3) := by
        calc _ ≤ 1*Real.exp q := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ ≤ _ := by simpa using he
      have h₂ := mul_le_mul h₁ hpow (by positivity) (Real.exp_pos _).le
      calc _ = ((n:ℝ)+2)*q^2*((1-q)*Real.exp q*q^n) := by ring
        _ ≤ ((n:ℝ)+2)*q^2*(Real.exp (2/3)*(2/3 : ℝ)^n) :=
            mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by ring

end
end Kucheriaviy.WeightedSperner
