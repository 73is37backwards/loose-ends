module
public import problems.dense_cyclic_sums.lean.CayleyClusters
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

/-- Ceiling bound on the number of labels heavier than h times the ambient size. -/
def thresholdK (h : ℝ) : ℕ := ⌈1/h⌉₊

/-- Choose the next threshold after fixing the preceding cluster bound. -/
def nextThreshold (C η κ h : ℝ) : ℝ :=
  let B : ℝ := clusterBound (thresholdK h) η
  min (h/2) (min (η/((B+1)*(C+1)))
    (min (η^4/((B+1)*(C+1))) (κ*η^2/(2*(C+1)))))

theorem nextThreshold_bounds {C η κ h : ℝ}
    (hC:0≤C) (hη:0<η) (hκ:0<κ) (hh:0<h) :
    0<nextThreshold C η κ h ∧ nextThreshold C η κ h<h ∧
    (clusterBound (thresholdK h) η:ℝ)*C*nextThreshold C η κ h≤η ∧
    (clusterBound (thresholdK h) η:ℝ)*C*nextThreshold C η κ h/η^2≤η^2 ∧
    C*nextThreshold C η κ h/η^2<κ := by
  let B : ℝ := clusterBound (thresholdK h) η
  let l := nextThreshold C η κ h
  have hb : 0≤B := by positivity
  have hB : 0<(B+1)*(C+1) := by positivity
  have hl : 0<l := by
    unfold l nextThreshold
    dsimp
    positivity
  have hlt : l≤h/2 := by unfold l nextThreshold; dsimp; exact min_le_left _ _
  have h1 : l≤η/((B+1)*(C+1)) := by
    unfold l nextThreshold B; dsimp
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h2 : l≤η^4/((B+1)*(C+1)) := by
    unfold l nextThreshold B; dsimp
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : l≤κ*η^2/(2*(C+1)) := by
    unfold l nextThreshold; dsimp
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBC : B*C≤(B+1)*(C+1) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hBC hl.le
  have hprod1 : B*C*l≤η := by
    have H := (le_div_iff₀ hB).mp h1
    nlinarith
  have hprod2 : B*C*l≤η^4 := by
    have H := (le_div_iff₀ hB).mp h2
    nlinarith
  have hprod3 : C*l/η^2<κ := by
    apply (div_lt_iff₀ (sq_pos_of_pos hη)).mpr
    have H := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp h3
    have H' : 0 < 2*l := by positivity
    nlinarith
  refine ⟨hl,lt_of_le_of_lt hlt (by linarith),hprod1,?_,hprod3⟩
  apply (div_le_iff₀ (sq_pos_of_pos hη)).mpr
  change B*C*l≤η^2*η^2
  nlinarith [hprod2, show η^2*η^2=η^4 by ring]

/-- A fixed sequence of descending thresholds; it is chosen before the ambient
group or multiplicity function is specified. -/
def thresholdSequence (C η κ : ℝ) : ℕ→ℝ
  | 0 => 1
  | n+1 => nextThreshold C η κ (thresholdSequence C η κ n)

theorem thresholdSequence_pos {C η κ : ℝ} (hC:0≤C) (hη:0<η)
    (hκ:0<κ) (j:ℕ) : 0<thresholdSequence C η κ j := by
  induction j with
  | zero => norm_num [thresholdSequence]
  | succ j ih =>
    exact (nextThreshold_bounds hC hη hκ ih).1

theorem thresholdSequence_strictAnti {C η κ : ℝ} (hC:0≤C) (hη:0<η)
    (hκ:0<κ) : StrictAnti (thresholdSequence C η κ) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  exact (nextThreshold_bounds hC hη hκ (thresholdSequence_pos hC hη hκ j)).2.1

/-- A large enough size for the three asymptotic rounding errors at one fixed
threshold. The extra 1 makes the required codegree inequality strict. -/
def roundingSize (K B:ℕ) (C η κ:ℝ) : ℕ :=
  ⌈(K:ℝ)^2*B/η^2+C^2*(4*B+1)/η^6+C/(κ*η^2)+1⌉₊

theorem roundingSize_bounds {K B n:ℕ} {C η κ:ℝ}
    (hC:0≤C) (hη:0<η) (hκ:0<κ) (hn:roundingSize K B C η κ≤n) :
    0<n ∧ (K:ℝ)*Real.sqrt ((B:ℝ)*n)≤η*n ∧
    C*Real.sqrt ((4*(B:ℝ)+1)/n)/η^2≤η ∧ C/((n:ℝ)*η^2)<κ := by
  unfold roundingSize at hn
  have htotal : (K:ℝ)^2*B/η^2+C^2*(4*B+1)/η^6+C/(κ*η^2)+1≤(n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have ha : 0≤(K:ℝ)^2*B/η^2 := by positivity
  have hb : 0≤C^2*(4*(B:ℝ)+1)/η^6 := by positivity
  have hc : 0≤C/(κ*η^2) := by positivity
  have hnR : 0<(n:ℝ) := by linarith
  have hnN : 0<n := by exact_mod_cast hnR
  have h1 : (K:ℝ)^2*B≤(n:ℝ)*η^2 := (div_le_iff₀ (by positivity)).mp (by linarith)
  have h2 : C^2*(4*(B:ℝ)+1)≤(n:ℝ)*η^6 := (div_le_iff₀ (by positivity)).mp (by linarith)
  have h3 : C<(n:ℝ)*(κ*η^2) := (div_lt_iff₀ (by positivity)).mp (by linarith)
  refine ⟨hnN,?_,?_,?_⟩
  · have hs : ((K:ℝ)*Real.sqrt ((B:ℝ)*n))^2≤(η*n)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right h1 hnR.le]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs
  · apply (div_le_iff₀ (by positivity)).mpr
    have hs : (C*Real.sqrt ((4*(B:ℝ)+1)/n))^2≤(η*η^2)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      have hh : C^2*((4*(B:ℝ)+1)/n) = C^2*(4*(B:ℝ)+1)/n := by ring
      rw [hh]
      apply (div_le_iff₀ hnR).mpr
      nlinarith [h2]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs
  · exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

end DenseCyclicSums
