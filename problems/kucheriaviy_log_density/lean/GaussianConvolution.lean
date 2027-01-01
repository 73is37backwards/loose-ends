module
public import problems.kucheriaviy_log_density.lean.RankExtend
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology

theorem geomPMF_nonneg' {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    0 ≤ geomPMF r j := by
  unfold geomPMF
  positivity

theorem geomPMF_hasSum_one' {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (geomPMF r) 1 := by
  have hh := (hasSum_geometric_of_lt_one hr hr').mul_left (1-r)
  have hval : (1-r)*(1-r)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hr'))
  change HasSum (fun i : ℕ => (1-r)*r^i) 1
  rwa [hval] at hh

theorem conv_reflect' (f g : ℕ → ℝ) (k : ℕ) :
    conv f g k = ∑ j ∈ Finset.range (k+1), f j * g (k-j) := by
  unfold conv
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : k - (k + 1 - 1 - j) = j := by omega
  rw [he]
  simp

/-- Uniform upper bound in the small geometric parameter regime. -/
theorem conv_geom_le_epsilon (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hfs : HasSum f 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) :
    conv f (geomPMF r) k ≤ 1-r := by
  rw [conv_reflect']
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), f j * (1-r) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hf j)
      unfold geomPMF
      exact mul_le_of_le_one_right (sub_nonneg.mpr hr'.le)
        (pow_le_one₀ hr hr'.le)
    _ = (∑ j ∈ Finset.range (k+1), f j) * (1-r) := by rw [Finset.sum_mul]
    _ ≤ 1-r := by
      calc
        _ ≤ 1 * (1-r) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr'.le)
          simpa [hfs.tsum_eq] using hfs.summable.sum_le_tsum (Finset.range (k+1))
            (fun i _ => hf i)
        _ = 1-r := by ring

/-- A finite good window of input ranks gives a robust lower bound. -/
theorem conv_geom_lower_window (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (k : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ k)
    {d : ℝ} (hd : ∀ j ∈ S, (1-r) * (k-j : ℕ) ≤ d) :
    (1-r)*(1-d)*(∑ j ∈ S, f j) ≤ conv f (geomPMF r) k := by
  rw [conv_reflect']
  calc
    _ = ∑ j ∈ S, f j * ((1-r)*(1-d)) := by rw [← Finset.sum_mul]; ring
    _ ≤ ∑ j ∈ S, f j * geomPMF r (k-j) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hf j)
      unfold geomPMF
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr')
      have hb := one_add_mul_sub_le_pow (a := r) (by linarith) (k-j)
      linarith [hd j hj]
    _ ≤ ∑ j ∈ Finset.range (k+1), f j * geomPMF r (k-j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hS j hj))
      · intro j _ _
        exact mul_nonneg (hf j) (geomPMF_nonneg' hr hr' _)

def geomKernel (g : ℝ → ℝ) (r σ y : ℝ) : ℝ :=
  ∑' j : ℕ, geomPMF r j * g (y - (j:ℝ)/σ)

def expKernel (g : ℝ → ℝ) (b y : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, exp (-t) * g (y-b*t)

theorem geomKernel_summable {g : ℝ → ℝ} {M r σ y : ℝ}
    (hg : ∀ x, |g x| ≤ M) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun j : ℕ => geomPMF r j * g (y-(j:ℝ)/σ)) := by
  apply ((geomPMF_hasSum_one' hr hr').summable.mul_right M).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (geomPMF_nonneg' hr hr'.le j)]
  exact mul_le_mul_of_nonneg_left (hg _) (geomPMF_nonneg' hr hr'.le j)

theorem expKernel_integrable {g : ℝ → ℝ} {M b y : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    IntegrableOn (fun t : ℝ => exp (-t) * g (y-b*t)) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).mul_const M).mono'
  · exact (by fun_prop : Continuous (fun t : ℝ => exp (-t)*g (y-b*t))).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le

theorem expKernel_zero {g : ℝ → ℝ} (y : ℝ) : expKernel g 0 y = g y := by
  unfold expKernel
  simp only [zero_mul, sub_zero, integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

theorem exp_first_moment_integrable :
    IntegrableOn (fun t : ℝ => exp (-t)*t) (Ioi 0) := by
  simpa [Real.rpow_one, mul_comm] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num))

theorem exp_first_moment :
    (∫ t : ℝ in Ioi 0, exp (-t)*t) = 1 := by
  have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
  rw [show (2:ℝ)-1=1 by norm_num] at h
  simp only [Real.rpow_one] at h
  rw [← h, show (2:ℝ) = (1:ℕ)+1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num


/-- Integrating the Lipschitz bound against Exp(1) gives a uniform parameter bound. -/
theorem expKernel_parameter_bound {g : ℝ → ℝ} {M L b c y : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) :
    |expKernel g b y - expKernel g c y| ≤ L*|b-c| := by
  let f : ℝ → ℝ := fun t => exp (-t) * g (y-b*t)
  let h : ℝ → ℝ := fun t => exp (-t) * g (y-c*t)
  let major : ℝ → ℝ := fun t => (exp (-t)*t)*(L*|b-c|)
  have hf : IntegrableOn f (Ioi 0) := expKernel_integrable hg hM
  have hh : IntegrableOn h (Ioi 0) := expKernel_integrable hg hM
  have hm : IntegrableOn major (Ioi 0) := exp_first_moment_integrable.mul_const _
  have hp : ∀ t ∈ Ioi (0:ℝ), |f t - h t| ≤ major t := by
    intro t ht
    dsimp [f,h,major]
    rw [← mul_sub, abs_mul, abs_of_nonneg (exp_pos _).le]
    have h₁ := hL (y-b*t) (y-c*t)
    rw [show y-b*t-(y-c*t) = (c-b)*t by ring, abs_mul,
      abs_of_nonneg (mem_Ioi.mp ht).le, abs_sub_comm c b] at h₁
    calc
      _ ≤ exp (-t)*(L*(|b-c| * t)) := mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
      _ = _ := by ring
  unfold expKernel
  change |(∫ t in Ioi 0, f t) - ∫ t in Ioi 0, h t| ≤ _
  rw [← integral_sub hf hh]
  calc
    _ ≤ ∫ t in Ioi 0, |f t - h t| := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) (f-h))
    _ ≤ ∫ t in Ioi 0, major t := by
      apply setIntegral_mono_on (hf.sub hh).abs hm measurableSet_Ioi
      exact hp
    _ = _ := by simp [major, integral_mul_const, exp_first_moment]

/-- Exponential partition exactly represents a geometric distribution. -/
def expCell (a : ℝ) (j : ℕ) : Set ℝ :=
  Ioc (a*(j:ℝ)) (a*((j:ℝ)+1))

theorem expCell_pairwise {a : ℝ} (ha : 0 < a) :
    Pairwise (fun i j => Disjoint (expCell a i) (expCell a j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  simp only [expCell, mem_Ioc] at hxi hxj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h' ha.le]
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h' ha.le]

theorem expCell_cover {a : ℝ} (ha : 0 < a) :
    (⋃ j : ℕ, expCell a j) = Ioi 0 := by
  ext t
  simp only [Set.mem_iUnion, expCell, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨j,hj,hj'⟩
    exact lt_of_le_of_lt (by positivity : 0 ≤ a * (j:ℝ)) hj
  · intro ht
    have hex : ∃ n : ℕ, t ≤ a*(n:ℝ) := by
      obtain ⟨n,hn⟩ := exists_nat_gt (t/a)
      exact ⟨n, by nlinarith [(div_lt_iff₀ ha).mp hn]⟩
    let m := Nat.find hex
    have hm : t ≤ a*(m:ℝ) := Nat.find_spec hex
    have hm0 : m ≠ 0 := by
      intro he
      simp [he] at hm
      linarith
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    refine ⟨j, ?_, ?_⟩
    · have hlt : j < Nat.find hex := by change j < m; omega
      exact lt_of_not_ge (Nat.find_min hex hlt)
    · simpa [hj, Nat.cast_succ] using hm

theorem expCell_mass {r : ℝ} (hr : 0 < r) (hr' : r < 1) (j : ℕ) :
    (∫ t : ℝ in expCell (-log r) j, exp (-t)) = geomPMF r j := by
  have ha : 0 < -log r := neg_pos.mpr (log_neg hr hr')
  have hab : (-log r)*(j:ℝ) ≤ (-log r)*((j:ℝ)+1) := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith
  rw [expCell, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_Ioi _) hab,
    integral_exp_neg_Ioi, integral_exp_neg_Ioi]
  have h₁ : exp (-((-log r)*(j:ℝ))) = r^j := by
    rw [show -((-log r)*(j:ℝ)) = (j:ℝ)*log r by ring,
      exp_nat_mul, exp_log hr]
  have h₂ : exp (-((-log r)*((j:ℝ)+1))) = r^(j+1) := by
    rw [show -((-log r)*((j:ℝ)+1)) = ((j:ℝ)+1)*log r by ring,
      add_mul, exp_add, one_mul, exp_nat_mul, exp_log hr, pow_succ]
  rw [h₁,h₂,geomPMF,pow_succ]
  ring

/-- Uniform discretization error in replacing a geometric variable by an
exponential variable, measured on the scale σ. -/
theorem geomKernel_expKernel_bound {g : ℝ → ℝ} {M L r σ y : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|)
    (hL0 : 0 ≤ L) (hr : 0 < r) (hr' : r < 1) (hσ : 0 < σ) :
    |geomKernel g r σ y - expKernel g (1/((-log r)*σ)) y| ≤ L/σ := by
  let a := -log r
  let b := 1/(a*σ)
  let F : ℝ → ℝ := fun t => exp (-t)*g (y-b*t)
  have ha : 0 < a := neg_pos.mpr (log_neg hr hr')
  have hb : 0 < b := by dsimp [b]; positivity
  have hfi : IntegrableOn F (Ioi 0) := expKernel_integrable hg hM
  have hsum : HasSum (fun j => ∫ t in expCell a j, F t)
      (expKernel g b y) := by
    have hh := hasSum_integral_iUnion (s := expCell a) (f := F)
      (fun j : ℕ => measurableSet_Ioc) (expCell_pairwise ha) (by rwa [expCell_cover ha])
    simpa [expCell_cover ha, expKernel, F] using hh
  have hs : HasSum (fun j : ℕ => geomPMF r j * g (y-(j:ℝ)/σ))
      (geomKernel g r σ y) := (geomKernel_summable hM hr.le hr').hasSum
  have hbound : ∀ j : ℕ, |geomPMF r j * g (y-(j:ℝ)/σ) -
      ∫ t in expCell a j, F t| ≤ geomPMF r j * (L/σ) := by
    intro j
    let C : ℝ → ℝ := fun t => exp (-t)*g (y-(j:ℝ)/σ)
    let E : ℝ → ℝ := fun t => exp (-t)*(L/σ)
    have hsub : expCell a j ⊆ Ioi 0 := by
      intro x hx
      exact lt_of_le_of_lt (by positivity : 0 ≤ a*(j:ℝ)) hx.1
    have hC₀ : IntegrableOn C (Ioi 0) := (integrableOn_exp_neg_Ioi 0).mul_const (g (y-(j:ℝ)/σ))
    have hC : IntegrableOn C (expCell a j) := hC₀.mono_set hsub
    have hF : IntegrableOn F (expCell a j) := hfi.mono_set hsub
    have hE₀ : IntegrableOn E (Ioi 0) := (integrableOn_exp_neg_Ioi 0).mul_const (L/σ)
    have hE : IntegrableOn E (expCell a j) := hE₀.mono_set hsub
    have hmass : (∫ t in expCell a j, exp (-t)) = geomPMF r j :=
      expCell_mass hr hr' j
    have hCeq : (∫ t in expCell a j, C t) = geomPMF r j * g (y-(j:ℝ)/σ) := by
      simp only [C, integral_mul_const, hmass]
    rw [← hCeq, ← integral_sub hC hF]
    calc
      _ ≤ ∫ t in expCell a j, |C t - F t| := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using
          (norm_integral_le_integral_norm (μ := volume.restrict (expCell a j)) (C-F))
      _ ≤ ∫ t in expCell a j, E t := by
        apply setIntegral_mono_on (hC.sub hF).abs hE measurableSet_Ioc
        intro t ht
        have hdist : |(y-(j:ℝ)/σ)-(y-b*t)| ≤ 1/σ := by
          have ht₁ := ht.1
          have ht₂ := ht.2
          have hh₁ : 0 ≤ b*t-(j:ℝ)/σ := by
            dsimp [b]
            field_simp [ne_of_gt ha, ne_of_gt hσ]
            nlinarith
          have hh₂ : b*t-(j:ℝ)/σ ≤ 1/σ := by
            dsimp [b]
            field_simp [ne_of_gt ha, ne_of_gt hσ]
            nlinarith
          rw [show (y-(j:ℝ)/σ)-(y-b*t) = b*t-(j:ℝ)/σ by ring,
            abs_of_nonneg hh₁]
          exact hh₂
        dsimp [C,F,E]
        rw [← mul_sub, abs_mul, abs_of_nonneg (exp_pos _).le]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        calc
          _ ≤ L * |(y-(j:ℝ)/σ)-(y-b*t)| := hL _ _
          _ ≤ L*(1/σ) := mul_le_mul_of_nonneg_left hdist hL0
          _ = L/σ := by ring
      _ = _ := by simp [E, integral_mul_const, hmass]
  have hsmajor := (geomPMF_hasSum_one' hr.le hr').mul_right (L/σ)
  have hh := (hs.sub hsum).norm_le_of_bounded hsmajor (fun j => by
    simpa only [Real.norm_eq_abs] using hbound j)
  simpa only [Real.norm_eq_abs, one_mul] using hh


theorem rankExtend_sub {f : ℕ → ℝ} {k j : ℕ} (hj : j ≤ k) :
    rankExtend f ((k:ℤ)-(j:ℤ)) = f (k-j) := by
  simp [rankExtend, hj]

theorem rankExtend_sub_neg {f : ℕ → ℝ} {k j : ℕ} (hj : k < j) :
    rankExtend f ((k:ℤ)-(j:ℤ)) = 0 := by
  simp [rankExtend,not_le.mpr hj]

/-- Passing a uniform local limit estimate through the exact finite convolution
costs no more than its original uniform error. -/
theorem localLimit_geomKernel_bound {f : ℕ → ℝ} {g : ℝ → ℝ}
    {M r μ σ E : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) (_hσ : 0 < σ)
    (hLLT : ∀ k : ℤ, |σ * rankExtend f k - g (((k:ℝ)-μ)/σ)| ≤ E)
    (k : ℕ) :
    |σ * conv f (geomPMF r) k - geomKernel g r σ (((k:ℝ)-μ)/σ)| ≤ E := by
  let F : ℕ → ℝ := fun j => geomPMF r j * (σ*rankExtend f ((k:ℤ)-(j:ℤ)))
  let G : ℕ → ℝ := fun j => geomPMF r j * g (((k:ℝ)-μ)/σ-(j:ℝ)/σ)
  have hFs : HasSum F (σ*conv f (geomPMF r) k) := by
    have hF0 : ∀ j ∉ Finset.range (k+1), F j = 0 := by
      intro j hj
      have hj' : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      simp [F, rankExtend_sub_neg hj']
    have hsum : ∑ j ∈ Finset.range (k+1), F j = σ*conv f (geomPMF r) k := by
      unfold conv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [F,rankExtend_sub hj']
      ring
    exact hsum ▸ (hasSum_sum_of_ne_finset_zero hF0)
  have hGs : HasSum G (geomKernel g r σ (((k:ℝ)-μ)/σ)) :=
    (geomKernel_summable hM hr hr').hasSum
  have hnorm : ∀ j, ‖F j-G j‖ ≤ geomPMF r j*E := by
    intro j
    rw [Real.norm_eq_abs]
    dsimp [F,G]
    rw [← mul_sub, abs_mul, abs_of_nonneg (geomPMF_nonneg' hr hr'.le j)]
    apply mul_le_mul_of_nonneg_left _ (geomPMF_nonneg' hr hr'.le j)
    convert hLLT ((k:ℤ)-(j:ℤ)) using 1
    push_cast
    ring
  have hmajor := (geomPMF_hasSum_one' hr hr').mul_right E
  simpa only [Real.norm_eq_abs, one_mul] using (hFs.sub hGs).norm_le_of_bounded hmajor hnorm

/-- Uniform local profile comparison, for any fixed limit reciprocal rate b₀.
With L the global Lipschitz bound, this gives an explicit error budget. -/
theorem localLimit_expKernel_bound {f : ℕ → ℝ} {g : ℝ → ℝ}
    {M L r μ σ E b₀ : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) (hL0 : 0 ≤ L)
    (hr : 0 < r) (hr' : r < 1) (hσ : 0 < σ)
    (hLLT : ∀ k : ℤ, |σ * rankExtend f k - g (((k:ℝ)-μ)/σ)| ≤ E)
    (k : ℕ) :
    |σ * conv f (geomPMF r) k - expKernel g b₀ (((k:ℝ)-μ)/σ)| ≤
      E + L/σ + L*|1/((-log r)*σ)-b₀| := by
  let y := ((k:ℝ)-μ)/σ
  let b := 1/((-log r)*σ)
  have h₁ := localLimit_geomKernel_bound hM hr.le hr' hσ hLLT k
  have h₂ := geomKernel_expKernel_bound (y := y) hg hM hL hL0 hr hr' hσ
  have h₃ := expKernel_parameter_bound (b := b) (c := b₀) (y := y) hg hM hL
  change |σ * conv f (geomPMF r) k - expKernel g b₀ y| ≤ E+L/σ+L*|b-b₀|
  calc
    _ ≤ |σ * conv f (geomPMF r) k - geomKernel g r σ y| +
        |geomKernel g r σ y - expKernel g b y| +
        |expKernel g b y - expKernel g b₀ y| := by
      rw [show σ * conv f (geomPMF r) k - expKernel g b₀ y =
        (σ * conv f (geomPMF r) k - geomKernel g r σ y) +
        (geomKernel g r σ y - expKernel g b y) +
        (expKernel g b y - expKernel g b₀ y) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- Elementary comparison between geometric failure probability and log rate. -/
theorem logRate_bounds {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    1-r ≤ -log r ∧ -log r ≤ (1-r)/r := by
  constructor
  · linarith [log_le_sub_one_of_pos hr]
  · have hh := log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [log_inv] at hh
    calc
      _ ≤ r⁻¹-1 := hh
      _ = _ := by field_simp [hr.ne']


theorem expKernel_bounded {g : ℝ → ℝ} {M b y : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    |expKernel g b y| ≤ M := by
  let F : ℝ → ℝ := fun t => exp (-t)*g (y-b*t)
  have hF : IntegrableOn F (Ioi 0) := expKernel_integrable hg hM
  unfold expKernel
  change |∫ t in Ioi 0, F t| ≤ M
  calc
    _ ≤ ∫ t in Ioi 0, |F t| := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) F)
    _ ≤ ∫ t : ℝ in Ioi 0, exp (-t)*M := by
      apply setIntegral_mono_on hF.abs ((integrableOn_exp_neg_Ioi 0).mul_const M)
        measurableSet_Ioi
      intro t _
      simp only [F,abs_mul,abs_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le
    _ = _ := by simp only [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]

theorem expKernel_pos {g : ℝ → ℝ} {M b y : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) (hpos : ∀ x, 0 < g x) :
    0 < expKernel g b y := by
  let F : ℝ → ℝ := fun t => exp (-t)*g (y-b*t)
  have hF : IntegrableOn F (Ioi 0) := expKernel_integrable hg hM
  have hp : ∀ t, 0 < F t := fun t => mul_pos (exp_pos _) (hpos _)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F := ae_of_all _ fun t => (hp t).le
  change 0 < ∫ t in Ioi 0, F t
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnon hF]
  have hs : Function.support F = Set.univ := by ext t; simp [(hp t).ne']
  rw [hs,Set.univ_inter]
  simp

/-- Uniform Lipschitz bound in the profile's centered location. -/
theorem expKernel_location_bound {g : ℝ → ℝ} {M L b x y : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) :
    |expKernel g b x - expKernel g b y| ≤ L*|x-y| := by
  let F : ℝ → ℝ := fun t => exp (-t)*g (x-b*t)
  let H : ℝ → ℝ := fun t => exp (-t)*g (y-b*t)
  have hF : IntegrableOn F (Ioi 0) := expKernel_integrable hg hM
  have hH : IntegrableOn H (Ioi 0) := expKernel_integrable hg hM
  change |(∫ t in Ioi 0, F t) - ∫ t in Ioi 0, H t| ≤ _
  rw [← integral_sub hF hH]
  calc
    _ ≤ ∫ t in Ioi 0, |F t-H t| := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) (F-H))
    _ ≤ ∫ t : ℝ in Ioi 0, exp (-t)*(L*|x-y|) := by
      apply setIntegral_mono_on (hF.sub hH).abs
        ((integrableOn_exp_neg_Ioi 0).mul_const _) measurableSet_Ioi
      intro t _
      dsimp [F,H]
      rw [← mul_sub, abs_mul,abs_of_nonneg (exp_pos _).le]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa only [sub_sub_sub_cancel_right] using hL (x-b*t) (y-b*t)
    _ = _ := by simp only [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]


theorem expKernel_tendsto_atTop {g : ℝ → ℝ} {M b : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (ht : Tendsto g atTop (𝓝 0)) : Tendsto (expKernel g b) atTop (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun y : ℝ => fun t : ℝ => exp (-t)*g (y-b*t))
    (f := fun _ => (0:ℝ)) (fun t => exp (-t)*M)
    (Eventually.of_forall fun y => (by fun_prop : Continuous
      (fun t : ℝ => exp (-t)*g (y-b*t))).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le)
    ((integrableOn_exp_neg_Ioi 0).mul_const M)
    (ae_of_all _ fun t => by
      have hh := ht.comp (by simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-(b*t)) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)))
      simpa only [sub_eq_add_neg,mul_zero,Function.comp_def,id_eq] using hh.const_mul (exp (-t)))
  change Tendsto (fun y : ℝ => ∫ t : ℝ in Ioi 0, exp (-t)*g (y-b*t)) _ (𝓝 0)
  simpa only [integral_zero] using hh

theorem expKernel_tendsto_atBot {g : ℝ → ℝ} {M b : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (ht : Tendsto g atBot (𝓝 0)) : Tendsto (expKernel g b) atBot (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (l := atBot)
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun y : ℝ => fun t : ℝ => exp (-t)*g (y-b*t))
    (f := fun _ => (0:ℝ)) (fun t => exp (-t)*M)
    (Eventually.of_forall fun y => (by fun_prop : Continuous
      (fun t : ℝ => exp (-t)*g (y-b*t))).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le)
    ((integrableOn_exp_neg_Ioi 0).mul_const M)
    (ae_of_all _ fun t => by
      have hh := ht.comp (by simpa only [sub_eq_add_neg] using (tendsto_atBot_add_const_right atBot (-(b*t)) (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot)))
      simpa only [sub_eq_add_neg,mul_zero,Function.comp_def,id_eq] using hh.const_mul (exp (-t)))
  change Tendsto (fun y : ℝ => ∫ t : ℝ in Ioi 0, exp (-t)*g (y-b*t)) _ (𝓝 0)
  simpa only [integral_zero] using hh

theorem expKernel_has_peak {g : ℝ → ℝ} {M L b : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) (hL0 : 0 ≤ L)
    (hpos : ∀ x, 0 < g x) (hTop : Tendsto g atTop (𝓝 0))
    (hBot : Tendsto g atBot (𝓝 0)) :
    ∃ y : ℝ, 0 < expKernel g b y ∧
      ∀ x : ℝ, expKernel g b x ≤ expKernel g b y := by
  let K := expKernel g b
  have hK0 : 0 < K 0 := expKernel_pos hg hM hpos
  have hKcont : Continuous K := by
    have hlip : LipschitzWith ⟨L,hL0⟩ K := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq,Real.dist_eq]
      change |expKernel g b x-expKernel g b y| ≤ L*|x-y|
      exact expKernel_location_bound hg hM hL
    exact hlip.continuous
  have hTop' : Tendsto K atTop (𝓝 0) := expKernel_tendsto_atTop hg hM hTop
  have hBot' : Tendsto K atBot (𝓝 0) := expKernel_tendsto_atBot hg hM hBot
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((tendsto_order.1 hTop').2 (K 0) hK0)
  obtain ⟨A,hA⟩ := eventually_atBot.1 ((tendsto_order.1 hBot').2 (K 0) hK0)
  let a := min A 0
  let c := max B 0
  have hz : (0:ℝ) ∈ Icc a c := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨y,hy,hym⟩ := (isCompact_Icc : IsCompact (Icc a c)).exists_isMaxOn
    ⟨0,hz⟩ hKcont.continuousOn
  have hyK : K 0 ≤ K y := hym hz
  refine ⟨y,lt_of_lt_of_le hK0 hyK,?_⟩
  intro x
  by_cases hx : x ∈ Icc a c
  · exact hym hx
  · have hh : x < a ∨ c < x := by
      by_cases h : a ≤ x
      · right; exact lt_of_not_ge (fun hx' => hx ⟨h,hx'⟩)
      · left; exact lt_of_not_ge h
    rcases hh with hh | hh
    · exact (hA x (le_trans hh.le (min_le_left _ _))).le.trans hyK
    · exact (hB x (le_trans (le_max_left _ _) hh.le)).le.trans hyK

/-- Substitution t=lamu identifies the reciprocal-rate kernel with the usual
exponentially modified Gaussian integral. -/
theorem expKernel_rate_formula (g : ℝ → ℝ) (y : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    expKernel g (1/lam) y = ∫ t : ℝ in Ioi 0, lam*exp (-lam*t)*g (y-t) := by
  let F : ℝ → ℝ := fun t => exp (-t)*g (y-(1/lam)*t)
  have hh := integral_comp_mul_left_Ioi' F 0 hlam
  have hsub : (fun t : ℝ => F (lam*t)) =
    (fun t : ℝ => exp (-lam*t)*g (y-t)) := by
    funext t
    dsimp [F]
    rw [show (1/lam)*(lam*t)=t by field_simp [hlam.ne']]
    rw [neg_mul]
  change lam • (∫ t in Ioi 0, F (lam*t)) = ∫ t in Ioi (lam*0), F t at hh
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hh
  change (∫ t in Ioi 0, F t) = _
  rw [← hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have he := congrFun hsub t
  change lam * F (lam*t) = lam*exp (-lam*t)*g (y-t)
  rw [he]
  ring

end
end Kucheriaviy.WeightedSperner
