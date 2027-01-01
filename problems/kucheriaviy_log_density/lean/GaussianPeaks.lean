module
public import problems.kucheriaviy_log_density.lean.GaussianConvolution
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Filter Set Real MeasureTheory
open scoped Topology

/-- Rounding near a prescribed centered, scaled rank; the rounded rank is
O(T), and every shift of at most ησ has controlled scaled error. -/
theorem rounded_rank_peak {μ σ η T C y : ℝ} (hσ : 0 < σ)
    (hη : η ≤ 1) (hT : 1 ≤ T) (hμ : σ*(|y|+2) ≤ μ)
    (hμT : μ ≤ C*T) (_hC : 0 ≤ C) :
    ∃ k : ℕ, (k:ℝ) ≤ (C*(1+|y|)+1)*T ∧
      ∀ a : ℕ, (a:ℝ) ≤ η*σ →
        a ≤ k ∧ |(((k-a:ℕ):ℝ)-μ)/σ-y| ≤ 1/σ+η := by
  let v := μ+σ*y
  have hv : 0 ≤ v := by
    dsimp [v]
    have hh := neg_abs_le y
    nlinarith
  let k := ⌈v⌉₊
  have hk₁ : v ≤ (k:ℝ) := Nat.le_ceil _
  have hk₂ : (k:ℝ) < v+1 := Nat.ceil_lt_add_one hv
  have hσμ : σ ≤ μ := by nlinarith [abs_nonneg y]
  refine ⟨k, ?_, ?_⟩
  · have hh := le_abs_self y
    have h₁ : σ*y ≤ σ*|y| := mul_le_mul_of_nonneg_left hh hσ.le
    have h₂ : σ*|y| ≤ μ*|y| := mul_le_mul_of_nonneg_right hσμ (abs_nonneg _)
    have h₃ : μ*(1+|y|) ≤ C*T*(1+|y|) :=
      mul_le_mul_of_nonneg_right hμT (by positivity)
    dsimp [v] at hk₂
    nlinarith
  · intro a ha
    have hak : a ≤ k := by
      have hh := neg_abs_le y
      have hησ := mul_le_mul_of_nonneg_right hη hσ.le
      have hkreal : (a:ℝ) ≤ k := by dsimp [v] at hk₁; nlinarith
      exact_mod_cast hkreal
    refine ⟨hak, ?_⟩
    rw [Nat.cast_sub hak]
    apply abs_le.mpr
    constructor
    · have hhh : -(1/σ+η)*σ ≤ (k:ℝ)-(a:ℝ)-μ-y*σ := by
        dsimp [v] at hk₁
        have h₀ : (1/σ)*σ=1 := by field_simp
        rw [neg_mul, add_mul, h₀]
        linarith
      apply (le_sub_iff_add_le).2
      apply (le_div_iff₀ hσ).mpr
      nlinarith
    · have hhh : (k:ℝ)-(a:ℝ)-μ-y*σ ≤ (1/σ+η)*σ := by
        dsimp [v] at hk₂
        have h₀ : (1/σ)*σ=1 := by field_simp
        rw [add_mul,h₀]
        have hη0 : 0 ≤ η*σ := (Nat.cast_nonneg a).trans ha
        linarith [Nat.cast_nonneg (α:=ℝ) a]
      apply (sub_le_iff_le_add).2
      apply (div_le_iff₀ hσ).mpr
      nlinarith

/-- For a fixed tolerance, choose a fixed-width concentration window and
round a rank just above that window. In the lam=(1-r)σ→0 regime this delivers
a uniform relative lower bound for all small rough-core rank shifts. -/
theorem smallGeom_peak_finite (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    {r μ σ η T C W d : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (hσ : 1 ≤ σ) (hη : η ≤ 1) (hT : 1 ≤ T)
    (hμ : σ ≤ μ) (hμT : μ ≤ C*T) (_hC : 0 ≤ C)
    (hW : 0 ≤ W) (hd : (1-r)*σ*(2*W+2) ≤ d)
    (S : Finset ℕ) (hS : ∀ j ∈ S, |(j:ℝ)-μ| ≤ W*σ) :
    ∃ k : ℕ, (k:ℝ) ≤ (C*(W+2)+1)*T ∧
      ∀ a : ℕ, (a:ℝ) ≤ η*σ →
        a ≤ k ∧ (1-r)*(1-d)*(∑ j ∈ S, f j) ≤ conv f (geomPMF r) (k-a) := by
  let v := μ+σ*(W+1)
  have hv : 0 ≤ v := by dsimp [v]; nlinarith
  let k := ⌈v⌉₊
  have hk₁ : v ≤ (k:ℝ) := Nat.le_ceil _
  have hk₂ : (k:ℝ) < v+1 := Nat.ceil_lt_add_one hv
  refine ⟨k, ?_, ?_⟩
  · have h₁ : σ*(W+1) ≤ μ*(W+1) := mul_le_mul_of_nonneg_right hμ (by positivity)
    have h₂ : μ*(W+2) ≤ C*T*(W+2) := mul_le_mul_of_nonneg_right hμT (by positivity)
    dsimp [v] at hk₂
    nlinarith
  · intro a ha
    have hησ := mul_le_mul_of_nonneg_right hη (by linarith : 0 ≤ σ)
    have hak : a ≤ k := by
      have hh : (a:ℝ) ≤ k := by dsimp [v] at hk₁; nlinarith
      exact_mod_cast hh
    refine ⟨hak, ?_⟩
    apply conv_geom_lower_window f hf hr hr'.le (k-a) S
    · intro j hj
      have hj' := (abs_le.mp (hS j hj)).2
      have hh : (j:ℝ) ≤ (k-a:ℕ) := by rw [Nat.cast_sub hak]; dsimp [v] at hk₁; nlinarith
      exact_mod_cast hh
    · intro j hj
      have hj' := (abs_le.mp (hS j hj)).1
      have hjk : j ≤ k-a := by
        have hh : (j:ℝ) ≤ (k-a:ℕ) := by
          rw [Nat.cast_sub hak]
          dsimp [v] at hk₁
          linarith [(abs_le.mp (hS j hj)).2]
        exact_mod_cast hh
      rw [Nat.cast_sub hjk, Nat.cast_sub hak]
      have h₁ : (k:ℝ)-(a:ℝ)-(j:ℝ) ≤ σ*(2*W+2) := by
        dsimp [v] at hk₂
        linarith [Nat.cast_nonneg (α:=ℝ) a]
      calc
        _ ≤ (1-r)*(σ*(2*W+2)) := mul_le_mul_of_nonneg_left h₁ (by linarith)
        _ ≤ d := by nlinarith

/-- A uniform local profile estimate gives a bound for every rank and, from
one near-maximizing point y, a matching lower bound at a rounded O(T) rank. -/
theorem profile_peak_finite (f : ℕ → ℝ) (K : ℝ → ℝ)
    {r μ σ η T C y L E M δ : ℝ}
    (hσ : 0 < σ) (hη : η ≤ 1) (hT : 1 ≤ T)
    (hμ : σ*(|y|+2) ≤ μ) (hμT : μ ≤ C*T) (hC : 0 ≤ C)
    (hL0 : 0 ≤ L) (hL : ∀ x y, |K x-K y| ≤ L*|x-y|)
    (hM : ∀ x, K x ≤ M) (hy : M-δ ≤ K y)
    (hprofile : ∀ k : ℕ, |σ*conv f (geomPMF r) k-K (((k:ℝ)-μ)/σ)| ≤ E) :
    (∀ k : ℕ, σ*conv f (geomPMF r) k ≤ M+E) ∧
    ∃ k : ℕ, (k:ℝ) ≤ (C*(1+|y|)+1)*T ∧
      ∀ a : ℕ, (a:ℝ) ≤ η*σ → a ≤ k ∧
        M-δ-E-L*(1/σ+η) ≤ σ*conv f (geomPMF r) (k-a) := by
  constructor
  · intro k
    linarith [(abs_le.mp (hprofile k)).2,hM (((k:ℝ)-μ)/σ)]
  · obtain ⟨k,hk,hshift⟩ := rounded_rank_peak hσ hη hT hμ hμT hC
    refine ⟨k,hk,?_⟩
    intro a ha
    obtain ⟨hak,herr⟩ := hshift a ha
    refine ⟨hak,?_⟩
    have hh := hL ((((k-a:ℕ):ℝ)-μ)/σ) y
    have hh' := mul_le_mul_of_nonneg_left herr hL0
    linarith [(abs_le.mp hh).1, (abs_le.mp (hprofile (k-a))).1]


/-- The expected test-function profile in the finite and infinite lam regimes
is uniform over all ranks. β is the reciprocal of the logarithmic geometric
rate on the σ scale. -/
theorem moving_profile_uniform (f : ℕ → ℕ → ℝ) (g : ℝ → ℝ)
    (r μ σ : ℕ → ℝ) {M L b₀ : ℝ}
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|) (hL0 : 0 ≤ L)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n < 1)
    (hσ : Tendsto σ atTop atTop)
    (hβ : Tendsto (fun n => 1/((-log (r n))*σ n)) atTop (𝓝 b₀))
    (hLLT : ∀ E>0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |σ n*rankExtend (f n) k-g (((k:ℝ)-μ n)/σ n)| ≤ E) :
    ∀ E>0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |σ n*conv (f n) (geomPMF (r n)) k-expKernel g b₀ (((k:ℝ)-μ n)/σ n)| ≤ E := by
  intro E hE
  have hσinv : Tendsto (fun n => 1/σ n) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hσ
  have he₁ : ∀ᶠ n in atTop, L/σ n < E/3 := by
    have hh := (tendsto_const_nhds (x := L)).mul hσinv
    have hh' : Tendsto (fun n => L/σ n) atTop (𝓝 0) := by simpa [div_eq_mul_inv, one_div] using hh
    exact (tendsto_order.1 hh').2 _ (by linarith)
  have he₂ : ∀ᶠ n in atTop, L*|1/((-log (r n))*σ n)-b₀| < E/3 := by
    have hh := (tendsto_const_nhds (x := L)).mul (hβ.sub_const b₀).abs
    simp only [sub_self, abs_zero, mul_zero] at hh
    exact (tendsto_order.1 hh).2 _ (by linarith)
  filter_upwards [hr, hσ.eventually_ge_atTop 1, hLLT (E/3) (by linarith), he₁, he₂]
    with n hn hnσ hnLLT hne₁ hne₂
  intro k
  have hh := localLimit_expKernel_bound (b₀ := b₀) hg hM hL hL0 hn.1 hn.2 (by linarith) hnLLT k
  linarith

/-- The log-rate form used in the analytic coupling has the correct reciprocal
limit when lam converges to a positive finite number. -/
theorem reciprocal_log_rate_limit (r σ : ℕ → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n < 1)
    (hσ : Tendsto σ atTop atTop)
    (hlamlim : Tendsto (fun n => (1-r n)*σ n) atTop (𝓝 lam)) :
    Tendsto (fun n => 1/((-log (r n))*σ n)) atTop (𝓝 (1/lam)) := by
  have hσinv : Tendsto (fun n => (σ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hσ
  have hε : Tendsto (fun n => 1-r n) atTop (𝓝 0) := by
    have hh := hlamlim.mul hσinv
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hσ.eventually_ge_atTop 1] with n hn
    field_simp [show σ n ≠ 0 by linarith]
  have hr1 : Tendsto r atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hε
    simpa only [sub_zero,sub_sub_cancel] using hh
  have hu : Tendsto (fun n => 1/((1-r n)*σ n)) atTop (𝓝 (1/lam)) :=
    tendsto_const_nhds.div hlamlim hlam.ne'
  have hl : Tendsto (fun n => r n/((1-r n)*σ n)) atTop (𝓝 (1/lam)) :=
    hr1.div hlamlim hlam.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hr,hσ.eventually_ge_atTop 1] with n hn hnσ
    obtain ⟨hl,hu⟩ := logRate_bounds hn.1 hn.2
    have hσ0 : 0 < σ n := by linarith
    have hε0 : 0 < 1-r n := by linarith [hn.2]
    have hlog0 : 0 < -log (r n) := by linarith
    apply (div_le_div_iff₀ (mul_pos hε0 hσ0) (mul_pos hlog0 hσ0)).2
    have hh := (le_div_iff₀ hn.1).mp hu
    nlinarith
  · filter_upwards [hr,hσ.eventually_ge_atTop 1] with n hn hnσ
    obtain ⟨hl,_⟩ := logRate_bounds hn.1 hn.2
    have hσ0 : 0 < σ n := by linarith
    have hε0 : 0 < 1-r n := by linarith [hn.2]
    have hlog0 : 0 < -log (r n) := by linarith
    apply (div_le_div_iff₀ (mul_pos hlog0 hσ0) (mul_pos hε0 hσ0)).2
    nlinarith

theorem reciprocal_log_rate_zero (r σ : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n < 1)
    (hσ : Tendsto σ atTop atTop)
    (hlamlim : Tendsto (fun n => (1-r n)*σ n) atTop atTop) :
    Tendsto (fun n => 1/((-log (r n))*σ n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => 1/((1-r n)*σ n)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hlamlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hr,hσ.eventually_ge_atTop 1] with n hn hnσ
    have hlog0 := neg_pos.mpr (log_neg hn.1 hn.2)
    positivity
  · filter_upwards [hr,hσ.eventually_ge_atTop 1] with n hn hnσ
    obtain ⟨hl,_⟩ := logRate_bounds hn.1 hn.2
    have hσ0 : 0 < σ n := by linarith
    have hε0 : 0 < 1-r n := by linarith [hn.2]
    have hlog0 : 0 < -log (r n) := by linarith
    apply (div_le_div_iff₀ (mul_pos hlog0 hσ0) (mul_pos hε0 hσ0)).2
    nlinarith

/-- General uniform profile peak principle. The supremum over all real
centers controls all discrete ranks, and is attained asymptotically by ranks
small enough for the integer cutoff, robustly over o(σ) shifts. -/
theorem moving_profile_peaks (f : ℕ → ℕ → ℝ) (K : ℝ → ℝ)
    (r μ σ η T : ℕ → ℝ) {C L : ℝ}
    (hC : 0 ≤ C) (hL0 : 0 ≤ L) (hL : ∀ x y, |K x-K y| ≤ L*|x-y|)
    (hbounded : BddAbove (Set.range K))
    (hT : ∀ᶠ n in atTop, 1 ≤ T n)
    (hμT : ∀ᶠ n in atTop, μ n ≤ C*T n)
    (hσ : Tendsto σ atTop atTop)
    (hμσ : Tendsto (fun n => μ n/σ n) atTop atTop)
    (hη : Tendsto η atTop (𝓝 0))
    (hprofile : ∀ E>0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |σ n*conv (f n) (geomPMF (r n)) k-K (((k:ℝ)-μ n)/σ n)| ≤ E) :
    ∀ δ>0, (∀ᶠ n in atTop, ∀ k : ℕ, σ n*conv (f n) (geomPMF (r n)) k ≤
      sSup (Set.range K)+δ) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∃ k : ℕ, (k:ℝ) ≤ D*T n ∧
        ∀ a : ℕ, (a:ℝ) ≤ η n*σ n → a ≤ k ∧
          sSup (Set.range K)-δ ≤ σ n*conv (f n) (geomPMF (r n)) (k-a) := by
  intro δ hδ
  have hM : ∀ x, K x ≤ sSup (Set.range K) := fun x => le_csSup hbounded (Set.mem_range_self x)
  constructor
  · filter_upwards [hprofile δ hδ] with n hn
    intro k
    linarith [(abs_le.mp (hn k)).2,hM (((k:ℝ)-μ n)/σ n)]
  · obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty K)
      (show sSup (Set.range K)-δ/3 < sSup (Set.range K) by linarith)
    refine ⟨C*(1+|y|)+1, by positivity, ?_⟩
    have hσinv : Tendsto (fun n => 1/σ n) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hσ
    have herr : ∀ᶠ n in atTop, L*(1/σ n+η n) < δ/3 := by
      have hh := (tendsto_const_nhds (x := L)).mul (hσinv.add hη)
      simp only [add_zero,mul_zero] at hh
      exact (tendsto_order.1 hh).2 _ (by linarith)
    have hη1 : ∀ᶠ n in atTop, η n < 1 := (tendsto_order.1 hη).2 1 zero_lt_one
    filter_upwards [hT,hμT,hσ.eventually_ge_atTop 1,
      hμσ.eventually_ge_atTop (|y|+2), hη1, herr, hprofile (δ/3) (by linarith)]
      with n hnT hnμT hnσ hnμσ hnη hne hnprof
    have hσ0 : 0 < σ n := by linarith
    have hμ : σ n*(|y|+2) ≤ μ n := by
      rw [mul_comm]
      exact (le_div_iff₀ hσ0).mp hnμσ
    obtain ⟨_, k,hk,hshift⟩ := profile_peak_finite (f n) K hσ0 hnη.le hnT hμ hnμT hC
      hL0 hL hM hy.le hnprof
    refine ⟨k,hk,?_⟩
    intro a ha
    obtain ⟨ha',hval⟩ := hshift a ha
    exact ⟨ha',by linarith⟩


/-- The window assumption is ordinary uniform concentration on the centered
σ scale, stated with finite sums so no probability-space interface is needed. -/
def RankConcentrated (f : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) : Prop :=
  ∀ ε>0, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n in atTop, ∃ S : Finset ℕ,
    (∀ j∈S, |(j:ℝ)-μ n| ≤ W*σ n) ∧ 1-ε ≤ ∑ j ∈ S, f n j

/-- Small lam=(1-r)σ moving geometric-convolution theorem. Every rank obeys
the sharp ε=1-r upper bound, and for each tolerance an O(T) rank achieves
(1-tolerance)ε uniformly under all rough-core shifts of o(σ). -/
theorem moving_small_geom_peaks (f : ℕ → ℕ → ℝ)
    (r μ σ η T : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n j, 0 ≤ f n j) (hfs : ∀ n, HasSum (f n) 1)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n < 1)
    (hC : 0 ≤ C) (hT : ∀ᶠ n in atTop, 1 ≤ T n)
    (hμT : ∀ᶠ n in atTop, μ n ≤ C*T n)
    (hσ : Tendsto σ atTop atTop)
    (hμσ : Tendsto (fun n => μ n/σ n) atTop atTop)
    (hη : Tendsto η atTop (𝓝 0))
    (hlam : Tendsto (fun n => (1-r n)*σ n) atTop (𝓝 0))
    (hconc : RankConcentrated f μ σ) :
    (∀ᶠ n in atTop, ∀ k : ℕ, conv (f n) (geomPMF (r n)) k ≤ 1-r n) ∧
    ∀ δ>0, ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∃ k : ℕ, (k:ℝ) ≤ D*T n ∧
      ∀ a : ℕ, (a:ℝ) ≤ η n*σ n → a ≤ k ∧
        (1-δ)*(1-r n) ≤ conv (f n) (geomPMF (r n)) (k-a) := by
  constructor
  · filter_upwards [hr] with n hn
    exact fun k => conv_geom_le_epsilon _ (hf n) (hfs n) hn.1.le hn.2 k
  · intro δ hδ
    let d := min (δ/3) (1/3)
    have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1/3 := min_le_right _ _
    have hdδ : d ≤ δ/3 := min_le_left _ _
    obtain ⟨W,hW,hgood⟩ := hconc d hd0
    refine ⟨C*(W+2)+1,by positivity,?_⟩
    have hlam' := hlam.mul_const (2*W+2)
    simp only [zero_mul] at hlam'
    have hdecay : ∀ᶠ n in atTop, (1-r n)*σ n*(2*W+2) < d :=
      (tendsto_order.1 hlam').2 _ hd0
    have hη1 : ∀ᶠ n in atTop, η n < 1 := (tendsto_order.1 hη).2 1 zero_lt_one
    filter_upwards [hr,hT,hμT,hσ.eventually_ge_atTop 1,
      hμσ.eventually_ge_atTop 1,hη1,hdecay,hgood] with n hn hnT hnμT hnσ hnμσ hnη hnd hngood
    have hσ0 : 0 < σ n := by linarith
    have hnμ : σ n ≤ μ n := by simpa using (le_div_iff₀ hσ0).mp hnμσ
    obtain ⟨S,hS,hmass⟩ := hngood
    obtain ⟨k,hk,hshift⟩ := smallGeom_peak_finite (f n) (hf n) hn.1.le hn.2 hnσ hnη.le
      hnT hnμ hnμT hC hW hnd.le S hS
    refine ⟨k,hk,?_⟩
    intro a ha
    obtain ⟨hak,hlower⟩ := hshift a ha
    refine ⟨hak,?_⟩
    have hd' : 0 ≤ 1-d := by linarith
    have hε : 0 ≤ 1-r n := by linarith [hn.2]
    calc
      _ ≤ (1-r n)*(1-d)*(1-d) := by
        have hh : 1-δ ≤ (1-d)*(1-d) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hh hε]
      _ ≤ (1-r n)*(1-d)*(∑ j ∈ S, f n j) :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg hε hd')
      _ ≤ _ := hlower

end
end Kucheriaviy.WeightedSperner
