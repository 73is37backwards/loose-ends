module
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimConcentration

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set MeasureTheory ENNReal

/-- Symmetric radial domain in scaled axial and squared radial coordinates. -/
def symInside (x q : ℝ) : Prop :=
  0 < 999/1000 - |x| ∧ q < (999/1000 - |x|)^2

/-- First exit; an empty set of exit times has infimum infinity. -/
def symExitTime {α : Type*} (X Q : ℝ → α → ℝ) (ω : α) : ℝ≥0∞ :=
  sInf {t | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧ ¬ symInside (X s ω) (Q s ω)}

theorem symExitTime_le_of_outside {α : Type*} {X Q : ℝ → α → ℝ} {ω : α} {t : ℝ}
    (ht : 0 ≤ t) (hout : ¬symInside (X t ω) (Q t ω)) :
    symExitTime X Q ω ≤ ENNReal.ofReal t :=
  sInf_le ⟨t, ht, rfl, hout⟩

theorem symExitTime_ge_of_inside {α : Type*} {X Q : ℝ → α → ℝ} {ω : α} {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, symInside (X t ω) (Q t ω)) :
    ENNReal.ofReal T ≤ symExitTime X Q ω := by
  apply le_sInf
  rintro _ ⟨s, hs, rfl, hout⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hn
  exact hout (h s ⟨hs, by linarith⟩)

variable {α : Type*} [MeasurableSpace α] {d : ℕ} {μ : Measure α}
variable {x q : ℝ}

def symSurvival (P : HDProcess d μ x q) (T : ℝ) : ℝ≥0∞ :=
  μ {ω | ENNReal.ofReal T < symExitTime P.X P.Q ω}

def symMeanExit (P : HDProcess d μ x q) : ℝ≥0∞ :=
  ∫⁻ ω, symExitTime P.X P.Q ω ∂μ

theorem symSurvival_measurable (P : HDProcess d μ x q) (hMeas : Measurable (symExitTime P.X P.Q)) (T : ℝ) :
    MeasurableSet {ω | ENNReal.ofReal T < symExitTime P.X P.Q ω} :=
  measurableSet_lt measurable_const hMeas

/-- The usual deterministic-time Markov restart inequality for the killed
process. It is an upper bound uniform over starting states, not a claim
about their concentration or expected exit times. -/
structure SymProcessFamily {α : Type*} [MeasurableSpace α] (d : ℕ) (μ : Measure α) where
  process : ∀ x q : ℝ, 0 ≤ q → HDProcess d μ x q
  exitMeas : ∀ x q hq, Measurable (symExitTime (process x q hq).X (process x q hq).Q)
  markovTail : ∀ x q T S : ℝ, ∀ (a : ℝ≥0∞) (hq : 0 ≤ q),
    symInside x q → 0 ≤ T → 0 ≤ S →
    (∀ (x' q' : ℝ) (hq' : 0 ≤ q'), symInside x' q' →
      symSurvival (process x' q' hq') S ≤ a) →
    symSurvival (process x q hq) (T+S) ≤ a * symSurvival (process x q hq) T

private theorem sym_exp_neg_four_le : Real.exp (-4) ≤ 1/50 := by
  have H : Real.exp 4 = Real.exp 1 ^ 4 := by
    simpa only [Nat.cast_ofNat] using (show Real.exp (4:ℕ) = Real.exp 1 ^ 4 by simp)
  have he : (8/3:ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
  have h4 : 50 ≤ Real.exp 4 := by
    rw [H]
    exact (by norm_num : (50:ℝ) ≤ (8/3)^4).trans
      (pow_le_pow_left₀ (by norm_num) he 4)
  rw [Real.exp_neg]
  simpa only [one_div] using (inv_le_inv₀ (by positivity) (by norm_num : (0:ℝ)<50)).2 h4

private theorem sym_exp_neg_eight_le : Real.exp (-8) ≤ 1/1000 := by
  calc
    Real.exp (-8) = Real.exp (-4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (1/50:ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le sym_exp_neg_four_le 2
    _ ≤ 1/1000 := by norm_num

private theorem sym_exp_six_le : Real.exp 6 ≤ 729 := by
  have H : Real.exp 6 = Real.exp 1 ^ 6 := by
    simpa only [Nat.cast_ofNat] using (show Real.exp (6:ℕ) = Real.exp 1 ^ 6 by simp)
  rw [H]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 6).trans (by norm_num)

private theorem sym_exp_eight_le : Real.exp 8 ≤ 6561 := by
  have H : Real.exp 8 = Real.exp 1 ^ 8 := by
    simpa only [Nat.cast_ofNat] using (show Real.exp (8:ℕ) = Real.exp 1 ^ 8 by simp)
  rw [H]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 8).trans (by norm_num)

/-- At the three test points, a uniform concentration bound for times at most three. -/
theorem sym_bad_small (P : HDProcess d μ x q) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) (hT' : T ≤ 3) (hq0 : q = 0)
    (hd : (10^22 : ℝ) ≤ (d:ℝ)+1) :
    μ.real (hdGood P T (1/100000))ᶜ ≤ 1/10000 := by
  have hD : 0 < (d:ℝ)+1 := by positivity
  let A := Real.exp (2*T)-1
  have hA0 : 0 ≤ A := by
    dsimp [A]
    have := Real.exp_le_exp.mpr (show (0:ℝ) ≤ 2*T by linarith)
    simpa using sub_nonneg.mpr (show 1 ≤ Real.exp (2*T) by simpa using this)
  have hA728 : A ≤ 728 := by
    have := (Real.exp_le_exp.mpr (show 2*T≤6 by linarith)).trans sym_exp_six_le
    dsimp [A]
    linarith
  have hMS : (∫ ω, hdMartX x P.X T ω ^ 2 ∂μ) ≤ 728/((d:ℝ)+1) := by
    rw [P.momentMS T hT]
    exact div_le_div_of_nonneg_right hA728 hD.le
  have hMZ : (∫ ω, hdMartQ q P.Q T ω ^ 2 ∂μ) ≤ 1060000/((d:ℝ)+1) := by
    rw [P.momentMZ T hT]
    apply div_le_div_of_nonneg_right _ hD.le
    change 2*A^2+4*q*A ≤ 1060000
    have H1 := pow_le_pow_left₀ hA0 hA728 2
    rw [hq0]
    nlinarith
  have H := hd_bad_probability P hT (by norm_num : (0:ℝ)<1/100000)
  have hsum : (∫ ω, hdMartX x P.X T ω ^ 2 ∂μ) +
       (∫ ω, hdMartQ q P.Q T ω ^ 2 ∂μ) ≤ 1060728/((d:ℝ)+1) := by
    calc
      _ ≤ 728/((d:ℝ)+1)+1060000/((d:ℝ)+1) := add_le_add hMS hMZ
      _ = _ := by ring
  calc
    _ ≤ 4*((∫ ω, hdMartX x P.X T ω ^ 2 ∂μ) +
        (∫ ω, hdMartQ q P.Q T ω ^ 2 ∂μ))/(1/100000:ℝ)^2 := H
    _ ≤ (4242912:ℝ)/((d:ℝ)+1)/(1/100000:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 4*(1060728/((d:ℝ)+1)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = _ := by ring
    _ ≤ 1/10000 := by
      have hh := div_le_div_of_nonneg_left (show (0:ℝ)≤4242912 by norm_num)
        (show (0:ℝ)<10^22 by norm_num) hd
      exact (div_le_div_of_nonneg_right hh (by positivity : 0≤(1/100000:ℝ)^2)).trans (by norm_num)

/-- Uniform concentration for the four-unit restart step for every starting
squared radius at most one. -/
theorem sym_bad_restart (P : HDProcess d μ x q) [IsProbabilityMeasure μ]
    (_hq : 0 ≤ q) (hq' : q ≤ 1)
    (hd : (10^22 : ℝ) ≤ (d:ℝ)+1) :
    μ.real (hdGood P 4 (1/2000))ᶜ ≤ 1/2 := by
  have hD : 0 < (d:ℝ)+1 := by positivity
  let A := Real.exp 8 - 1
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact sub_nonneg.mpr (by simp)
  have hA : A ≤ 6560 := by
    dsimp [A]
    linarith [sym_exp_eight_le]
  have hMS : (∫ ω, hdMartX x P.X 4 ω ^ 2 ∂μ) ≤ 10000/((d:ℝ)+1) := by
    rw [P.momentMS 4 (by norm_num)]
    apply div_le_div_of_nonneg_right _ hD.le
    norm_num
    linarith [sym_exp_eight_le]
  have hMZ : (∫ ω, hdMartQ q P.Q 4 ω ^ 2 ∂μ) ≤ 800000000/((d:ℝ)+1) := by
    rw [P.momentMZ 4 (by norm_num)]
    apply div_le_div_of_nonneg_right _ hD.le
    norm_num
    change 2*A^2+4*q*A ≤ 800000000
    have H1 := pow_le_pow_left₀ hA0 hA 2
    have H2 := mul_le_mul hq' hA hA0 (by norm_num : (0:ℝ)≤1)
    nlinarith
  have H := hd_bad_probability P (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)<1/2000)
  have hsum : (∫ ω, hdMartX x P.X 4 ω ^ 2 ∂μ) +
       (∫ ω, hdMartQ q P.Q 4 ω ^ 2 ∂μ) ≤ 800010000/((d:ℝ)+1) := by
    calc
      _ ≤ 10000/((d:ℝ)+1)+800000000/((d:ℝ)+1) := add_le_add hMS hMZ
      _ = _ := by ring
  calc
    _ ≤ 4*((∫ ω, hdMartX x P.X 4 ω ^ 2 ∂μ) +
        (∫ ω, hdMartQ q P.Q 4 ω ^ 2 ∂μ))/(1/2000:ℝ)^2 := H
    _ ≤ (3200040000:ℝ)/((d:ℝ)+1)/(1/2000:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 4*(800010000/((d:ℝ)+1)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = _ := by ring
    _ ≤ 1/2 := by
      have hh := div_le_div_of_nonneg_left (show (0:ℝ)≤3200040000 by norm_num)
        (show (0:ℝ)<10^22 by norm_num) hd
      exact (div_le_div_of_nonneg_right hh (by positivity : 0≤(1/2000:ℝ)^2)).trans (by norm_num)

/-- At time four the squared radial coordinate alone exceeds the maximal
squared radius of the symmetric domain, uniformly over starting states. -/
theorem sym_restart_outside (P : HDProcess d μ x q)
    (hq : 0 ≤ q) {ω : α} (hgood : ω ∈ hdGood P 4 (1/2000)) :
    ¬symInside (P.X 4 ω) (P.Q 4 ω) := by
  have hh := hgood 4 ⟨by norm_num, le_rfl⟩
  have hQ : 1997/2000 ≤ P.Q 4 ω := by
    have H := (abs_le.mp hh.2).1
    unfold hdQlimit at H
    norm_num at H
    have hmul := mul_nonneg hq (Real.exp_pos (-8)).le
    nlinarith [sym_exp_neg_eight_le]
  rintro ⟨hpos, hsq⟩
  have hB : 999/1000 - |P.X 4 ω| ≤ 999/1000 := by
    linarith [abs_nonneg (P.X 4 ω)]
  have hs := pow_le_pow_left₀ hpos.le hB 2
  linarith

theorem sym_survival_le_of_good_outside (P : HDProcess d μ x q) [IsProbabilityMeasure μ]
    {T δ ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hbad : μ.real (hdGood P T δ)ᶜ ≤ ε)
    (hout : ∀ ω ∈ hdGood P T δ, ¬ symInside (P.X T ω) (P.Q T ω)) :
    symSurvival P T ≤ ENNReal.ofReal ε := by
  have hsub : {ω | ENNReal.ofReal T < symExitTime P.X P.Q ω} ⊆ (hdGood P T δ)ᶜ := by
    intro ω hω hgood
    exact (not_lt_of_ge (symExitTime_le_of_outside hT (hout ω hgood))) hω
  have hr := (measureReal_mono (μ:=μ) hsub).trans hbad
  unfold symSurvival
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_ofReal hε]
  exact hr

theorem sym_restart_survival (F : SymProcessFamily d μ) [IsProbabilityMeasure μ]
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) {x q : ℝ}
    (hi : symInside x q) (hq : 0 ≤ q) :
    symSurvival (F.process x q hq) 4 ≤ (1/2:ℝ≥0∞) := by
  have hq' : q ≤ 1 := by
    have H : (999/1000-|x|)^2≤(1:ℝ)^2 :=
      pow_le_pow_left₀ hi.1.le (by linarith [abs_nonneg x]) 2
    linarith [hi.2]
  have H := sym_survival_le_of_good_outside (F.process x q hq)
    (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤1/2)
    (sym_bad_restart (F.process x q hq) hq hq' hd)
    (fun ω hω => sym_restart_outside (F.process x q hq) hq hω)
  simpa using H

theorem sym_geometric_survival (F : SymProcessFamily d μ) [IsProbabilityMeasure μ]
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) {x q T : ℝ}
    (hi : symInside x q) (hq : 0≤q) (hT : 0≤T) (n : ℕ) :
    symSurvival (F.process x q hq) (T+4*(n:ℝ)) ≤
      (1/2:ℝ≥0∞)^n * symSurvival (F.process x q hq) T := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := F.markovTail x q (T+4*(n:ℝ)) 4 (1/2) hq
      hi (by positivity) (by norm_num)
      (fun x' q' hq' hi' => sym_restart_survival F hd hi' hq')
    have he : T+4*((n+1:ℕ):ℝ)=T+4*(n:ℝ)+4 := by push_cast; ring
    rw [he]
    calc
      _ ≤ (1/2:ℝ≥0∞)*symSurvival (F.process x q hq) (T+4*(n:ℝ)) := H
      _ ≤ (1/2:ℝ≥0∞)*((1/2:ℝ≥0∞)^n*symSurvival (F.process x q hq) T) :=
        mul_le_mul_right ih _
      _ = _ := by rw [pow_succ']; ring

/-- Pointwise tail-sum bound, including infinite exit times. -/
private theorem exit_tail_sum_majorant (τ T : ℝ≥0∞) :
    τ ≤ T + ∑' n : ℕ, (if T+4*(n:ℝ≥0∞) < τ then 4 else 0) := by
  let f : ℕ → ℝ≥0∞ := fun n => if T+4*(n:ℝ≥0∞) < τ then 4 else 0
  have hmin : ∀ n : ℕ,
      min τ (T+4*(n:ℝ≥0∞)) ≤ T + ∑ k ∈ Finset.range n, f k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have he : T+4*((n+1:ℕ):ℝ≥0∞)=T+4*(n:ℝ≥0∞)+4 := by push_cast; ring
      rw [he]
      by_cases h : T+4*(n:ℝ≥0∞) < τ
      · have hh : f n = 4 := by simp [f,h]
        rw [hh]
        rw [min_eq_right h.le] at ih
        exact (min_le_right _ _).trans (by simpa only [add_assoc] using add_le_add_left ih 4)
      · have hh : f n = 0 := by simp [f,h]
        rw [hh, add_zero]
        have hle : τ ≤ T+4*(n:ℝ≥0∞) := le_of_not_gt h
        rw [min_eq_left hle] at ih
        exact (min_le_left _ _).trans ih
  change τ ≤ T + ∑' n, f n
  by_contra hn
  have hlt : T + ∑' n, f n < τ := lt_of_not_ge hn
  obtain ⟨n, hn'⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hlt)
  have hcap : T + ∑' n, f n < T+4*(n:ℝ≥0∞) := by
    have hh : (n:ℝ≥0∞) ≤ T+4*(n:ℝ≥0∞) :=
      calc
        _ = 1*(n:ℝ≥0∞) := by simp
        _ ≤ 4*(n:ℝ≥0∞) := mul_le_mul_left (by norm_num : (1:ℝ≥0∞)≤4) _
        _ ≤ _ := le_add_self
    exact hn'.trans_le hh
  have hsum : ∑ k ∈ Finset.range n, f k ≤ ∑' k, f k := by
    rw [tsum_eq_iSup_sum]
    exact le_iSup (fun s : Finset ℕ => ∑ k ∈ s, f k) (Finset.range n)
  exact (not_lt_of_ge ((hmin n).trans (add_le_add_right hsum T))) (lt_min hlt hcap)

/-- Integrate the stepwise majorant and sum the geometric survival tail.
This also proves finiteness of the first exit expectation. -/
theorem mean_exit_le_geometric [IsProbabilityMeasure μ]
    (τ : α → ℝ≥0∞) (hτ : Measurable τ) {T : ℝ} (hT : 0≤T)
    (hgeom : ∀ n : ℕ, μ {ω | ENNReal.ofReal (T+4*(n:ℝ)) < τ ω} ≤
       (1/2:ℝ≥0∞)^n * μ {ω | ENNReal.ofReal T < τ ω}) :
    (∫⁻ ω, τ ω ∂μ) ≤ ENNReal.ofReal T + 8*μ {ω | ENNReal.ofReal T < τ ω} := by
  let f : ℕ → α → ℝ≥0∞ := fun n =>
    {ω | ENNReal.ofReal (T+4*(n:ℝ)) < τ ω}.indicator (fun _ => 4)
  have htEq (n : ℕ) :
      ENNReal.ofReal (T+4*(n:ℝ)) = ENNReal.ofReal T + 4*(n:ℝ≥0∞) := by
    rw [ENNReal.ofReal_add hT (by positivity), ENNReal.ofReal_mul (by positivity)]
    norm_num
  have hf : ∀ n, Measurable (f n) := by
    intro n
    exact measurable_const.indicator ((measurableSet_lt measurable_const hτ))
  have hpt : ∀ ω, τ ω ≤ ENNReal.ofReal T + ∑' n, f n ω := by
    intro ω
    have H := exit_tail_sum_majorant (τ ω) (ENNReal.ofReal T)
    convert H using 2
    congr 1
    funext n
    simp [f, Set.indicator, htEq]
  change (∫⁻ ω, τ ω ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal T + ∑' n, f n ω ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal T + ∑' n : ℕ, 4*μ {ω | ENNReal.ofReal (T+4*(n:ℝ)) < τ ω} := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun n => (hf n).aemeasurable)]
      congr 1
      apply tsum_congr
      intro n
      simp only [f]
      exact lintegral_indicator_const ((measurableSet_lt measurable_const hτ)) 4
    _ ≤ ENNReal.ofReal T + ∑' n : ℕ, 4*((1/2:ℝ≥0∞)^n*μ {ω | ENNReal.ofReal T < τ ω}) := by
      apply add_le_add_right _ _
      apply tsum_le_tsum
      intro n
      exact mul_le_mul_right (hgeom n) 4
    _ = ENNReal.ofReal T + 8*μ {ω | ENNReal.ofReal T < τ ω} := by
      congr 1
      simp only [← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric]
      norm_num

/-- Integrate the symmetric killed-process survival bound. -/
theorem sym_mean_le_restart (F : SymProcessFamily d μ) [IsProbabilityMeasure μ]
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) {x q T : ℝ}
    (hi : symInside x q) (hq : 0≤q) (hT : 0≤T) :
    symMeanExit (F.process x q hq) ≤ ENNReal.ofReal T + 8*symSurvival (F.process x q hq) T :=
  mean_exit_le_geometric _ (F.exitMeas x q hq) hT (sym_geometric_survival F hd hi hq hT)

/-- Exact uniform expectation bound from the restart step. -/
theorem sym_mean_le_eight (F : SymProcessFamily d μ) [IsProbabilityMeasure μ]
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) {x q : ℝ}
    (hi : symInside x q) (hq : 0≤q) : symMeanExit (F.process x q hq) ≤ 8 := by
  have H := sym_mean_le_restart F hd hi hq (T:=0) le_rfl
  simp only [ENNReal.ofReal_zero, zero_add] at H
  exact H.trans (by
    calc
      _ ≤ 8*μ Set.univ := mul_le_mul_right (measure_mono (subset_univ _)) _
      _ = 8 := by simp)

theorem sym_mean_lower_of_good (P : HDProcess d μ x q) [IsProbabilityMeasure μ]
    (hMeas : Measurable (symExitTime P.X P.Q))
    {T δ ε : ℝ} (hT : 0 ≤ T) (_hε : 0 ≤ ε) (hε' : ε≤1)
    (hbad : μ.real (hdGood P T δ)ᶜ ≤ ε)
    (hin : ∀ ω ∈ hdGood P T δ, ∀ t ∈ Icc 0 T, symInside (P.X t ω) (P.Q t ω)) :
    ENNReal.ofReal (T*(1-ε)) ≤ symMeanExit P := by
  let A : Set α := {ω | symExitTime P.X P.Q ω < ENNReal.ofReal T}
  have hsub : A ⊆ (hdGood P T δ)ᶜ := by
    intro ω hω hgood
    exact (not_lt_of_ge (symExitTime_ge_of_inside (hin ω hgood))) hω
  have hr : μ.real A ≤ ε := (measureReal_mono hsub).trans hbad
  have hAm : MeasurableSet A := measurableSet_lt hMeas measurable_const
  have hcomp : ENNReal.ofReal (1-ε) ≤ μ Aᶜ := by
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).mp
    rw [ENNReal.toReal_ofReal (by linarith)]
    change 1-ε ≤ μ.real Aᶜ
    rw [probReal_compl_eq_one_sub hAm]
    linarith
  rw [ENNReal.ofReal_mul hT]
  calc
    _ ≤ ENNReal.ofReal T * μ Aᶜ := mul_le_mul_right hcomp _
    _ = ∫⁻ ω, Aᶜ.indicator (fun _ => ENNReal.ofReal T) ω ∂μ :=
      (lintegral_indicator_const hAm.compl _).symm
    _ ≤ symMeanExit P := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω∈A
      · simp [Set.indicator, hω]
      · simp only [Set.indicator, Set.mem_compl_iff, hω, not_false_eq_true, ite_true]
        exact le_of_not_gt hω

end OrnsteinUhlenbeckTorsion
