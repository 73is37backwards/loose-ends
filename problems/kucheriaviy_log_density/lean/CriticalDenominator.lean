module
public import problems.kucheriaviy_log_density.lean.CriticalUniformLimit
public import problems.kucheriaviy_log_density.lean.CriticalRiemann

@[expose] public section

namespace Kucheriaviy
noncomputable section
open Filter Finset
open scoped Topology

def approxDenominator (z : ℕ→ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  (∑ j∈range (dyad N+1),Real.exp (a*((j:ℝ)/(dyad N:ℝ)))*(oddWeightSum (z N) (N/2^j)/(dyad N:ℝ)^2))/(dyad N:ℝ)

def targetDenominator (c a : ℝ) (N : ℕ) : ℝ :=
  c*((∑ j∈range (dyad N+1),criticalIntegrand a (j/(dyad N:ℝ)))/(dyad N:ℝ))

theorem target_denominator_limit (c a : ℝ) :
    Tendsto (targetDenominator c a) atTop (𝓝 (c*criticalIntegral a)) :=
  ((critical_Riemann_limit a).comp dyad_atTop).const_mul c

theorem exp_grid_bound (a : ℝ) {j K : ℕ} (hj : j≤K) (hK : 0<K) : Real.exp (a*((j:ℝ)/(K:ℝ)))≤Real.exp |a| := by
  apply Real.exp_le_exp.mpr
  have ht0 : 0≤(j:ℝ)/(K:ℝ) := by positivity
  have ht1 : (j:ℝ)/(K:ℝ)≤1 := (div_le_one (by exact_mod_cast hK)).2 (by exact_mod_cast hj)
  calc
    _≤|a| *((j:ℝ)/(K:ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self a) ht0
    _≤|a| := mul_le_of_le_one_right (abs_nonneg _) ht1

theorem approx_denominator_limit {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (approxDenominator z a) atTop (𝓝 (c*criticalIntegral a)) := by
  have htarget := target_denominator_limit c a
  have hdiff : Tendsto (fun N=>approxDenominator z a N-targetDenominator c a N) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := ε/(4*Real.exp |a|)
    have hδ : 0<δ := by unfold δ; positivity
    filter_upwards [critical_odd_profile hz ha hO hC hbig δ hδ,dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hprof hK
    let K := dyad N
    have hKR : 0<(K:ℝ) := by exact_mod_cast hK
    rw [Real.dist_eq,sub_zero]
    have hpoint : ∀ j∈range (K+1),
        |Real.exp (a*((j:ℝ)/(K:ℝ)))*(oddWeightSum (z N) (N/2^j)/(K:ℝ)^2)-c*criticalIntegrand a (j/(K:ℝ))|≤Real.exp |a| *δ := by
      intro j hj
      have hjK : j≤K := by have := mem_range.mp hj; omega
      have hXN : N/2^j≤N := Nat.div_le_self _ _
      have hp := hprof (N/2^j) hXN
      have hdy : (dyad (N/2^j):ℝ)/(K:ℝ)=1-(j:ℝ)/(K:ℝ) := by
        rw [dyad_div, Nat.cast_sub hjK]
        field_simp [hKR.ne']
      rw [hdy] at hp
      unfold criticalIntegrand
      rw [show Real.exp (a*((j:ℝ)/(K:ℝ)))*(oddWeightSum (z N) (N/2^j)/(K:ℝ)^2)-c*(Real.exp (a*((j:ℝ)/(K:ℝ)))*(1-(j:ℝ)/(K:ℝ))^2) = Real.exp (a*((j:ℝ)/(K:ℝ)))*(oddWeightSum (z N) (N/2^j)/(K:ℝ)^2-c*(1-(j:ℝ)/(K:ℝ))^2) by ring, abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (exp_grid_bound a hjK hK) hp (abs_nonneg _) (Real.exp_nonneg _)
    unfold approxDenominator targetDenominator
    change |(∑ j∈range (K+1),_) / (K:ℝ)-c*((∑ j∈range (K+1),_)/(K:ℝ))|<ε
    rw [←mul_div_assoc,mul_sum,←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg hKR.le]
    calc
      _≤(∑ j∈range (K+1),|Real.exp (a*((j:ℝ)/(K:ℝ)))*(oddWeightSum (z N) (N/2^j)/(K:ℝ)^2)-c*criticalIntegrand a (j/(K:ℝ))|)/(K:ℝ) :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hKR.le
      _≤(∑ _j∈range (K+1),Real.exp |a| *δ)/(K:ℝ) := div_le_div_of_nonneg_right (sum_le_sum hpoint) hKR.le
      _<ε := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
        apply (div_lt_iff₀ hKR).2
        unfold δ
        have he : Real.exp |a| *(ε/(4*Real.exp |a|))=ε/4 := by field_simp [Real.exp_ne_zero]
        rw [he]
        have hK1 : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
        nlinarith only [hε,hK1,mul_nonneg (sub_nonneg.mpr hK1) hε.le]
  have h := hdiff.add htarget
  simpa only [zero_add,sub_add_cancel] using h

theorem critical_power_bounds {z a : ℝ} (hz : 0<z) {K j : ℕ} (hK : 0<K) (hj : j≤K) :
    Real.exp (-|(K:ℝ)*Real.log (z/2)-a|)*Real.exp (a*((j:ℝ)/(K:ℝ))) ≤ (z/2)^j ∧
      (z/2)^j ≤ Real.exp (|(K:ℝ)*Real.log (z/2)-a|)*Real.exp (a*((j:ℝ)/(K:ℝ))) := by
  let b := (K:ℝ)*Real.log (z/2)
  have hKR : 0<(K:ℝ) := by exact_mod_cast hK
  have ht0 : 0≤(j:ℝ)/(K:ℝ) := by positivity
  have ht1 : (j:ℝ)/(K:ℝ)≤1 := (div_le_one hKR).2 (by exact_mod_cast hj)
  have hpower : (z/2)^j=Real.exp (b*((j:ℝ)/(K:ℝ))) := by
    rw [show b*((j:ℝ)/(K:ℝ))=(j:ℝ)*Real.log (z/2) by unfold b;field_simp [hKR.ne']]
    rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  rw [hpower,←Real.exp_add,←Real.exp_add]
  change Real.exp (-|b-a| +a*((j:ℝ)/(K:ℝ)))≤Real.exp (b*((j:ℝ)/(K:ℝ))) ∧ _
  have hdiff : |(b-a)*((j:ℝ)/(K:ℝ))|≤|b-a| := by rw [abs_mul,abs_of_nonneg ht0]; exact mul_le_of_le_one_right (abs_nonneg _) ht1
  have h := abs_le.mp hdiff
  exact ⟨Real.exp_le_exp.mpr (by nlinarith),Real.exp_le_exp.mpr (by nlinarith)⟩

/-- The uniform critical profile and the exact dyadic decomposition give the
full moving-window denominator, not merely its value at z=2. -/
theorem critical_denominator_limit {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (fun N : ℕ=>totalWeight (z N) N/(dyad N:ℝ)^3) atTop (𝓝 (c*criticalIntegral a)) := by
  have hA := approx_denominator_limit hz ha hO hC hbig
  have hdiff : Tendsto (fun N=>|criticalScale z N-a|) atTop (𝓝 0) := by
    have h := ha.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>a) atTop (𝓝 a))
    simpa using h.abs
  have hpos := ((Real.continuous_exp.tendsto 0).comp hdiff).mul hA
  have hdiff_neg : Tendsto (fun N=> -|criticalScale z N-a|) atTop (𝓝 0) := by
    simpa only [neg_zero] using hdiff.neg
  have hneg := ((Real.continuous_exp.tendsto 0).comp hdiff_neg).mul hA
  simp only [Real.exp_zero,one_mul] at hpos hneg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hpos
  all_goals
    filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hK
    have hKR : 0<(dyad N:ℝ) := by exact_mod_cast hK
    unfold approxDenominator criticalScale
    rw [weight_dyadic_sum (z N) N]
  · calc
      _ = (∑ j∈range (dyad N+1),Real.exp (-|((dyad N:ℝ)*Real.log (z N/2))-a|)*Real.exp (a*((j:ℝ)/(dyad N:ℝ)))*oddWeightSum (z N) (N/2^j))/(dyad N:ℝ)^3 := by
        simp only [Function.comp_apply,←mul_div_assoc,mul_sum,sum_div]
        apply sum_congr rfl
        intro j hj
        field_simp [hKR.ne']
      _≤_ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (critical_power_bounds (hz N) hK (Nat.le_of_lt_succ (mem_range.mp hj))).1 (oddWeight_nonneg (hz N).le _)
  · calc
      _ ≤ (∑ j∈range (dyad N+1),Real.exp (|((dyad N:ℝ)*Real.log (z N/2))-a|)*Real.exp (a*((j:ℝ)/(dyad N:ℝ)))*oddWeightSum (z N) (N/2^j))/(dyad N:ℝ)^3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (critical_power_bounds (hz N) hK (Nat.le_of_lt_succ (mem_range.mp hj))).2 (oddWeight_nonneg (hz N).le _)
      _=_ := by
        simp only [Function.comp_apply,←mul_div_assoc,mul_sum,sum_div]
        apply sum_congr rfl
        intro j hj
        field_simp [hKR.ne']

end
end Kucheriaviy
