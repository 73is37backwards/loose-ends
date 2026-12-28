module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveLocalConstant
public import problems.avkhadiev_hardy_problem8.lean.HardySphereCertificate
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace HardyEffectiveGlobalCombine
noncomputable section
set_option maxRecDepth 20000
open Classical HardyEffectiveFinal HardyEffectiveTransportConstants HardyWeightedOperator
open HardyGlobalOperatorNorm HardyGlobalPathComplete

/-- Derive (E) from the exact three component bounds, without assuming
the asserted total transport inequality. -/
theorem continuous_combine {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v W : X → ℝ) (p : ℝ) (hp : 1 ≤ p) (V G : ℝ≥0∞)
    (hSmooth : eLpNorm (u-v) (ENNReal.ofReal p) μ ≤ G)
    (hCell : eLpNorm (v-W) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A*(D+1)*E p)*G)
    (hSample : eLpNorm W (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (E p)*V) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (E p)*(V+ENNReal.ofReal (3*D)*G) := by
  have hp0 : 0 < p := by linarith
  have hE0 : 0 ≤ E p := (Real.exp_pos _).le
  have hD0 : 0 ≤ D := by linarith [D_large]
  have hA0 : 0 ≤ A := by unfold A alpha; norm_num
  have hC0 : 0 ≤ A*(D+1)*E p := by positivity
  have hlen := ENNReal.ofReal_le_ofReal (cover_length_factor p hp0)
  rw [ENNReal.ofReal_add hC0 zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 3*D)] at hlen
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have heq : u-v+(v-W+W)=u := by funext x; simp only [Pi.add_apply,Pi.sub_apply]; ring
  calc
    _ ≤ eLpNorm (u-v) (ENNReal.ofReal p) μ + eLpNorm (v-W+W) (ENNReal.ofReal p) μ := by
      nth_rw 1 [← heq]
      exact eLpNorm_add_le hp1
    _ ≤ G+(ENNReal.ofReal (A*(D+1)*E p)*G + ENNReal.ofReal (E p)*V) :=
      add_le_add hSmooth ((eLpNorm_add_le hp1).trans (add_le_add hCell hSample))
    _ = (ENNReal.ofReal (A*(D+1)*E p)+1)*G+ENNReal.ofReal (E p)*V := by
      rw [add_mul,one_mul]
      ac_rfl
    _ ≤ (ENNReal.ofReal (3*D)*ENNReal.ofReal (E p))*G+ENNReal.ofReal (E p)*V :=
      add_le_add_left (mul_le_mul_left hlen G) _
    _ = _ := by rw [mul_add]; ac_rfl

/-- Final effective norm inequality. The only analytic inputs are the
component error and sampling inequalities and the local weighted path defect.
The exact operator factor, C, D, E, and final decimal-free estimate are derived. -/
theorem per_test_from_components {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v W : X → ℝ) (t : Finset I) (child : ℕ×I ↪ ℕ) (s V : ℕ → ℝ)
    (L : I → ℝ) (Z p : ℝ) (hp : (2:ℝ)^640 ≤ p)
    (ht : t.Nonempty) (hZ : 1+(2:ℝ)^(-13:ℤ) < Z) (hZup : Real.log Z ≤ 180)
    (hs : ∀ a, 0 ≤ s a)
    (hchild : ∀ a, ∀ i ∈ t, s (child (a,i))=(2:ℝ)^(-256:ℤ)*s a)
    (hL : ∀ i ∈ t, 0 ≤ L i ∧ L i ≤ 180)
    (hπsum : ∑ i ∈ t, gibbsWeight ((2:ℝ)^(-256:ℤ)) Z (L i) = 1)
    (G : ℝ≥0∞) (hG : G ≠ ⊤)
    (hV : weightedNorm (fun a => ENNReal.ofReal (s a)) V p ≠ ⊤)
    (hDefect : weightedNorm (fun a => ENNReal.ofReal (s a))
      (fun a => V a-∑ i ∈ t, gibbsWeight ((2:ℝ)^(-256:ℤ)) Z (L i)*V (child (a,i))) p ≤
        ENNReal.ofReal (E p*A*meanL t (fun i => gibbsWeight ((2:ℝ)^(-256:ℤ)) Z (L i)) L)*G)
    (hSmooth : eLpNorm (u-v) (ENNReal.ofReal p) μ ≤ G)
    (hCell : eLpNorm (v-W) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A*(D+1)*E p)*G)
    (hSample : eLpNorm W (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (E p)*weightedNorm (fun a => ENNReal.ofReal (s a)) V p) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (p*(1-(2:ℝ)^(-24:ℤ)))*G := by
  let l : ℝ := (2:ℝ)^(-256:ℤ)
  let π := fun i => gibbsWeight l Z (L i)
  let m := meanL t π L
  let ww := fun a => ENNReal.ofReal (s a)
  let VN := weightedNorm ww V p
  let DN := weightedNorm ww (fun a => V a-∑ i ∈ t, π i*V (child (a,i))) p
  let UN := eLpNorm u (ENNReal.ofReal p) μ
  have hZ1 : 1 < Z := lt_trans (lt_add_of_pos_right _ (by positivity)) hZ
  have hZ0 : 0 < Z := by linarith
  have hl : 0 < l := by dsimp [l]; positivity
  have hp20 : (2:ℝ)^20 ≤ p := (pow_le_pow_right₀ (by norm_num) (by decide : 20 ≤ 640)).trans hp
  have hp1 : 1 < p := (by norm_num : (1:ℝ)<2^20).trans_le hp20
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpπ : ∀ i ∈ t, 0 ≤ π i := fun i _ => div_nonneg (mul_nonneg hl.le (Real.exp_pos _).le) hZ0.le
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun i hi => mul_nonneg (hpπ i hi) (hL i hi).1)
  have hm : m ≤ 180 := by
    calc
      _ ≤ ∑ i ∈ t, π i*180 := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hL i hi).2 (hpπ i hi))
      _ = 180 := by rw [← Finset.sum_mul, hπsum, one_mul]
  have hC := effective_C t π L p Z hp20 hZ1 hZup hpπ hπsum hL
  let B := expFactor t π L p Z
  have hDN : DN ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG) hDefect
  have hco := weighted_defect_coercivity t child s V π l p hl hp1 hs hpπ hchild hV hDN
  rw [massFactor_root_eq_expFactor t L l Z p hl hZ0 hp1 ht] at hco
  change (1-B)*VN.toReal ≤ DN.toReal at hco
  have hD' := (ENNReal.toReal_le_toReal hDN (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG)).2 hDefect
  have hE0 : 0 ≤ E p := (Real.exp_pos _).le
  have hA0 : 0 ≤ A := by unfold A alpha; norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hE0 hA0) hm0)] at hD'
  have hD : (1-B)*VN.toReal ≤ E p*A*m*G.toReal := hco.trans hD'
  have hE' := continuous_combine μ u v W p hp1.le VN G hSmooth hCell hSample
  have hUN : UN ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hV,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG⟩)) hE'
  have hE := (ENNReal.toReal_le_toReal hUN
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hV,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG⟩))).2 hE'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hE0,
      ENNReal.toReal_add hV (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [D_large] : 0 ≤ 3*D)] at hE
  have hFinal := per_test_bound p Z m B UN.toReal VN.toReal G.toReal hp
    (HardySphereCertificate.log_branching_premium hZ) hm0 hm ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC hD hE
  apply (ENNReal.toReal_le_toReal hUN (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG)).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hp0.le (by norm_num))]
  exact hFinal

#print axioms continuous_combine
#print axioms per_test_from_components
end
end HardyEffectiveGlobalCombine

end AvkhadievHardyProblem8
