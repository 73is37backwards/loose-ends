module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
public import problems.erdos_sarkozy_divisor_constant.lean.Scalar
@[expose] public section
namespace ErdosSarkozySharp
open Filter Real
open scoped Topology

theorem logH_sq_top {A:Set ℕ} (h:Tendsto (H A) atTop atTop) :
    Tendsto (fun n=>(log (H A n))^2) atTop atTop := by
  exact (tendsto_pow_atTop (n:=2) (by decide : 2 ≠ 0)).comp (logH_top h)

/-- The frequent strict score lower bound implies the literal Erdős–Sárközy
divergent limsup conclusion for each coefficient strictly below the optimum. -/
theorem sharp_lower_divergence {a c:ℝ} (ha:IsRoot a)
    (hsharp:Sharp (sharpConstant a)) (hc:c<sharpConstant a)
    (A:Set ℕ) (hA:Tendsto (H A) atTop atTop) (M:ℝ) :
    ∃ᶠ n in atTop,M<(D A n:ℝ)*exp (-c*(log (H A n))^2) := by
  have hpos := sharpConstant_pos ha
  let b := (max c 0+sharpConstant a)/2
  have hb : b<sharpConstant a := by dsimp [b]; have := max_lt hc hpos; linarith
  have hbc : c<b := by dsimp [b]; linarith [le_max_left c 0]
  have hb0 : 0<b := by dsimp [b]; linarith [le_max_right c 0]
  have hbound := (logH_sq_top hA).const_mul_atTop (sub_pos.mpr hbc)
  have he := (Real.tendsto_exp_atTop.comp hbound).eventually_gt_atTop M
  apply ((hsharp.1 A hA b hb).and_eventually (he.and ((logH_top hA).eventually_gt_atTop 0))).mono
  intro n H
  obtain ⟨hs,he,hlog⟩ := H
  have hsq : 0<(log (H A n))^2 := by positivity
  have hD : D A n≠0 := by
    intro hz
    simp [score,hz] at hs
    linarith
  have hDR : 0<(D A n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hs' : b*(log (H A n))^2<log (D A n:ℝ) := (lt_div_iff₀ hsq).mp hs
  have h1 : (b-c)*(log (H A n))^2<log (D A n:ℝ)-c*(log (H A n))^2 := by linarith
  have hExp := Real.exp_lt_exp.mpr h1
  rw [show log (D A n:ℝ)-c*(log (H A n))^2 = log (D A n:ℝ)+(-c)*(log (H A n))^2 by ring,Real.exp_add,Real.exp_log hDR] at hExp
  exact he.trans hExp

/-- Above the sharp coefficient some divergent reciprocal-sum set has
the exponential quantity tend to zero, matching the original upper statement. -/
theorem sharp_upper_vanish {a c:ℝ} (_ha:IsRoot a)
    (hsharp:Sharp (sharpConstant a)) (hc:sharpConstant a<c) :
    ∃ A:Set ℕ,Tendsto (H A) atTop atTop ∧
      Tendsto (fun n=>(D A n:ℝ)*exp (-c*(log (H A n))^2)) atTop (𝓝 0) := by
  let b := (sharpConstant a+c)/2
  have hb : sharpConstant a<b := by dsimp [b]; linarith
  have hbc : b<c := by dsimp [b]; linarith
  obtain ⟨A,hA,hS⟩ := hsharp.2 b hb
  refine ⟨A,hA,?_⟩
  have hG := (logH_sq_top hA).const_mul_atTop (sub_pos.mpr hbc)
  have hT := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hG)
  apply squeeze_zero' (Eventually.of_forall (fun n=>by positivity)) ?_ hT
  filter_upwards [hS,(logH_top hA).eventually_gt_atTop 0] with n hs hlog
  have hsq : 0<(log (H A n))^2 := by positivity
  by_cases h0:D A n=0
  · simp [h0]; positivity
  · have hD:0<(D A n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hs' : log (D A n:ℝ)<b*(log (H A n))^2 := (div_lt_iff₀ hsq).mp hs
    have h1 : log (D A n:ℝ)-c*(log (H A n))^2≤-((c-b)*(log (H A n))^2) := by linarith
    have hExp := Real.exp_le_exp.mpr h1
    rw [show log (D A n:ℝ)-c*(log (H A n))^2 = log (D A n:ℝ)+(-c)*(log (H A n))^2 by ring,Real.exp_add,Real.exp_log hD] at hExp
    exact hExp

#print axioms sharp_lower_divergence
#print axioms sharp_upper_vanish
end ErdosSarkozySharp
