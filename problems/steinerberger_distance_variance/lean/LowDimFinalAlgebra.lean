module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace DistanceVariance
open Real

def diskMean : ℝ := 128 / (45 * π)
def fourMean : ℝ := 16384 / (4725 * π)
def fourChord : ℝ := 64 / (15 * π)
def fourThreshold : ℝ := 1 / (2 * (9*fourMean/8 - 4/5))

theorem diskMean_bounds : 0 < diskMean ∧ diskMean < 1 := by
  unfold diskMean
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
  linarith [Real.pi_gt_d6]

theorem disk_coarse_strict (e : ℝ) (he : 1 < e) :
    1-diskMean^2 < (12/π^2-1)*e^2 := by
  have hp := Real.pi_pos
  have hb : (903:ℝ)/1000 < diskMean := by
    unfold diskMean
    apply (lt_div_iff₀ (by positivity : 0<45*π)).2
    linarith [Real.pi_lt_d6]
  have hpi : π^2 < (3142/1000:ℝ)^2 := by nlinarith [Real.pi_lt_d6]
  have hk : (12/((3142/1000:ℝ)^2)) < 12/π^2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpi
  have hsq : (903/1000:ℝ)^2 ≤ diskMean^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤903/1000) hb.le]
  have he2 : 1 < e^2 := by nlinarith
  have hpos : 0 < 12/π^2-1 := by linarith
  have H := mul_lt_mul_of_pos_left he2 hpos
  nlinarith

theorem three_coarse_strict (e : ℝ) (he : 10/9 < e) : 174/1225 < e^2/8 := by
  have hp : (0:ℝ)<10/9 := by norm_num
  have h := mul_self_lt_mul_self hp.le he
  nlinarith

theorem four_bounds : 11037/10000 < fourMean ∧ fourMean < 11038/10000 ∧
    0 < fourChord ∧ fourChord < 13582/10000 ∧ 1131/1000 < fourThreshold := by
  have hb0 : 11037/10000 < fourMean := by
    unfold fourMean
    apply (lt_div_iff₀ (by positivity : 0<4725*π)).2
    linarith [Real.pi_lt_d6]
  have hb1 : fourMean < 11038/10000 := by
    unfold fourMean
    apply (div_lt_iff₀ (by positivity : 0<4725*π)).2
    linarith [Real.pi_gt_d6]
  have hk0 : 0<fourChord := by unfold fourChord; positivity
  have hk1 : fourChord < 13582/10000 := by
    unfold fourChord
    apply (div_lt_iff₀ (by positivity : 0<15*π)).2
    linarith [Real.pi_gt_d6]
  have hT : 1131/1000 < fourThreshold := by
    unfold fourThreshold
    apply (lt_div_iff₀ (by linarith : 0<2*(9*fourMean/8-4/5))).2
    linarith
  exact ⟨hb0,hb1,hk0,hk1,hT⟩

theorem four_numeric :
    (2/fourChord^2-1)*(117/100)^2 > 4/3-fourMean^2 ∧
    2*(117/100)*(9*fourMean/8-691/720) < 2/3 ∧
    fourThreshold-fourMean > 1/(54*fourThreshold) := by
  obtain ⟨hb0,hb1,hk0,hk1,hT⟩ := four_bounds
  have hks : fourChord^2 < (13582/10000:ℝ)^2 := by
    simpa [pow_two] using (mul_self_lt_mul_self hk0.le hk1)
  have hki : 2/(13582/10000:ℝ)^2 < 2/fourChord^2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hks
  have hbs : (11037/10000:ℝ)^2 ≤ fourMean^2 := by
    simpa [pow_two] using (mul_self_le_mul_self (by norm_num : (0:ℝ)≤11037/10000) hb0.le)
  have hTpos : 0<fourThreshold := by linarith
  have hi : 1/(54*fourThreshold) < 1/54 :=
    (div_lt_iff₀ (by positivity : 0<54*fourThreshold)).2 (by linarith)
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · linarith

theorem four_midrange_strict (e : ℝ) :
    0 < (e-fourMean)^2 - 2*(e/fourThreshold-1)/27 := by
  obtain ⟨_,_,_,_,hT⟩ := four_bounds
  have hTp : 0<fourThreshold := by linarith
  have H := four_numeric.2.2
  let u := 1/(27*fourThreshold)
  have hu : 0<u := by dsimp [u]; positivity
  have huT : u*fourThreshold=1/27 := by dsimp [u]; field_simp
  have hU : 2*(fourThreshold-fourMean)>u := by
    dsimp [u]
    have he : 2*(1/(54*fourThreshold))=1/(27*fourThreshold) := by ring
    linarith
  have hs : 0 < u*(2*(fourThreshold-fourMean)-u) := mul_pos hu (sub_pos.mpr hU)
  have hsq : 0 ≤ (e-fourMean-u)^2 := sq_nonneg _
  have hrel : (e-fourMean)^2 - 2*(e/fourThreshold-1)/27 =
      (e-fourMean-u)^2 + u*(2*(fourThreshold-fourMean)-u) := by dsimp [u]; field_simp; ring
  rw [hrel]
  linarith

theorem four_coarse_strict (e : ℝ) (he : 117/100 ≤ e) :
    4/3-fourMean^2 < (2/fourChord^2-1)*e^2 := by
  obtain ⟨_,_,hk0,hk1,_⟩ := four_bounds
  have hpos : 0<2/fourChord^2-1 := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ (by positivity : 0<fourChord^2)).2
    nlinarith [mul_self_le_mul_self hk0.le hk1.le]
  have hsq : (117/100:ℝ)^2≤e^2 := by simpa [pow_two] using mul_self_le_mul_self (by norm_num : (0:ℝ)≤117/100) he
  exact four_numeric.1.trans_le (mul_le_mul_of_nonneg_left hsq hpos.le)

#print axioms disk_coarse_strict
#print axioms three_coarse_strict
#print axioms four_numeric
#print axioms four_midrange_strict
#print axioms four_coarse_strict
end DistanceVariance
