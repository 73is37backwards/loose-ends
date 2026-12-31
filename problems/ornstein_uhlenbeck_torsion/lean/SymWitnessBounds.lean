module
public import problems.ornstein_uhlenbeck_torsion.lean.SymTransfer
public import problems.ornstein_uhlenbeck_torsion.lean.SymScalar

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {d : ℕ} {μ : Measure α}

theorem sym_center_good_inside (P : HDProcess d μ 0 0) (ω : α)
    (hω : ω ∈ hdGood P 3 (1/100000)) :
    ∀ t ∈ Icc 0 (3:ℝ), symInside (P.X t ω) (P.Q t ω) := by
  intro t ht
  have hh := hω t ht
  obtain ⟨h0,h1⟩ := sym_deterministicX_bounds (x:=0) (by norm_num) (by norm_num) ht.1
  apply sym_good_inside h0 h1
  · exact hh.1
  · simpa only [deterministicQ,hdQlimit,zero_pow (by norm_num : (2:ℕ)≠0)] using hh.2
  · simpa [symDeterministicGap,deterministicQ] using sym_center_margin ht.1 ht.2

theorem sym_right_good_inside (P : HDProcess d μ (1/5) 0) (ω : α)
    (hω : ω ∈ hdGood P (9/10) (1/100000)) :
    ∀ t ∈ Icc 0 (9/10:ℝ), symInside (P.X t ω) (P.Q t ω) := by
  intro t ht
  have hh := hω t ht
  obtain ⟨h0,h1⟩ := sym_deterministicX_bounds (x:=1/5) (by norm_num) (by norm_num) ht.1
  apply sym_good_inside h0 h1
  · exact hh.1
  · simpa only [deterministicQ,hdQlimit,zero_pow (by norm_num : (2:ℕ)≠0)] using hh.2
  · simpa [symDeterministicGap,deterministicQ] using sym_right_margin ht.1 ht.2

theorem sym_mid_good_outside (P : HDProcess d μ (1/10) 0) (ω : α)
    (hω : ω ∈ hdGood P (8/5) (1/100000)) :
    ¬symInside (P.X (8/5) ω) (P.Q (8/5) ω) := by
  have hh := hω (8/5) ⟨by norm_num,le_rfl⟩
  obtain ⟨h0,h1⟩ := sym_deterministicX_bounds (x:=1/10) (t:=8/5)
    (by norm_num) (by norm_num) (by norm_num)
  have he := sym_good_outside h0 h1 hh.1
    (by simpa only [deterministicQ,hdQlimit,zero_pow (by norm_num : (2:ℕ)≠0)] using hh.2)
    sym_mid_margin
  exact fun hi => (not_lt_of_ge he.le) hi.2

variable [IsProbabilityMeasure μ]

theorem sym_center_mean_lower (F : SymProcessFamily d μ)
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) :
    (299/100:ℝ) < (symMeanExit (F.process 0 0 le_rfl)).toReal := by
  let P := F.process 0 0 le_rfl
  have hbad := sym_bad_small P (by norm_num : (0:ℝ)≤3) (by norm_num)
    rfl hd
  have he := sym_mean_lower_of_good P (F.exitMeas 0 0 le_rfl)
    (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤1/10000)
    (by norm_num) hbad (sym_center_good_inside P)
  have hf : symMeanExit P ≠ ⊤ := ne_top_of_le_ne_top (by norm_num)
    (sym_mean_le_eight F hd sym_center_inside le_rfl)
  have hre := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).2 he
  rw [ENNReal.toReal_ofReal (by norm_num)] at hre
  change (299/100:ℝ) < (symMeanExit P).toReal
  linarith

theorem sym_right_mean_lower (F : SymProcessFamily d μ)
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) :
    (89/100:ℝ) < (symMeanExit (F.process (1/5) 0 le_rfl)).toReal := by
  let P := F.process (1/5) 0 le_rfl
  have hbad := sym_bad_small P (by norm_num : (0:ℝ)≤9/10) (by norm_num)
    rfl hd
  have he := sym_mean_lower_of_good P (F.exitMeas (1/5) 0 le_rfl)
    (by norm_num : (0:ℝ)≤9/10) (by norm_num : (0:ℝ)≤1/10000)
    (by norm_num) hbad (sym_right_good_inside P)
  have hf : symMeanExit P ≠ ⊤ := ne_top_of_le_ne_top (by norm_num)
    (sym_mean_le_eight F hd sym_right_inside le_rfl)
  have hre := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).2 he
  rw [ENNReal.toReal_ofReal (by norm_num)] at hre
  change (89/100:ℝ) < (symMeanExit P).toReal
  linarith

theorem sym_mid_mean_upper (F : SymProcessFamily d μ)
    (hd : (10^22:ℝ) ≤ (d:ℝ)+1) :
    (symMeanExit (F.process (1/10) 0 le_rfl)).toReal < (161/100:ℝ) := by
  let P := F.process (1/10) 0 le_rfl
  have hbad := sym_bad_small P (by norm_num : (0:ℝ)≤8/5) (by norm_num)
    rfl hd
  have hs := sym_survival_le_of_good_outside P (by norm_num : (0:ℝ)≤8/5)
    (by norm_num : (0:ℝ)≤1/10000) hbad (sym_mid_good_outside P)
  have he := sym_mean_le_restart F hd sym_mid_inside le_rfl
    (T:=8/5) (by norm_num)
  have hpre : symMeanExit P ≤ ENNReal.ofReal (8/5:ℝ)+8*ENNReal.ofReal (1/10000:ℝ) :=
    he.trans (by gcongr)
  have hb : ENNReal.ofReal (8/5:ℝ)+8*ENNReal.ofReal (1/10000:ℝ) =
      ENNReal.ofReal (8/5+8/10000:ℝ) := by
    conv_lhs => rw [show (8:ℝ≥0∞)=ENNReal.ofReal (8:ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; ring
  rw [hb] at hpre
  have hf : symMeanExit P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpre
  have hre := (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).2 hpre
  rw [ENNReal.toReal_ofReal (by norm_num)] at hre
  change (symMeanExit P).toReal < (161/100:ℝ)
  linarith

end OrnsteinUhlenbeckTorsion
