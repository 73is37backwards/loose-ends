module
public import problems.erdos_0983.lean.growth.PolySmooth
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The complete polynomial-excess exponent, with the three low-excess
phases joined to the integer-degree envelope. -/
noncomputable def polyFullExponent (a : ℝ) : ℝ :=
  if a≤1/3 then 1/2 else if a≤7/15 then (5-9*a)/4 else if a≤1/2 then 2/3-a else polyExponent a

theorem polyExponent_half : polyExponent (1/2)=1/6 := by
  apply le_antisymm (wideExponent_le (by norm_num))
  have H := wideRate_le_exponent (a:=1/2) (d:=3) (by norm_num) (by norm_num)
  norm_num [polyRate] at H
  exact H

theorem polyExponent_antitone_half {a b:ℝ} (ha:1/2≤a) (hab:a≤b) : polyExponent b≤polyExponent a := by
  apply csSup_le (polyRates_nonempty b)
  rintro x ⟨d,hd,rfl⟩
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have H : polyRate b d≤polyRate a d := by
    unfold polyRate
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact H.trans (wideRate_le_exponent ha hd)

theorem polyExponent_one : polyExponent 1=0 := by
  apply le_antisymm
  · apply csSup_le (polyRates_nonempty 1)
    rintro x ⟨d,hd,rfl⟩
    have hdR : (3:ℝ)≤d := by exact_mod_cast hd
    unfold polyRate
    have H : 0≤1/(d:ℝ) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · by_contra! h
    let ε := min (1/4:ℝ) (-polyExponent 1/2)
    have he : 0<ε := lt_min (by norm_num) (by linarith)
    have he1 : ε≤1/4 := min_le_left _ _
    have he2 : ε≤ -polyExponent 1/2 := min_le_right _ _
    have H := wideExponent_pos (a:=1-ε) (by linarith) (by linarith)
    have J := polyExponent_lipschitz (a:=1-ε) (b:=1) (by linarith) (by norm_num)
    rw [show 1-ε-1= -ε by ring,abs_neg,abs_of_nonneg he.le,
      abs_of_nonneg (show 0≤polyExponent (1-ε)-polyExponent 1 by linarith)] at J
    linarith

theorem polyFullExponent_low {a:ℝ} (h:a≤1/3) : polyFullExponent a=1/2 := by rw [polyFullExponent,ite_eq_left h]

theorem polyFullExponent_middle {a:ℝ} (h₁:1/3≤a) (h₂:a≤7/15) : polyFullExponent a=(5-9*a)/4 := by
  unfold polyFullExponent
  split_ifs <;> linarith

theorem polyFullExponent_three {a:ℝ} (h₁:7/15≤a) (h₂:a≤1/2) : polyFullExponent a=2/3-a := by
  unfold polyFullExponent
  split_ifs <;> linarith

theorem polyFullExponent_high {a:ℝ} (h:1/2≤a) : polyFullExponent a=polyExponent a := by
  rcases h.eq_or_lt with he|hl
  · subst a
    rw [polyFullExponent_three (by norm_num) (by norm_num),polyExponent_half]
    norm_num
  · unfold polyFullExponent
    split_ifs <;> linarith

theorem polyFullExponent_one : polyFullExponent 1=0 := by rw [polyFullExponent_high (by norm_num),polyExponent_one]

theorem polyFullExponent_pos {a:ℝ} (ha:a<1) : 0<polyFullExponent a := by
  by_cases h:a≤1/2
  · unfold polyFullExponent
    split_ifs <;> linarith
  · rw [polyFullExponent_high (by linarith)]
    exact wideExponent_pos (by linarith) ha

theorem polyFullExponent_nonneg {a:ℝ} (ha:a≤1) : 0≤polyFullExponent a := by
  rcases ha.eq_or_lt with h|h
  · subst a; rw [polyFullExponent_one]
  · exact (polyFullExponent_pos h).le

theorem polyFullExponent_low_diff {a b:ℝ} (hab:a≤b) (hb:b≤1/2) :
    0≤polyFullExponent a-polyFullExponent b ∧ polyFullExponent a-polyFullExponent b≤(9/4)*(b-a) := by
  unfold polyFullExponent
  split_ifs <;> constructor <;> linarith

theorem polyFullExponent_high_diff {a b:ℝ} (ha:1/2≤a) (hab:a≤b) :
    0≤polyFullExponent a-polyFullExponent b ∧ polyFullExponent a-polyFullExponent b≤b-a := by
  have hb : 1/2≤b := ha.trans hab
  rw [polyFullExponent_high ha,polyFullExponent_high hb]
  have h := polyExponent_antitone_half ha hab
  have H := polyExponent_lipschitz ha hb
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr hab)] at H
  exact ⟨sub_nonneg.mpr h,by linarith⟩

theorem polyFullExponent_diff {a b:ℝ} (hab:a≤b) :
    0≤polyFullExponent a-polyFullExponent b ∧ polyFullExponent a-polyFullExponent b≤(9/4)*(b-a) := by
  by_cases hb:b≤1/2
  · exact polyFullExponent_low_diff hab hb
  by_cases ha:1/2≤a
  · have H := polyFullExponent_high_diff ha hab
    constructor <;> linarith
  · have H := polyFullExponent_low_diff (a:=a) (b:=1/2) (by linarith) (by norm_num)
    have J := polyFullExponent_high_diff (a:=1/2) (b:=b) (by norm_num) (by linarith)
    constructor <;> linarith

theorem polyFullExponent_antitone : Antitone polyFullExponent := fun _ _ hab => sub_nonneg.mp (polyFullExponent_diff hab).1

theorem polyFullExponent_abs_diff (a b:ℝ) : |polyFullExponent a-polyFullExponent b|≤(9/4)*|a-b| := by
  rcases le_total a b with h|h
  · have H := polyFullExponent_diff h
    rw [abs_of_nonneg H.1,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have H := polyFullExponent_diff h
    rw [abs_sub_comm a b,abs_sub_comm (polyFullExponent a) (polyFullExponent b),
      abs_of_nonneg H.1,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

theorem polyFullExponent_lipschitz : LipschitzWith (Real.toNNReal (9/4)) polyFullExponent :=
  LipschitzWith.of_dist_le' (fun a b=>by simpa only [Real.dist_eq] using polyFullExponent_abs_diff a b)

theorem polyFullExponent_continuous : Continuous polyFullExponent := polyFullExponent_lipschitz.continuous

#print axioms polyExponent_half
#print axioms polyExponent_one
#print axioms polyFullExponent_pos
#print axioms polyFullExponent_nonneg
#print axioms polyFullExponent_lipschitz
end Erdos983Intermediate.Growth
