module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SimplexShadow.Volume
open Set MeasureTheory MeasureTheory.Measure Finset
open scoped BigOperators Pointwise Matrix ENNReal

abbrev X (n : ℕ) := Fin n → ℝ
def closedS (n : ℕ) (b : ℝ) : Set (X n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ b}
def openS (n : ℕ) (b : ℝ) : Set (X n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < b}
abbrev unit (n : ℕ) := closedS n 1
def central (n : ℕ) (c : ℝ) : Set (X n) :=
  {x | c ≤ 1 - ∑ j, x j ∧ ∀ j, c ≤ x j}
def cap0 (n : ℕ) (a c : ℝ) : Set (X n) :=
  {x | -a ≤ 1 - ∑ j, x j ∧ 1 - ∑ j, x j < c ∧ ∀ j, 2*c ≤ (1-∑ k,x k)+x j}

theorem measurable_openS (n : ℕ) (b : ℝ) : MeasurableSet (openS n b) := by
  rw [openS, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_lt (by fun_prop) measurable_const

theorem finite_openS (n : ℕ) (b : ℝ) : volume (openS n b) ≠ ⊤ := by
  apply measure_ne_top_of_subset (s := Icc (0 : X n) (fun _ ↦ b)) _ isCompact_Icc.measure_ne_top
  intro x hx
  exact ⟨hx.1, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2.le⟩

private def sumPlane (n : ℕ) (b : ℝ) : AffineSubspace ℝ (X n) where
  carrier := {x | ∑ i, x i = b}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    change ∑ i, (c * (x i - y i) + z i) = b
    change ∑ i, x i = b at hx
    change ∑ i, y i = b at hy
    change ∑ i, z i = b at hz
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hx, hy, hz]
    ring

theorem null_sumPlane (n : ℕ) (hn : 0 < n) (b : ℝ) : volume {x : X n | ∑ i,x i = b} = 0 := by
  apply addHaar_affineSubspace volume (sumPlane n b)
  intro h
  let k : Fin n := ⟨0, hn⟩
  have H : Pi.single k (b+1) ∈ sumPlane n b := by rw [h]; trivial
  change ∑ i, Pi.single k (b+1) i = b at H
  simp at H

theorem openS_real_eq_closed (n : ℕ) (hn : 0 < n) (b : ℝ) :
    volume.real (openS n b) = volume.real (closedS n b) := by
  apply measureReal_congr
  have H : ∀ᵐ x : X n ∂volume, ∑ i, x i ≠ b := by
    simpa [ae_iff] using null_sumPlane n hn b
  filter_upwards [H] with x hx
  change ((∀ i,0 ≤ x i) ∧ ∑ i,x i < b) ↔ ((∀ i,0 ≤ x i) ∧ ∑ i,x i ≤ b)
  exact and_congr_right (fun _ ↦ (lt_iff_le_and_ne.trans (and_iff_left hx)))
  
theorem scale_openS (n : ℕ) (hn : 0 < n) (b : ℝ) :
    volume.real (openS n b) = (max 0 b)^n * volume.real (unit n) := by
  by_cases hb : 0 < b
  · have H : openS n b = b • openS n 1 := by
      ext x
      constructor
      · intro hx
        refine ⟨fun i ↦ x i / b, ⟨fun i ↦ div_nonneg (hx.1 i) hb.le, ?_⟩, ?_⟩
        · rw [← Finset.sum_div]; exact (div_lt_one hb).2 hx.2
        · ext i; change b * (x i / b) = x i; field_simp
      · rintro ⟨y,hy,rfl⟩
        refine ⟨fun i ↦ mul_nonneg hb.le (hy.1 i), ?_⟩
        change ∑ i, b*y i < b
        rw [← mul_sum]; nlinarith [hy.2]
    rw [H, measureReal_def, addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      Module.finrank_pi, Fintype.card_fin, abs_of_nonneg (pow_nonneg hb.le _), max_eq_right hb.le]
    exact congrArg (b^n * ·) (openS_real_eq_closed n hn 1)
  · have hbn := le_of_not_gt hb
    have H : openS n b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact (not_lt_of_ge ((Finset.sum_nonneg fun i _ ↦ hx.1 i).trans' hbn)) hx.2
    simp [H, max_eq_left hbn, hn.ne']


theorem scale_closedS (n : ℕ) (hn : 0 < n) (b : ℝ) :
    volume.real (closedS n b) = (max 0 b)^n * volume.real (unit n) := by
  rw [← openS_real_eq_closed n hn, scale_openS n hn]

theorem central_real (n : ℕ) (hn : 0 < n) (c : ℝ) :
    volume.real (central n c) = (max 0 (1-((n:ℝ)+1)*c))^n * volume.real (unit n) := by
  let k : X n := fun _ ↦ -c
  have H : central n c = (fun x : X n ↦ x + k) ⁻¹' closedS n (1-((n:ℝ)+1)*c) := by
    ext x
    change (c ≤ 1 - ∑ j,x j ∧ ∀j,c ≤ x j) ↔
      ((∀ j,0 ≤ x j + -c) ∧ ∑ j,(x j + -c) ≤ 1 - ((n:ℝ)+1)*c)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · rintro ⟨h,h'⟩; exact ⟨fun j ↦ by linarith [h' j], by linarith⟩
    · rintro ⟨h,h'⟩; exact ⟨by linarith, fun j ↦ by linarith [h j]⟩
  rw [H, measureReal_def, measure_preimage_add_right]
  exact scale_closedS n hn _

private def slopeM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.replicateCol Unit (fun _ ↦ (-1:ℝ)) * Matrix.replicateRow Unit (fun _ ↦ (1:ℝ))

private theorem slopeM_det (n : ℕ) : (slopeM n).det = 1 - n := by
  rw [slopeM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]; ring

private theorem slopeM_apply (n : ℕ) (x : X n) (i : Fin n) :
    (slopeM n).toLin' x i = x i - ∑ j,x j := by
  rw [Matrix.toLin'_apply, slopeM, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow, ← sum_neg_distrib]

/-- Affine Jacobian of the cap coordinates, for arbitrary sets. -/
theorem capJacobian (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (s : Set (X n)) :
    volume.real ((fun x : X n ↦ fun i ↦ 1-(∑j,x j)+x i-2*c) ⁻¹' s) =
      volume.real s / ((n:ℝ)-1) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  let k : X n := fun _ ↦ 1-2*c
  have H : (fun x : X n ↦ fun i ↦ 1-(∑j,x j)+x i-2*c) =
      (fun z : X n ↦ z + k) ∘ (slopeM n).toLin' := by
    ext x i
    change _ = (slopeM n).toLin' x i + (1-2*c)
    rw [slopeM_apply]; ring
  have hd : LinearMap.det (slopeM n).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin',slopeM_det]; linarith
  rw [H, preimage_comp, measureReal_def, addHaar_preimage_linearMap volume hd,
    measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    LinearMap.det_toLin', slopeM_det, abs_inv, abs_of_neg (by linarith : 1 - (n:ℝ) < 0)]
  simp only [measureReal_def, neg_sub]
  ring

theorem cap0_real (n : ℕ) (hn : 2 ≤ n) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 2*c=((n:ℝ)-1)*a) :
    volume.real (cap0 n a c) =
      ((max 0 (1-((n:ℝ)+1)*c))^n - (max 0 (1-2*((n:ℝ)+1)*c))^n) *
        volume.real (unit n) / ((n:ℝ)-1) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hc' : 0 ≤ c := by nlinarith [mul_nonneg (sub_nonneg.mpr hn'.le) ha]
  let hi := 1-((n:ℝ)+1)*c
  let lo := 1-2*((n:ℝ)+1)*c
  have hsub : openS n lo ⊆ openS n hi := by
    intro x hx
    refine ⟨hx.1, hx.2.trans_le ?_⟩
    dsimp [lo,hi]
    nlinarith [mul_nonneg (show 0≤(n:ℝ)+1 by positivity) hc']
  have H : cap0 n a c =
      (fun x : X n ↦ fun i ↦ 1-(∑j,x j)+x i-2*c) ⁻¹' (openS n hi \ openS n lo) := by
    ext x
    let z : X n := fun i ↦ 1-(∑j,x j)+x i-2*c
    have hz : (∑j,z j) = 1+((n:ℝ)-1)*(1-∑j,x j)-2*n*c := by
      simp only [z,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    change (-a ≤ 1-∑j,x j ∧ 1-∑j,x j<c ∧ ∀j,2*c ≤ (1-∑k,x k)+x j) ↔
      (((∀j,0≤z j) ∧ ∑j,z j<hi) ∧ ¬((∀j,0≤z j) ∧ ∑j,z j<lo))
    have L : lo ≤ ∑j,z j ↔ -a ≤ 1-∑j,x j := by
      rw [hz]; dsimp [lo]
      calc
        _ ↔ ((n:ℝ)-1)*(-a) ≤ ((n:ℝ)-1)*(1-∑j,x j) := by
          constructor <;> intro H <;> nlinarith only [H,hc]
        _ ↔ _ := mul_le_mul_iff_right₀ (by linarith)
    have U : (∑j,z j) < hi ↔ 1-∑j,x j<c := by
      rw [hz]; dsimp [hi]
      convert (mul_lt_mul_iff_right₀ (show 0 < (n:ℝ)-1 by linarith) :
        ((n:ℝ)-1)*(1-∑j,x j) < ((n:ℝ)-1)*c ↔ _) using 1
      constructor <;> intro h <;> linarith
    have Z : (∀j,0≤z j) ↔ (∀j,2*c ≤ (1-∑k,x k)+x j) :=
      forall_congr' fun j ↦ sub_nonneg
    rw [← L, ← U, ← Z, ← not_lt]
    tauto
  rw [H,capJacobian _ hn,measureReal_sdiff hsub (measurable_openS _ _) (finite_openS _ _),
    scale_openS _ (by omega),scale_openS _ (by omega)]
  dsimp [hi,lo]; ring


theorem finite_closedS (n : ℕ) (b : ℝ) : volume (closedS n b) ≠ ⊤ := by
  apply measure_ne_top_of_subset (s := Icc (0 : X n) (fun _ ↦ b)) _ isCompact_Icc.measure_ne_top
  intro x hx
  exact ⟨hx.1,fun i ↦ (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

theorem unit_pos (n : ℕ) (hn : 0 < n) : 0 < volume.real (unit n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let k := (n:ℝ)⁻¹
  have hk : 0 < k := inv_pos.mpr hn'
  have H : Set.Icc (0 : X n) (fun _ ↦ k) ⊆ unit n := by
    intro x hx
    refine ⟨hx.1, (sum_le_sum (fun j _ ↦ hx.2 j)).trans ?_⟩
    simp [k,hn'.ne']
  have hb : (0 : X n) ≤ fun _ ↦ k := fun _ ↦ hk.le
  have pos : 0 < volume.real (Set.Icc (0 : X n) (fun _ ↦ k)) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal hb]
    apply prod_pos; intro i _; simpa using hk
  exact pos.trans_le (measureReal_mono H (finite_closedS n 1))

end SimplexShadow.Volume
