module

public import problems.homogeneous_finite_sections.lean.Basic

/-!
# Finite matrix sections versus the integral operator on an interval

For a homogeneous kernel of degree `-1`, decreasing in each variable, the `ℓ_p` norm of the
`n × n` section `K (i, j)` is compared with the `L_p` norm of the integral operator.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HomogeneousSections

/-- The norm on `ℓ_p` of the finite section `(K i j)`, `1 ≤ i, j ≤ n`, tested on nonnegative
vectors. -/
noncomputable def sectionNorm (p : ℝ) (n : ℕ) (K : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  sInf {C | ∀ c : ℕ → ℝ≥0∞,
    (∑ i ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (K i j) * c j) ^ p) ^ (1 / p) ≤
      C * (∑ j ∈ Finset.Icc 1 n, c j ^ p) ^ (1 / p)}

/-- The `i`-th cell of length one to the right of `a`. -/
private def cell (a : ℝ) (i : ℕ) : Set ℝ := Ico (a + i - 1) (a + i)

private lemma volume_cell (a : ℝ) (i : ℕ) : volume (cell a i) = 1 := by
  rw [cell, Real.volume_Ico, show a + i - (a + i - 1) = 1 by ring, ENNReal.ofReal_one]

private lemma setLIntegral_cell_const (a : ℝ) (i : ℕ) (C : ℝ≥0∞) :
    ∫⁻ _ in cell a i, C = C := by
  rw [setLIntegral_const, volume_cell, mul_one]

private lemma lintegral_Ico_eq_sum_cell (a : ℝ) (n : ℕ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ico a (a + n), g x = ∑ i ∈ Finset.Icc 1 n, ∫⁻ x in cell a i, g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : cell a (n + 1) = Ico (a + n) (a + (n + 1 : ℕ)) := by
      rw [cell]
      congr 1
      push_cast
      ring
    have h1 : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have h2 : a + n ≤ a + (n + 1 : ℕ) := by
      push_cast
      linarith
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← ih, hc,
      ← Ico_union_Ico_eq_Ico h1 h2, lintegral_union measurableSet_Ico]
    exact Ico_disjoint_Ico_same

private lemma lintegral_Ioo_eq_sum_cell (a : ℝ) (n : ℕ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a (n + a), g x = ∑ i ∈ Finset.Icc 1 n, ∫⁻ x in cell a i, g x := by
  rw [add_comm, setLIntegral_congr Ioo_ae_eq_Ico, lintegral_Ico_eq_sum_cell]

private lemma rpow_setLIntegral_cell_le {p : ℝ} (hp : 1 < p) (a : ℝ) (i : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ y in cell a i, f y) ^ p ≤ ∫⁻ y in cell a i, f y ^ p := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (cell a i)) hpq
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_cell_const] at h
  have h' := ENNReal.rpow_le_rpow h hpq.nonneg
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpq.ne_zero, ENNReal.rpow_one] at h'

/-- The integral operator on `(1, n + 1)` is bounded by the `n × n` section. -/
theorem opNorm_le_sectionNorm {p : ℝ} {n : ℕ} {K : ℝ → ℝ → ℝ} (hp : 1 < p)
    (anti : ∀ x x' y y', 0 < x → x ≤ x' → 0 < y → y ≤ y' → K x' y' ≤ K x y) :
    opNorm p (Ioo 1 ((n : ℝ) + 1)) K ≤ sectionNorm p n K := by
  have hp0 : 0 ≤ p := by linarith
  refine le_sInf fun C hC => sInf_le fun f hf => ?_
  have hcell : ∀ i ∈ Finset.Icc 1 n, ∀ x ∈ cell 1 i, (i : ℝ) ≤ x ∧ (0 : ℝ) < i := by
    intro i hi x hx
    refine ⟨?_, Nat.cast_pos.2 (Finset.mem_Icc.1 hi).1⟩
    have := hx.1
    linarith
  set c : ℕ → ℝ≥0∞ := fun j => ∫⁻ y in cell 1 j, f y with hc
  have hL : ∫⁻ x in Ioo 1 ((n : ℝ) + 1),
        (∫⁻ y in Ioo 1 ((n : ℝ) + 1), ENNReal.ofReal (K x y) * f y) ^ p ≤
      ∑ i ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (K i j) * c j) ^ p := by
    rw [lintegral_Ioo_eq_sum_cell]
    refine Finset.sum_le_sum fun i hi => ?_
    refine (setLIntegral_mono measurable_const fun x hx => ?_).trans_eq
      (setLIntegral_cell_const 1 i _)
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [lintegral_Ioo_eq_sum_cell]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hc, ← lintegral_const_mul _ hf]
    refine setLIntegral_mono (hf.const_mul _) fun y hy => ?_
    obtain ⟨hix, hi0⟩ := hcell i hi x hx
    obtain ⟨hjy, hj0⟩ := hcell j hj y hy
    gcongr
    exact anti _ _ _ _ hi0 hix hj0 hjy
  have hR : ∑ j ∈ Finset.Icc 1 n, c j ^ p ≤ ∫⁻ y in Ioo 1 ((n : ℝ) + 1), f y ^ p := by
    rw [lintegral_Ioo_eq_sum_cell]
    exact Finset.sum_le_sum fun j _ => rpow_setLIntegral_cell_le hp 1 j hf
  have h0 : 0 ≤ 1 / p := one_div_nonneg.2 hp0
  calc _ ≤ _ := ENNReal.rpow_le_rpow hL h0
    _ ≤ C * (∑ j ∈ Finset.Icc 1 n, c j ^ p) ^ (1 / p) := hC c
    _ ≤ _ := by gcongr

/-- The `n × n` section is bounded by `1 + h` times the integral operator on `(h, n + h)`. -/
theorem sectionNorm_le_opNorm {p : ℝ} {n : ℕ} {K : ℝ → ℝ → ℝ} (hp : 1 < p)
    (hom : ∀ t x y, 0 < t → 0 < x → 0 < y → K (t * x) (t * y) = K x y / t)
    (anti : ∀ x x' y y', 0 < x → x ≤ x' → 0 < y → y ≤ y' → K x' y' ≤ K x y)
    {h : ℝ} (hh : 0 < h) :
    sectionNorm p n K ≤ ENNReal.ofReal (1 + h) * opNorm p (Ioo h ((n : ℝ) + h)) K := by
  have hp0 : 0 ≤ p := by linarith
  have h1 : (0 : ℝ) < 1 + h := by linarith
  have hne : ENNReal.ofReal (1 + h) ≠ 0 := (ENNReal.ofReal_pos.2 h1).ne'
  have htop : ENNReal.ofReal (1 + h) ≠ ∞ := ENNReal.ofReal_ne_top
  refine (ENNReal.div_le_iff' hne htop).1 (le_sInf fun C hC => ?_)
  refine (ENNReal.div_le_iff' hne htop).2 (sInf_le fun c => ?_)
  set f : ℝ → ℝ≥0∞ :=
    fun y => ∑ j ∈ Finset.Icc 1 n, (cell h j).indicator (fun _ => c j) y with hfdef
  have hf : Measurable f :=
    Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_Ico
  have hfc : ∀ j ∈ Finset.Icc 1 n, ∀ y ∈ cell h j, f y = c j := by
    intro j hj y hy
    rw [hfdef]
    dsimp only
    rw [Finset.sum_eq_single_of_mem j hj, indicator_of_mem hy]
    intro k _ hkj
    refine indicator_of_notMem (fun hk => hkj ?_) _
    have a1 : (k : ℝ) < j + 1 := by linarith [hk.1, hy.2]
    have a2 : (j : ℝ) < k + 1 := by linarith [hk.2, hy.1]
    have b1 : k < j + 1 := by exact_mod_cast a1
    have b2 : j < k + 1 := by exact_mod_cast a2
    omega
  -- every point of the `i`-th cell is positive and at most `(1 + h) * i`
  have hcell : ∀ i ∈ Finset.Icc 1 n, ∀ x ∈ cell h i, 0 < x ∧ x ≤ (1 + h) * i := by
    intro i hi x hx
    have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.2 (Finset.mem_Icc.1 hi).1
    have := le_mul_of_one_le_right hh.le hi1
    constructor
    · linarith [hx.1]
    · linarith [hx.2]
  have hK : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, ∀ x ∈ cell h i, ∀ y ∈ cell h j,
      ENNReal.ofReal (K i j) ≤ ENNReal.ofReal (1 + h) * ENNReal.ofReal (K x y) := by
    intro i hi j hj x hx y hy
    have hi0 : (0 : ℝ) < i := Nat.cast_pos.2 (Finset.mem_Icc.1 hi).1
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (Finset.mem_Icc.1 hj).1
    have hle := anti _ _ _ _ (hcell i hi x hx).1 (hcell i hi x hx).2
      (hcell j hj y hy).1 (hcell j hj y hy).2
    rw [hom _ _ _ h1 hi0 hj0, div_le_iff₀' h1] at hle
    rw [← ENNReal.ofReal_mul h1.le]
    exact ENNReal.ofReal_le_ofReal hle
  have hL : ∑ i ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (K i j) * c j) ^ p ≤
      ENNReal.ofReal (1 + h) ^ p * ∫⁻ x in Ioo h ((n : ℝ) + h),
        (∫⁻ y in Ioo h ((n : ℝ) + h), ENNReal.ofReal (K x y) * f y) ^ p := by
    rw [lintegral_Ioo_eq_sum_cell, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 htop)]
    refine (setLIntegral_cell_const h i _).symm.trans_le
      (setLIntegral_mono' measurableSet_Ico fun x hx => ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [lintegral_Ioo_eq_sum_cell, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← lintegral_const_mul' _ _ htop]
    refine (setLIntegral_cell_const h j _).symm.trans_le
      (setLIntegral_mono' measurableSet_Ico fun y hy => ?_)
    rw [hfc j hj y hy, ← mul_assoc]
    gcongr
    exact hK i hi j hj x hx y hy
  have hR : ∫⁻ y in Ioo h ((n : ℝ) + h), f y ^ p = ∑ j ∈ Finset.Icc 1 n, c j ^ p := by
    rw [lintegral_Ioo_eq_sum_cell]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine (setLIntegral_congr_fun measurableSet_Ico fun y hy => ?_).trans
      (setLIntegral_cell_const h j _)
    exact congrArg (· ^ p) (hfc j hj y hy)
  have h0 : 0 ≤ 1 / p := one_div_nonneg.2 hp0
  refine (ENNReal.rpow_le_rpow hL h0).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by linarith : p ≠ 0), ENNReal.rpow_one, mul_assoc, ← hR]
  gcongr
  exact hC f hf

end HomogeneousSections
