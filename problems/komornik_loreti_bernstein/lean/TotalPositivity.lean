module

public import problems.komornik_loreti_bernstein.lean.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Instances.Matrix

/-!
# Total positivity of truncated powers of the cosine

If `p < α` and every open interval of length `π` contains at most `p + 2` nodes, then all minors of
the kernel `cos₊ ^ α (x - l)`, with `l` restricted to the nodes, are nonnegative.
-/

@[expose] public section

namespace KomornikLoreti

open Set Real Filter Matrix
open scoped Topology

/-- Every open interval of length `π` contains at most `q` points of `U`. -/
def Sparse (q : ℕ) (U : Finset ℝ) : Prop := ∀ y, (U.filter fun u => |y - u| < π / 2).card ≤ q

lemma card_ahead_le {p : ℕ} {U C : Finset ℝ} (hU : Sparse (p + 2) U) (hCU : C ⊆ U) {k l y : ℝ}
    (hkU : k ∈ U) (hlU : l ∈ U) (hC : ∀ c ∈ C, c < k) (hkl : k < l) (hk : |y - k| < π / 2)
    (hl : |y - l| < π / 2) : (ahead C y).card ≤ p := by
  have h1 : insert l (insert k (ahead C y)) ⊆ U.filter fun u => |y - u| < π / 2 := by
    intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hu
    · exact Finset.mem_filter.2 ⟨hlU, hl⟩
    · exact Finset.mem_filter.2 ⟨hkU, hk⟩
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨hCU h2, abs_lt.2
        ⟨by linarith [hC u h2, (abs_lt.1 hk).1], by linarith⟩⟩
  have hk' : k ∉ ahead C y := fun h => (hC k (Finset.mem_filter.1 h).1).false
  have hl' : l ∉ insert k (ahead C y) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hkl.ne', fun h => (hkl.trans (hC l (Finset.mem_filter.1 h).1)).false⟩
  have h2 := (Finset.card_le_card h1).trans (hU y)
  rw [Finset.card_insert_of_notMem hl', Finset.card_insert_of_notMem hk'] at h2
  omega

lemma ahead_insert_of_le {C : Finset ℝ} {k y : ℝ} (h : k + π / 2 ≤ y) :
    ahead (insert k C) y = ahead C y := by
  rw [ahead, Finset.filter_insert, ite_eq_right (by linarith)]
  rfl

theorem det_ker_nonneg {p : ℕ} {α : ℝ} (hα : (p : ℝ) < α) {U : Finset ℝ}
    (hU : Sparse (p + 2) U) : ∀ (r : ℕ) (C : Finset ℝ) (l x : Fin r → ℝ), C ⊆ U → (∀ j, l j ∈ U) →
      StrictMono l → StrictMono x → (∀ c ∈ C, ∀ j, c < l j) →
      0 ≤ (Matrix.of fun i j => ker α C (x i) (l j)).det := by
  intro r
  induction r with
  | zero => intro C l x _ _ _ _ _; simp
  | succ r ih =>
    intro C l x hCU hlU hl hx hC
    set k := l 0 with hk
    set A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j => ker α C (x i) (l j) with hA
    have hkl : ∀ j : Fin r, k < l j.succ := fun j => hl (Fin.succ_pos j)
    have hCk : ∀ c ∈ C, c < k := fun c hc => hC c hc 0
    have hkC : k ∉ C := fun h => (hCk k h).false
    have hx0 : ∀ i, x 0 ≤ x i := fun i => hx.monotone (Fin.zero_le i)
    by_cases h0 : |x 0 - k| < π / 2
    swap
    · refine le_of_eq (Eq.symm ?_)
      rw [abs_lt, not_and_or, not_lt, not_lt] at h0
      rcases h0 with h0 | h0
      · refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ker_of_not_active fun h => ?_
        have : k ≤ l j := hl.monotone (Fin.zero_le j)
        linarith [(abs_lt.1 h).1]
      · refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i => ker_of_not_active fun h => ?_
        linarith [(abs_lt.1 h).2, hx0 i]
    set d : Fin (r + 1) → ℝ := fun i => ker α C (x i) k with hd
    set c : Fin r → ℝ := fun i => d i.succ / d i.castSucc with hc
    set v : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j =>
      ker α C (x i.succ) (l j.succ) - c i * ker α C (x i.castSucc) (l j.succ) with hv
    have hact : ∀ i, d i ≠ 0 → |x i - k| < π / 2 := fun i h => by
      by_contra h1
      exact h (ker_of_not_active h1)
    have hprev : ∀ i : Fin r, |x i.succ - k| < π / 2 → |x i.castSucc - k| < π / 2 := fun i h =>
      abs_lt.2 ⟨by linarith [(abs_lt.1 h0).1, hx0 i.castSucc],
        by linarith [(abs_lt.1 h).2, hx (Fin.castSucc_lt_succ (i := i))]⟩
    have hdet : A.det = d 0 * v.det := by
      let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        Matrix.of (Fin.cases (A 0) fun i j => A i.succ j - c i * A i.castSucc j)
      have h1 : A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred c (fun j => rfl)
        fun i j => (sub_add_cancel (A i.succ j) (c i * A i.castSucc j)).symm
      have h2 : ∀ i : Fin r, B i.succ 0 = 0 := fun i => by
        change d i.succ - d i.succ / d i.castSucc * d i.castSucc = 0
        by_cases h : d i.succ = 0
        · simp [h]
        · have := (ker_pos (α := α) hCk (hprev i (hact _ h))).ne'
          rw [div_mul_cancel₀ _ this, sub_self]
      rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [h2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
        one_mul]
      congr 1
    rw [hdet]
    refine mul_nonneg (ker_nonneg hCk) ?_
    refine det_nonneg_of_inHull (fun i => {u | ∃ t, x i.castSucc < t ∧ t ≤ x i.succ ∧
      u = fun j => ker α (insert k C) t (l j.succ)}) v (fun u hu => ?_) fun i => ?_
    · choose t h1 h2 h3 using hu
      have hu' : u = Matrix.of fun i j => ker α (insert k C) (t i) (l j.succ) := by
        ext i j
        rw [h3 i]
        rfl
      rw [hu']
      refine ih (insert k C) (fun j => l j.succ) t (Finset.insert_subset (hlU 0) hCU)
        (fun j => hlU _) (fun a b h => hl (Fin.succ_lt_succ_iff.2 h)) (fun a b h => ?_) ?_
      · refine (h2 a).trans_lt (lt_of_le_of_lt (hx.monotone ?_) (h1 b))
        exact Fin.succ_le_castSucc_iff.2 h
      · intro e he j
        rcases Finset.mem_insert.1 he with rfl | he
        · exact hkl j
        · exact (hCk e he).trans (hkl j)
    by_cases hs : |x i.succ - k| < π / 2
    swap
    · -- the row is not active at the eliminated node
      have h1 : c i = 0 := by
        change ker α C (x i.succ) k / _ = 0
        rw [ker_of_not_active hs, zero_div]
      have h2 : k + π / 2 ≤ x i.succ := by
        by_contra h
        exact hs (abs_lt.2 ⟨by linarith [(abs_lt.1 h0).1, hx0 i.succ], by linarith⟩)
      refine InHull.of_mem ⟨x i.succ, hx Fin.castSucc_lt_succ, le_rfl, ?_⟩
      ext j
      simp only [hv, Matrix.of_apply, h1, zero_mul, sub_zero, ker, ahead_insert_of_le h2]
    · have hs' := hprev i hs
      have hp := ker_pos (α := α) hCk hs
      have hp' := ker_pos (α := α) hCk hs'
      set ψ : ℝ → Fin r → ℝ := fun y j => ker α C y (l j.succ) / ker α C y k with hψ
      have hvi : v i = d i.succ • (ψ (x i.succ) - ψ (x i.castSucc)) := by
        ext j
        simp only [hv, hψ, hc, hd, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
      rw [hvi]
      have hwin : ∀ y ∈ Icc (x i.castSucc) (x i.succ), |y - k| < π / 2 := fun y hy =>
        abs_lt.2 ⟨by linarith [(abs_lt.1 hs').1, hy.1], by linarith [(abs_lt.1 hs).2, hy.2]⟩
      refine InHull.smul (InHull.increment
        (C.image (fun e => e + π / 2) ∪ Finset.univ.image fun j : Fin r => l j.succ - π / 2)
        (hx Fin.castSucc_lt_succ).le ?_ ?_) hp.le
      · refine continuousOn_pi.2 fun j y hy => ContinuousAt.continuousWithinAt ?_
        have hyk := hwin y hy
        refine ContinuousAt.div ?_ (continuousAt_ker_of_active hyk) (ker_pos hCk hyk).ne'
        by_cases hyl : |y - l j.succ| < π / 2
        · exact continuousAt_ker_of_active hyl
        · refine continuousAt_ker_of_not_active (fun e he => (hCk e he).trans (hkl j))
            (sub_pos.2 hα) hyl ?_
          filter_upwards [(by fun_prop : ContinuousAt (fun z => |z - k|) y).eventually_lt
            continuousAt_const hyk] with z hz hzl
          have := card_ahead_le hU hCU (hlU 0) (hlU j.succ) hCk (hkl j) hz hzl
          have : ((ahead C z).card : ℝ) ≤ p := by exact_mod_cast this
          linarith
      · intro y hy hyS
        have hyk := hwin y (Ioo_subset_Icc_self hy)
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists, not_and] at hyS
        have hder := fun j : Fin r => hasDerivAt_ker_div (α := α) hkC (hkl j) hCk hyk
          (fun e he h => hyS.1 e he h.symm) (fun h => hyS.2 j h.symm)
        by_cases hcard : (ahead C y).card ≤ p
        · refine ⟨(α - (ahead C y).card) * cos (y - k) ^ (-(α - (ahead C y).card) - 1) /
            (∏ e ∈ ahead C y, sin (k - e)), ?_, _, ⟨y, hy.1, hy.2.le, rfl⟩,
            hasDerivAt_pi.2 fun j => hder j⟩
          have : ((ahead C y).card : ℝ) ≤ p := by exact_mod_cast hcard
          exact div_nonneg (mul_nonneg (by linarith)
            (rpow_nonneg (cos_pos_of_active hyk).le _))
            (Finset.prod_nonneg fun e he => (sin_pos_of_ahead hCk hyk he).le)
        · refine ⟨0, le_rfl, _, ⟨y, hy.1, hy.2.le, rfl⟩, hasDerivAt_pi.2 fun j => ?_⟩
          refine (hder j).congr_deriv ?_
          have hna : ¬ |y - l j.succ| < π / 2 := fun h =>
            hcard (card_ahead_le hU hCU (hlU 0) (hlU j.succ) hCk (hkl j) hyk h)
          simp [ker_of_not_active hna]

/-- The truncated real power `cos₊ ^ α`, `p < α`, is totally positive on nodes of which every open
interval of length `π` contains at most `p + 2`. -/
theorem det_cos_rpow_nonneg {p : ℕ} {α : ℝ} (hα : (p : ℝ) < α) {U : Finset ℝ}
    (hU : Sparse (p + 2) U) {r : ℕ} {l x : Fin r → ℝ} (hlU : ∀ j, l j ∈ U) (hl : StrictMono l)
    (hx : StrictMono x) :
    0 ≤ (Matrix.of fun i j =>
      if |x i - l j| < π / 2 then cos (x i - l j) ^ α else 0).det := by
  simpa [ker, ahead] using
    det_ker_nonneg hα hU r ∅ l x (Finset.empty_subset U) hlU hl hx (by simp)

/-- The truncated integer power of the cosine; for `q = 0` it is an indicator function. -/
noncomputable def cosPow (q : ℕ) (t : ℝ) : ℝ := if |t| < π / 2 then cos t ^ q else 0

/-- The truncated power `cos₊ ^ q` is totally positive on nodes of which every open interval of
length `π` contains at most `q + 2`. -/
theorem det_cosPow_nonneg {q : ℕ} {U : Finset ℝ} (hU : Sparse (q + 2) U) {r : ℕ} {l x : Fin r → ℝ}
    (hlU : ∀ j, l j ∈ U) (hl : StrictMono l) (hx : StrictMono x) :
    0 ≤ (Matrix.of fun i j => cosPow q (x i - l j)).det := by
  have ht : Tendsto (fun α : ℝ => (Matrix.of fun i j => ker α ∅ (x i) (l j)).det) (𝓝[>] (q : ℝ))
      (𝓝 (Matrix.of fun i j => cosPow q (x i - l j)).det) := by
    refine ((Continuous.matrix_det continuous_id).tendsto _).comp ?_
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Matrix.of_apply, cosPow]
    by_cases h : |x i - l j| < π / 2
    · simp only [ker, h, ahead, Finset.filter_empty, Finset.card_empty, Finset.prod_empty,
        Nat.cast_zero, sub_zero, mul_one, ite_true]
      rw [← rpow_natCast]
      exact ((continuous_const_rpow (cos_pos_of_active h).ne').tendsto _).mono_left
        nhdsWithin_le_nhds
    · simp only [ker, h, ite_false]
      exact tendsto_const_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact det_ker_nonneg hα hU r ∅ l x (Finset.empty_subset U) hlU hl hx (by simp)

end KomornikLoreti
