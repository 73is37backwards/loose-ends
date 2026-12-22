module

public import problems.komornik_loreti_bernstein.lean.Parts

/-!
# The Komornik–Loreti conjecture

Conjecture 2.1 of V. Komornik and P. Loreti, *A Bernstein type inequality*, arXiv:1003.1278.
-/

@[expose] public section

namespace KomornikLoreti

open Set Real Filter MeasureTheory Matrix
open scoped Topology

/-- The function `H` of Komornik and Loreti. -/
noncomputable def H (x : ℝ) : ℝ := if |x| ≤ π / 2 then cos x else 0

lemma H_pow {M : ℕ} (hM : 1 ≤ M) (x : ℝ) : H x ^ M = cosPow M x := by
  rcases lt_trichotomy |x| (π / 2) with h | h | h
  · rw [H, ite_eq_left h.le, cosPow_of_lt h]
  · rw [H, ite_eq_left h.le, cosPow_of_not_lt h.not_lt, ← cos_abs, h, cos_pi_div_two,
      zero_pow (by omega)]
  · rw [H, ite_eq_right h.not_ge, cosPow_of_not_lt h.not_gt, zero_pow (by omega)]

lemma Sparse.mono {p q : ℕ} (h : p ≤ q) {U : Finset ℝ} (hU : Sparse p U) : Sparse q U :=
  fun y => (hU y).trans h

/-- The matrix of the quadratic form in Lemma 4.1 of Komornik and Loreti is positive
semidefinite. -/
theorem posSemidef_gram {q N : ℕ} {l : Fin N → ℝ} (hl : StrictMono l)
    (hU : Sparse (q + 2) (Finset.univ.image l)) :
    (Matrix.of fun i j => ∫ x, cosPow (q + 2) (x - l i) * cosPow q (x - l j)).PosSemidef := by
  have hlU : ∀ i, l i ∈ Finset.univ.image l := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine posSemidef_of_minors ?_ fun s => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have h1 := integral_dcosPow_mul (q := q) (l i) (l j)
    have h2 := integral_dcosPow_mul (q := q) (l j) (l i)
    have h3 : (((q + 2 : ℕ) : ℝ) * (q + 1)) ≠ 0 := by positivity
    simp only [Matrix.of_apply, star_trivial]
    refine mul_left_cancel₀ h3 ?_
    simp_rw [mul_comm (dcosPow (q + 2) (_ - l j)) (dcosPow (q + 2) (_ - l i)),
      mul_comm (cosPow (q + 2) (_ - l j)) (cosPow (q + 2) (_ - l i))] at h2
    linarith
  · set e := s.orderIsoOfFin rfl
    have he : StrictMono fun i => l (e i) := hl.comp fun a b h => e.strictMono h
    rw [← Matrix.det_submatrix_equiv_self e.toEquiv]
    refine det_gram_nonneg (fun i x => cosPow (q + 2) (x - l (e i)))
      (fun i x => cosPow q (x - l (e i))) (fun i j => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · exact integrable_mul_window (measurable_cosPow _) (measurable_cosPow _) (abs_cosPow_le _)
        (abs_cosPow_le _) (fun t ht => cosPow_of_not_lt ht) _
    · exact det_cosPow_nonneg (hU.mono (by omega)) (fun j => hlU _) he hx
    · exact det_cosPow_nonneg hU (fun j => hlU _) he hx

/-- The inequality for a finite family of nodes. -/
theorem bernstein_fin {M N : ℕ} (hM : 1 ≤ M) {l : Fin N → ℝ} (hl : StrictMono l)
    (hU : Sparse M (Finset.univ.image l)) (a : Fin N → ℝ) :
    ∫ x, deriv (fun y => ∑ i, a i * cosPow M (y - l i)) x ^ 2 ≤
      (M : ℝ) ^ 2 * ∫ x, (∑ i, a i * cosPow M (x - l i)) ^ 2 := by
  have hexp : ∀ F : ℝ → ℝ, (∀ i j, Integrable fun x => F (x - l i) * F (x - l j)) →
      ∫ x, (∑ i, a i * F (x - l i)) ^ 2 =
        ∑ i, ∑ j, a i * a j * ∫ x, F (x - l i) * F (x - l j) := fun F hF => by
    have : ∀ x, (∑ i, a i * F (x - l i)) ^ 2 =
        ∑ i, ∑ j, a i * a j * (F (x - l i) * F (x - l j)) := fun x => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hF i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hF i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hder : ∫ x, deriv (fun y => ∑ i, a i * cosPow M (y - l i)) x ^ 2 =
      ∫ x, (∑ i, a i * dcosPow M (x - l i)) ^ 2 := by
    refine integral_congr_ae ?_
    have hfin : (⋃ i, {l i + π / 2, l i - π / 2} : Set ℝ).Finite :=
      Set.finite_iUnion fun i => Set.toFinite _
    filter_upwards [hfin.countable.ae_notMem volume] with x hx
    have h1 : HasDerivAt (fun y => ∑ i, a i * cosPow M (y - l i))
        (∑ i, a i * dcosPow M (x - l i)) x := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      refine ((hasDerivAt_cosPow_of_ne fun h => hx ?_).comp_sub_const x (l i)).const_mul (a i)
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rcases (abs_eq (by positivity)).1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by rw [Set.mem_singleton_iff]; linarith)
    simp only [h1.deriv]
  rw [hder, hexp _ fun i j => integrable_mul_window (measurable_dcosPow M) (measurable_dcosPow M)
      (abs_dcosPow_le M) (abs_dcosPow_le M) (fun t ht => dcosPow_of_not_lt ht) _,
    hexp _ fun i j => integrable_mul_window (measurable_cosPow M) (measurable_cosPow M)
      (abs_cosPow_le M) (abs_cosPow_le M) (fun t ht => cosPow_of_not_lt ht) _]
  obtain rfl | ⟨q, rfl⟩ : M = 1 ∨ ∃ q, M = q + 2 := by
    rcases Nat.lt_or_ge M 2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨M - 2, by omega⟩
  · refine le_of_eq ?_
    rw [Nat.cast_one, one_pow, one_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · rw [hij, integral_dcosPow_one_self]
    · have hdis : ∀ x, |x - l i| < π / 2 → ¬ |x - l j| < π / 2 := fun x hi hj => by
        have h1 : ({l i, l j} : Finset ℝ) ⊆ (Finset.univ.image l).filter
            fun u => |x - u| < π / 2 := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp [hi, hj]
        have h2 := (Finset.card_le_card h1).trans (hU x)
        rw [Finset.card_pair fun h => hij (hl.injective h)] at h2
        omega
      have z1 : ∀ x, dcosPow 1 (x - l i) * dcosPow 1 (x - l j) = 0 := fun x => by
        by_cases h : |x - l i| < π / 2
        · rw [dcosPow_of_not_lt (hdis x h), mul_zero]
        · rw [dcosPow_of_not_lt h, zero_mul]
      have z2 : ∀ x, cosPow 1 (x - l i) * cosPow 1 (x - l j) = 0 := fun x => by
        by_cases h : |x - l i| < π / 2
        · rw [cosPow_of_not_lt (hdis x h), mul_zero]
        · rw [cosPow_of_not_lt h, zero_mul]
      simp_rw [z1, z2]
  · have hpsd := (posSemidef_gram hl hU).dotProduct_mulVec_nonneg a
    have hq : star a ⬝ᵥ (Matrix.of fun i j => ∫ x, cosPow (q + 2) (x - l i) *
        cosPow q (x - l j)) *ᵥ a =
        ∑ i, ∑ j, a i * a j * ∫ x, cosPow (q + 2) (x - l i) * cosPow q (x - l j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq] at hpsd
    have hc : (0 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * (q + 1) := by positivity
    have hsum : ∑ i, ∑ j, a i * a j * ∫ x, dcosPow (q + 2) (x - l i) * dcosPow (q + 2) (x - l j) =
        ((q + 2 : ℕ) : ℝ) ^ 2 * (∑ i, ∑ j, a i * a j *
          ∫ x, cosPow (q + 2) (x - l i) * cosPow (q + 2) (x - l j)) -
        ((q + 2 : ℕ) : ℝ) * (q + 1) * ∑ i, ∑ j, a i * a j *
          ∫ x, cosPow (q + 2) (x - l i) * cosPow q (x - l j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [integral_dcosPow_mul]
      ring
    rw [hsum]
    linarith [mul_nonneg hc hpsd]

/-- The gap condition bounds the number of nodes in an open interval of length `π`. -/
lemma sparse_of_gap {M : ℕ} {l : ℤ → ℝ} (hl : StrictMono l)
    (hgap : ∀ n, π ≤ l (n + M) - l n) (s : Finset ℤ) : Sparse M (s.image fun n => -l n) := by
  intro y
  rw [Finset.filter_image]
  refine Finset.card_image_le.trans ?_
  set t := s.filter fun n => |y - -l n| < π / 2 with ht
  rcases t.eq_empty_or_nonempty with h | h
  · simp [h]
  · set m := t.min' h
    have hsub : t ⊆ Finset.Ico m (m + M) := fun n hn => by
      refine Finset.mem_Ico.2 ⟨t.min'_le n hn, ?_⟩
      by_contra hc
      have h1 := (abs_lt.1 (Finset.mem_filter.1 (t.min'_mem h)).2).1
      have h2 := (abs_lt.1 (Finset.mem_filter.1 hn).2).2
      have h3 := hl.monotone (not_lt.1 hc)
      have h4 := hgap m
      linarith
    simpa using Finset.card_le_card hsub

/-- **The Komornik–Loreti conjecture.** If `l` is strictly increasing with
`l (n + M) - l n ≥ π` for all `n`, then `G x = ∑ a n * H (x + l n) ^ M` satisfies
`∫ G' ^ 2 ≤ M ^ 2 * ∫ G ^ 2`. -/
theorem komornik_loreti {M : ℕ} (hM : 1 ≤ M) {l : ℤ → ℝ} (hl : StrictMono l)
    (hgap : ∀ n, π ≤ l (n + M) - l n) (s : Finset ℤ) (a : ℤ → ℝ) :
    ∫ x, deriv (fun y => ∑ n ∈ s, a n * H (y + l n) ^ M) x ^ 2 ≤
      (M : ℝ) ^ 2 * ∫ x, (∑ n ∈ s, a n * H (x + l n) ^ M) ^ 2 := by
  set e := s.orderIsoOfFin rfl
  let σ : Fin s.card ≃ s := Fin.revPerm.trans e.toEquiv
  have hmono : StrictMono fun i => -l (σ i) := fun i j hij => by
    refine neg_lt_neg (hl ?_)
    exact e.strictMono (Fin.rev_lt_rev.2 hij)
  have hU : Sparse M (Finset.univ.image fun i => -l (σ i)) := by
    have : (Finset.univ.image fun i => -l (σ i)) = s.image fun n => -l n := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ i, (σ i).2, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨σ.symm ⟨n, hn⟩, by simp⟩
    rw [this]
    exact sparse_of_gap hl hgap s
  have hG : (fun y => ∑ n ∈ s, a n * H (y + l n) ^ M) =
      fun y => ∑ i, a (σ i) * cosPow M (y - -l (σ i)) := by
    funext y
    rw [← Finset.sum_coe_sort s, ← σ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [H_pow hM, sub_neg_eq_add]
  have h := bernstein_fin hM hmono hU fun i => a (σ i)
  rw [hG]
  convert h using 4 with x
  exact congrArg (· ^ 2) (congrFun hG x)

end KomornikLoreti
