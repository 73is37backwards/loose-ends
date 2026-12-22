module

public import Mathlib

@[expose] public section

open MeasureTheory
namespace SteinerbergerSupport

set_option linter.deprecated false in
/-- The convex hull of a compact set in a finite-dimensional real normed space is compact. -/
theorem isCompact_convexHull_of_isCompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  have key : convexHull ℝ K = ⋃ m ∈ Finset.range (Module.finrank ℝ E + 2),
      (fun p : (Fin m → ℝ) × (Fin m → E) => ∑ i, p.1 i • p.2 i) ''
        (stdSimplex ℝ (Fin m) ×ˢ Set.univ.pi fun _ => K) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨Fintype.card ι, by omega, (w ∘ e, z ∘ e), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun i => (hw _).le
      · simpa only [Function.comp_apply, e.sum_comp w] using hw1
      · exact fun i _ => hz ⟨_, rfl⟩
      · simpa only [Function.comp_apply, e.sum_comp (fun i => w i • z i)] using hx
    · refine Set.iUnion₂_subset fun m _ => ?_
      rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i)))
  rw [key]
  refine (Finset.range _).isCompact_biUnion fun m _ => ?_
  refine ((isCompact_stdSimplex ℝ (Fin m)).prod (isCompact_univ_pi fun _ => hK)).image ?_
  fun_prop

theorem exists_pos_cos_poly (A : Finset ℝ) {R : ℝ}
    (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ x ∂μ, |x| ≤ R) →
      ∃ a ∈ A, ∫ x, Real.cos (a * x) ∂μ ≠ 0) :
    ∃ c : ℝ → ℝ, ∀ x, |x| ≤ R → 0 < ∑ a ∈ A, c a * Real.cos (a * x) := by
  classical
  let φ : ℝ → (A → ℝ) := fun x a => Real.cos (a.1 * x)
  let K := φ '' Set.Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have h0 : (0 : A → ℝ) ∉ convexHull ℝ K := by
    intro h0
    obtain ⟨ι, _, w, z, hw, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h0
    choose x hx hxz using hz
    let μ : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)
    have hμ : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hw1, ENNReal.ofReal_one]
    have hsupp : ∀ᵐ y ∂μ, |y| ≤ R := by
      rw [ae_iff]
      simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : x i ∉ {a : ℝ | ¬|a| ≤ R} := fun hc => hc (abs_le.2 (hx i))
      rw [Measure.dirac_apply, Set.indicator_of_notMem this, mul_zero]
    obtain ⟨a, ha, hne⟩ := h μ hμ hsupp
    apply hne
    have hint : ∀ i ∈ Finset.univ, Integrable (fun y => Real.cos (a * y))
        (ENNReal.ofReal (w i) • Measure.dirac (x i)) := fun i _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure hint]
    have := congrFun hsum ⟨a, ha⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul,
      ← hxz i]
  obtain ⟨f, u, hf0, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
    (isCompact_convexHull_of_isCompact hK).isClosed h0
  rw [map_zero] at hf0
  refine ⟨fun a => if ha : a ∈ A then f (Pi.single ⟨a, ha⟩ 1) else 0, fun x hx => ?_⟩
  have hpos : 0 < f (φ x) :=
    hf0.trans (hf _ (subset_convexHull ℝ K ⟨x, abs_le.1 hx, rfl⟩))
  have hdec : φ x = ∑ a : A, φ x a • (Pi.single a 1 : A → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single (φ x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hdec, map_sum] at hpos
  rw [← Finset.sum_coe_sort A]
  refine hpos.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  simp only [map_smul, smul_eq_mul, dite_eq_left a.2, Subtype.coe_eta]
  exact mul_comm _ _

private theorem not_pos_on_interval (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) :
    ∀ (c d : ℝ → ℝ) (u : ℝ), ¬ ∀ x ∈ Set.Icc u (u + ∑ a ∈ A, Real.pi / a),
      0 < ∑ a ∈ A, (c a * Real.cos (a * x) + d a * Real.sin (a * x)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro c d u h
    simpa using h u (by simp)
  | @insert b A hb ih =>
    intro c d u h
    have hb0 : 0 < b := hA b (Finset.mem_insert_self _ _)
    have hpb : 0 ≤ Real.pi / b := (div_pos Real.pi_pos hb0).le
    refine ih (fun a ha => hA a (Finset.mem_insert_of_mem ha))
      (fun a => c a * (1 + Real.cos (a * (Real.pi / b))) + d a * Real.sin (a * (Real.pi / b)))
      (fun a => d a * (1 + Real.cos (a * (Real.pi / b))) - c a * Real.sin (a * (Real.pi / b)))
      u fun x hx => ?_
    rw [Finset.sum_insert hb] at h
    have h1 := h x ⟨hx.1, by linarith [hx.2]⟩
    have h2 := h (x + Real.pi / b) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Finset.sum_insert hb] at h1 h2
    have hbx : b * (x + Real.pi / b) = b * x + Real.pi := by
      rw [mul_add, mul_div_cancel₀ _ hb0.ne']
    rw [hbx, Real.cos_add_pi, Real.sin_add_pi] at h2
    have key : ∑ a ∈ A, ((c a * (1 + Real.cos (a * (Real.pi / b)))
          + d a * Real.sin (a * (Real.pi / b))) * Real.cos (a * x)
        + (d a * (1 + Real.cos (a * (Real.pi / b)))
          - c a * Real.sin (a * (Real.pi / b))) * Real.sin (a * x))
        = ∑ a ∈ A, (c a * Real.cos (a * x) + d a * Real.sin (a * x))
          + ∑ a ∈ A, (c a * Real.cos (a * (x + Real.pi / b))
            + d a * Real.sin (a * (x + Real.pi / b))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_add a x, Real.cos_add, Real.sin_add]
      ring
    rw [key]
    linarith

theorem exists_zero_of_length (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (c d : ℝ → ℝ) (u : ℝ) :
    ∃ x ∈ Set.Icc u (u + ∑ a ∈ A, Real.pi / a),
      ∑ a ∈ A, (c a * Real.cos (a * x) + d a * Real.sin (a * x)) = 0 := by
  set g : ℝ → ℝ := fun x => ∑ a ∈ A, (c a * Real.cos (a * x) + d a * Real.sin (a * x)) with hg
  have hcont : Continuous g := by rw [hg]; fun_prop
  have h1 : ∃ x ∈ Set.Icc u (u + ∑ a ∈ A, Real.pi / a), g x ≤ 0 := by
    by_contra hc
    push Not at hc
    exact not_pos_on_interval A hA c d u hc
  have h2 : ∃ y ∈ Set.Icc u (u + ∑ a ∈ A, Real.pi / a), 0 ≤ g y := by
    by_contra hc
    push Not at hc
    refine not_pos_on_interval A hA (fun a => -c a) (fun a => -d a) u fun x hx => ?_
    have := hc x hx
    simp only [neg_mul, ← neg_add, Finset.sum_neg_distrib]
    exact neg_pos.2 this
  obtain ⟨x, hx, hgx⟩ := h1
  obtain ⟨y, hy, hgy⟩ := h2
  obtain ⟨z, hz, hgz⟩ := intermediate_value_uIcc (a := x) (b := y) hcont.continuousOn
    (Set.mem_uIcc_of_le hgx hgy)
  exact ⟨z, Set.uIcc_subset_Icc hx hy hz, hgz⟩

theorem sum_inv_sq_le (N K : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc N (N + K), (1 : ℝ) / (n : ℝ) ^ 2 ≤ ((min N K : ℕ) + 1) / (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_total K N with hKN | hNK
  · rw [min_eq_right hKN]
    refine (Finset.sum_le_card_nsmul _ _ (1 / (N : ℝ) ^ 2) fun n hn => ?_).trans_eq ?_
    · have : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
      gcongr
    · rw [Nat.card_Icc, show N + K + 1 - N = K + 1 by omega, nsmul_eq_mul]
      push_cast
      ring
  · rw [min_eq_left hNK]
    have tel : ∀ K : ℕ, ∑ n ∈ Finset.Icc N (N + K), (1 : ℝ) / (n : ℝ) ^ 2
        ≤ 1 / (N : ℝ) ^ 2 + 1 / N - 1 / ((N : ℝ) + K) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
        have hm : (0 : ℝ) < (N : ℝ) + K := by positivity
        have step : (1 : ℝ) / ((N : ℝ) + K + 1) ^ 2
            ≤ 1 / ((N : ℝ) + K) - 1 / ((N : ℝ) + K + 1) := by
          rw [div_sub_div _ _ hm.ne' (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        push_cast
        rw [← add_assoc (N : ℝ)]
        linarith
    refine (tel K).trans ?_
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) + K) := by positivity
    have e : ((N : ℝ) + 1) / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 + 1 / N := by
      field_simp
      ring
    rw [e]
    linarith

end SteinerbergerSupport
