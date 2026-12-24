module

public import problems.reduced_body_max_area.lean.Structure
public import problems.reduced_body_max_area.lean.Area

@[expose] public section

/-! A criterion for reduced bodies, and the areas of a sector and of a triangle. -/

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

theorem inner_hull_le {E : Set Plane} {v : Plane} {c : ℝ} (h : ∀ e ∈ E, ⟪e, v⟫ ≤ c) {x : Plane}
    (hx : x ∈ convexHull ℝ E) : ⟪x, v⟫ ≤ c := by
  have hc : Convex ℝ {x : Plane | ⟪x, v⟫ ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
    calc a * ⟪x, v⟫ + b * ⟪y, v⟫ ≤ a * c + b * c := by gcongr
      _ = c := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (s := E) (fun e he => h e he) hc hx

/-- A strict maximum on `E` is a strict maximum on the convex hull. -/
theorem unique_hull {E : Set Plane} {v p : Plane} (h : ∀ e ∈ E, e ≠ p → ⟪e, v⟫ < ⟪p, v⟫) {x : Plane}
    (hx : x ∈ convexHull ℝ E) (hxp : x ≠ p) : ⟪x, v⟫ < ⟪p, v⟫ := by
  have hc : Convex ℝ {x : Plane | x = p ∨ ⟪x, v⟫ < ⟪p, v⟫} := by
    intro x hx y hy a b ha hb hab
    have e : ⟪p, v⟫ = a * ⟪p, v⟫ + b * ⟪p, v⟫ := by rw [← add_mul, hab, one_mul]
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · left; rw [← add_smul, hab, one_smul]
    · right; have := mul_lt_mul_of_pos_left hy hb; linarith
    · right; have := mul_lt_mul_of_pos_left hx ha; linarith
    · right
      have := mul_lt_mul_of_pos_left hx ha; have := mul_lt_mul_of_pos_left hy hb; linarith
  have := convexHull_min (s := E) (fun e he => by
    by_cases h' : e = p
    · exact Or.inl h'
    · exact Or.inr (h e he h')) hc hx
  exact this.resolve_left hxp

/-- By Carathéodory's theorem, the convex hull of a compact set in the plane is compact. -/
theorem isCompact_hull {E : Set Plane} (hE : IsCompact E) : IsCompact (convexHull ℝ E) := by
  have e : convexHull ℝ E = (fun q : (Fin 3 → Plane) × (Fin 3 → ℝ) => ∑ i, q.2 i • q.1 i) ''
      ((univ.pi fun _ => E) ×ˢ {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hi, hw, h1, h2⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc : Fintype.card ι ≤ Fintype.card (Fin 3) := by
        have a1 := hi.card_le_finrank_succ
        have a2 := Submodule.finrank_le (vectorSpan ℝ (range z))
        rw [finrank_euclideanSpace_fin] at a2
        rw [Fintype.card_fin]; omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
      have hn : Nonempty ι := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        simp at h1
      obtain ⟨i₀⟩ := hn
      refine ⟨(Function.extend f z fun _ => z i₀, Function.extend f w 0), ⟨fun i _ => ?_, ?_, ?_⟩, ?_⟩
      · by_cases h : ∃ j, f j = i
        · obtain ⟨j, rfl⟩ := h
          simp only [f.injective.extend_apply]; exact hz ⟨j, rfl⟩
        · simp only [Function.extend_apply' _ _ _ h]; exact hz ⟨i₀, rfl⟩
      · intro i
        by_cases h : ∃ j, f j = i
        · obtain ⟨j, rfl⟩ := h
          simp only [f.injective.extend_apply]; exact (hw j).le
        · simp only [Function.extend_apply' _ _ _ h]; exact le_rfl
      · rw [← h1]
        refine (Fintype.sum_of_injective f f.injective _ _ (fun i h => ?_) fun j => ?_).symm
        · simp only [Function.extend_apply' _ _ _ h]; rfl
        · simp only [f.injective.extend_apply]
      · rw [← h2]
        refine (Fintype.sum_of_injective f f.injective _ _ (fun i h => ?_) fun j => ?_).symm
        · simp only [Function.extend_apply' _ _ _ h]; simp
        · simp only [f.injective.extend_apply]
    · rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      exact (convex_convexHull ℝ E).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ E (hz i trivial)
  have hs : IsCompact {w : Fin 3 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · rw [← hw.2]; exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  rw [e]
  exact ((isCompact_univ_pi fun _ => hE).prod hs).image (by fun_prop)

theorem thickness_empty : thickness (∅ : Set Plane) = 0 := by
  simp [thickness, width]

/-- The point `p` is the only support point in some direction, in which the width is `1`. -/
def Good (E : Set Plane) (p : Plane) : Prop :=
  p ∈ E ∧ ∃ t, (∀ e ∈ E, e ≠ p → ⟪e, u t⟫ < ⟪p, u t⟫) ∧
    ∃ q ∈ E, (∀ e ∈ E, ⟪q, u t⟫ ≤ ⟪e, u t⟫) ∧ ⟪p, u t⟫ - ⟪q, u t⟫ = 1

theorem reduced_hull {E : Set Plane} (hE : IsCompact E)
    (hint : (interior (convexHull ℝ E)).Nonempty)
    (hW : ∀ t, ∃ p ∈ E, ∃ q ∈ E, 1 ≤ ⟪p, u t⟫ - ⟪q, u t⟫) (hD : E ⊆ closure {p | Good E p}) :
    IsReduced (convexHull ℝ E) ∧ thickness (convexHull ℝ E) = 1 := by
  set K := convexHull ℝ E with hK
  have hKc : IsCompact K := isCompact_hull hE
  have hKv : Convex ℝ K := convex_convexHull ℝ E
  have hne : K.Nonempty := hint.mono interior_subset
  have hEK : E ⊆ K := subset_convexHull ℝ E
  have h1 : 1 ≤ thickness K := by
    refine le_thickness hKc hne fun t => ?_
    obtain ⟨p, hp, q, hq, h⟩ := hW t
    have a1 := le_h hKc (hEK hp) t
    have a2 := le_h hKc (hEK hq) (t + π)
    rw [u_pi, inner_neg_right] at a2
    linarith
  -- the widths of the subsets
  have key : ∀ p, Good E p → ∃ t, h K t + h K (t + π) ≤ 1 ∧
      ∀ y ∈ K, h K t ≤ ⟪y, u t⟫ → y = p := by
    rintro p ⟨hp, t, h2, q, hq, h3, h4⟩
    have b1 : h K t ≤ ⟪p, u t⟫ := by
      obtain ⟨x, hx, e⟩ := exists_h hKc hne t
      rw [← e]
      refine inner_hull_le (fun e he => ?_) hx
      by_cases h : e = p
      · rw [h]
      · exact (h2 e he h).le
    have b2 : h K (t + π) ≤ -⟪q, u t⟫ := by
      obtain ⟨x, hx, e⟩ := exists_h hKc hne (t + π)
      rw [← e]
      refine inner_hull_le (fun e he => ?_) hx
      rw [u_pi, inner_neg_right]
      linarith [h3 e he]
    refine ⟨t, by linarith, fun y hy hyt => ?_⟩
    by_contra hyp
    have := unique_hull h2 hy hyp
    linarith [le_h hKc (hEK hp) t]
  have hEne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with h | h
    · rw [hK, h, convexHull_empty] at hne; exact absurd hne not_nonempty_empty
    · exact h
  have hG : {p | Good E p}.Nonempty := by
    obtain ⟨e, he⟩ := hEne
    exact closure_nonempty_iff.1 ⟨e, hD he⟩
  have h2 : thickness K = 1 := by
    refine le_antisymm ?_ h1
    obtain ⟨p, hp⟩ := hG
    obtain ⟨t, ht, -⟩ := key p hp
    exact (thickness_le hKc hne t).trans ht
  refine ⟨⟨hKc, hKv, hint, fun L hL hLc hLK hne' => ?_⟩, h2⟩
  rw [h2]
  rcases L.eq_empty_or_nonempty with rfl | hLn
  · rw [thickness_empty]; exact one_pos
  obtain ⟨p, hp, hpL⟩ : ∃ p, Good E p ∧ p ∉ L := by
    by_contra hn
    push Not at hn
    have : E ⊆ L := hD.trans (closure_minimal hn hL.isClosed)
    exact hne' (hLK.antisymm (convexHull_min this hLc))
  obtain ⟨t, ht, hu⟩ := key p hp
  refine (thickness_le hL hLn t).trans_lt ?_
  obtain ⟨y, hy, ey⟩ := exists_h hL hLn t
  obtain ⟨y', hy', ey'⟩ := exists_h hL hLn (t + π)
  have c1 : h L t < h K t := by
    by_contra hn
    rw [not_lt, ← ey] at hn
    exact hpL (hu y (hLK hy) hn ▸ hy)
  have c2 : h L (t + π) ≤ h K (t + π) := by rw [← ey']; exact le_h hKc (hLK hy') _
  linarith

/-! Areas -/

theorem volume_std_triangle_ge : ENNReal.ofReal (1 / 2) ≤
    volume {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
    measurability
  have h0 : ENNReal.ofReal (1 / 2) ≤ volume {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have h1 : ∀ x : ℝ, (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x ≤
        volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}) := by
      intro x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx]
        have : Icc 0 (1 - x) ⊆ Prod.mk x ⁻¹' {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
          rintro y ⟨h2, h3⟩; exact ⟨hx.1, h2, by simp only; linarith⟩
        refine le_trans ?_ (measure_mono this)
        rw [Real.volume_Icc, sub_zero]
      · rw [indicator_of_notMem hx]; exact zero_le
    refine le_trans ?_ (lintegral_mono h1)
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · apply ENNReal.ofReal_le_ofReal
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [intervalIntegral.integral_sub (by simp) (by simp)]
      simp; norm_num
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simp only [Pi.zero_apply]; linarith [hx.2]
  have h1 := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  refine h0.trans (le_of_eq ?_)
  rw [← h1.measure_preimage hm.nullMeasurableSet]
  rfl

theorem tri_eq (p q : Plane) :
    tri p q = colMap p q '' {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := by
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨!₂[a, b], by simp [ha, hb, hab], by simp [colMap]⟩
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨w 0, w 1, h1, h2, h3, rfl⟩

theorem volume_tri_ge (p q : Plane) : ENNReal.ofReal (|cross p q| / 2) ≤ volume (tri p q) := by
  rw [tri_eq, Measure.addHaar_image_linearMap, det_colMap]
  calc _ = ENNReal.ofReal |cross p q| * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring
    _ ≤ _ := by gcongr; exact volume_std_triangle_ge

/-- The open sector of radius `1` between the angles `-r` and `r`. -/
def sector (r : ℝ) : Set Plane := {z | ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ θ ∈ Ioo (-r) r, z = ρ • u θ}

theorem volume_sector_ge {r : ℝ} (h1 : r < π) : ENNReal.ofReal r ≤ volume (sector r) := by
  set A : Set (ℝ × ℝ) := {p | (!₂[p.1, p.2] : Plane) ∈ sector r} with hA
  have hmem : ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-r) r → polarCoord.symm p ∈ A := by
    rintro ⟨ρ, θ⟩ ⟨h2, h3⟩
    refine ⟨ρ, h2, θ, h3, ?_⟩
    ext i; fin_cases i <;> simp [polarCoord, u]
  have h2 : ENNReal.ofReal r ≤ ∫⁻ p : ℝ × ℝ, A.indicator 1 p := by
    rw [← lintegral_comp_polarCoord_symm]
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-r) r ⊆ polarCoord.target := by
      rintro ⟨ρ, θ⟩ ⟨a1, a2⟩
      exact ⟨a1.1, by linarith [a2.1], by linarith [a2.2]⟩
    refine le_trans ?_ (lintegral_mono_set hsub)
    have h3 : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-r) r, ENNReal.ofReal p.1 ≤
        ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-r) r, ENNReal.ofReal p.1 • A.indicator 1 (polarCoord.symm p) := by
      refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
      rw [indicator_of_mem (hmem p hp)]; simp
    refine le_trans (le_of_eq ?_) h3
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id,
      ← ENNReal.ofReal_mul (by norm_num)]
    · congr 1; ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hx.1.le
  refine h2.trans ?_
  -- a measurable superset
  have h3 := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  set B := toMeasurable volume (sector r) with hB
  rw [← measure_toMeasurable (sector r)]
  set C : Set (ℝ × ℝ) := {p | (!₂[p.1, p.2] : Plane) ∈ B} with hC
  have hCm : MeasurableSet C := by
    have : Measurable fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane) := by fun_prop
    exact this (measurableSet_toMeasurable _ _)
  have h4 : volume C = volume B := by
    rw [← h3.measure_preimage hCm.nullMeasurableSet]
    congr 1
    ext z
    have : (!₂[z 0, z 1] : Plane) = z := by ext i; fin_cases i <;> rfl
    show (!₂[z 0, z 1] : Plane) ∈ B ↔ z ∈ B
    rw [this]
  rw [← h4, ← lintegral_indicator_one hCm]
  refine lintegral_mono fun p => indicator_le_indicator_of_subset ?_ (fun _ => zero_le) p
  exact fun p hp => subset_toMeasurable _ _ hp

end ReducedBody
