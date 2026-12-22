module

public import problems.feldheim_tail_rate.lean.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! # Bridge between the crossing ratio and the cumulative hazard -/

namespace FeldheimRate

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma tail_antitone : Antitone (tail μ) := fun _ _ h =>
  measureReal_mono (Ici_subset_Ici.2 h)

omit [IsProbabilityMeasure μ] in
lemma tail_nonneg (z : ℝ) : 0 ≤ tail μ z := measureReal_nonneg

lemma tail_le_one (z : ℝ) : tail μ z ≤ 1 := measureReal_le_one

lemma tail_leftcont {κ c : ℝ} (h : ∀ y < c, κ ≤ tail μ y) : κ ≤ tail μ c := by
  obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto c
  have hanti : Antitone fun n => Ici (u n) := fun _ _ h => Ici_subset_Ici.2 (hu.monotone h)
  have hinter : ⋂ n, Ici (u n) = Ici c := by
    ext x
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun hx => le_of_tendsto' hlim hx, fun hx n => (hlt n).le.trans hx⟩
  have := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at this
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp this
  exact ge_of_tendsto' h2 fun n => h _ (hlt n)

lemma tail_tendsto_zero : Tendsto (tail μ) atTop (𝓝 0) := by
  have hanti : Antitone fun x : ℝ => Ici x := fun _ _ h => Ici_subset_Ici.2 h
  have hinter : ⋂ x : ℝ, Ici x = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_gt x
  have := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at this
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this

lemma hazard_mono (hu : ∀ z, 0 < tail μ z) : Monotone (hazard μ) := fun _ b h =>
  neg_le_neg (Real.log_le_log (hu b) (tail_antitone h))

omit [IsProbabilityMeasure μ] in
lemma tail_eq_exp (hu : ∀ z, 0 < tail μ z) (z : ℝ) :
    tail μ z = Real.exp (-hazard μ z) := by
  rw [hazard, neg_neg, Real.exp_log (hu z)]

lemma den_eq (z : ℝ) : den μ z = (tail μ z) ^ 2 := by
  have : {p : ℝ × ℝ | 2 * z ≤ p.1 + p.2 ∧ z ≤ min p.1 p.2} = Ici z ×ˢ Ici z := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_Ici, le_min_iff, and_iff_right_iff_imp]
    intro h
    linarith [h.1, h.2]
  rw [den, this, measureReal_prod_prod, sq, tail]

lemma num_le (z : ℝ) : num μ z ≤ 2 * tail μ z := by
  have hsub : {p : ℝ × ℝ | 2 * z ≤ p.1 + p.2 ∧ min p.1 p.2 ≤ z}
      ⊆ Ici z ×ˢ univ ∪ univ ×ˢ Ici z := by
    rintro ⟨x, y⟩ ⟨h1, -⟩
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and]
    by_contra h
    rw [not_or, not_le, not_le] at h
    dsimp only at h1
    linarith [h.1, h.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, tail]
  ring

lemma ratio_le (hu : ∀ z, 0 < tail μ z) (z : ℝ) : ratio μ z ≤ 2 / tail μ z := by
  have h := hu z
  rw [ratio, den_eq, div_le_div_iff₀ (by positivity) h]
  nlinarith [mul_le_mul_of_nonneg_right (num_le (μ := μ) z) h.le]

lemma measurable_tail : Measurable (tail μ) := tail_antitone.measurable

lemma integrable_tail_sub (z : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x => tail μ (2 * z - x)) ν := by
  refine Integrable.of_bound (measurable_tail.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (tail_nonneg _)]
  exact tail_le_one _

lemma num_ge (z : ℝ) : 2 * ∫ x in Iio z, tail μ (2 * z - x) ∂μ ≤ num μ z := by
  set A : Set (ℝ × ℝ) := {p | p.1 < z ∧ 2 * z ≤ p.1 + p.2} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have hAv : (μ.prod μ).real A = ∫ x in Iio z, tail μ (2 * z - x) ∂μ := by
    have hsec : ∀ x, μ (Prod.mk x ⁻¹' A)
        = (Iio z).indicator (fun x => μ (Ici (2 * z - x))) x := by
      intro x
      by_cases hx : x < z
      · rw [indicator_of_mem (show x ∈ Iio z from hx)]
        congr 1
        ext y
        simp [hA, hx]
        constructor <;> intro <;> linarith
      · rw [indicator_of_notMem (show x ∉ Iio z from hx)]
        have : Prod.mk x ⁻¹' A = ∅ := by
          ext y
          simp [hA, hx]
        rw [this, measure_empty]
    have hm : Measurable fun x => μ (Ici (2 * z - x)) :=
      (show Antitone fun t => μ (Ici t) from fun _ _ h =>
        measure_mono (Ici_subset_Ici.2 h)).measurable.comp (measurable_const.sub measurable_id)
    rw [measureReal_def, Measure.prod_apply hAm, lintegral_congr hsec,
      lintegral_indicator measurableSet_Iio, ← integral_toReal hm.aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  have hB : (μ.prod μ).real (Prod.swap ⁻¹' A) = (μ.prod μ).real A := by
    rw [measureReal_def, measureReal_def,
      Measure.measurePreserving_swap.measure_preimage hAm.nullMeasurableSet]
  have hdisj : Disjoint A (Prod.swap ⁻¹' A) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨h3, -⟩
    simp only [Prod.swap_prod_mk] at h1 h2 h3
    linarith
  rw [two_mul, ← hAv]
  nth_rewrite 2 [← hB]
  rw [← measureReal_union hdisj (hAm.preimage measurable_swap), num]
  refine measureReal_mono ?_
  rintro ⟨x, y⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨h2, (min_le_left _ _).trans h1.le⟩
  · simp only [Prod.swap_prod_mk] at h1 h2
    exact ⟨by dsimp only; linarith, (min_le_right _ _).trans h1.le⟩

lemma ratio_ge_double (_hu : ∀ z, 0 < tail μ z) (h0 : μ (Iio 0) = 0) {z : ℝ} (hz : 0 ≤ z)
    (hT : tail μ z ≤ 1 / 2) : tail μ (2 * z) / (tail μ z) ^ 2 ≤ ratio μ z := by
  rw [ratio, den_eq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (num_ge z)
  have hIco : 1 / 2 ≤ μ.real (Ico 0 z) := by
    have h1 : μ.real (Iio z) = 1 - tail μ z := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici, tail]
    have h2 : μ.real (Iio z) ≤ μ.real (Iio 0) + μ.real (Ico 0 z) := by
      rw [← Iio_union_Ico_eq_Iio hz]
      exact measureReal_union_le _ _
    have h3 : μ.real (Iio 0) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith
  have hint : ∫ _ in Ico 0 z, tail μ (2 * z) ∂μ ≤ ∫ x in Ico 0 z, tail μ (2 * z - x) ∂μ := by
    refine setIntegral_mono_on (integrable_const _).integrableOn
      (integrable_tail_sub z μ).integrableOn measurableSet_Ico fun x hx => ?_
    exact tail_antitone (by linarith [hx.1])
  have hmono : ∫ x in Ico 0 z, tail μ (2 * z - x) ∂μ ≤ ∫ x in Iio z, tail μ (2 * z - x) ∂μ :=
    setIntegral_mono_set (integrable_tail_sub z μ).integrableOn
      (ae_of_all _ fun _ => tail_nonneg _) (ae_of_all _ fun _ hx => hx.2)
  rw [setIntegral_const, smul_eq_mul] at hint
  nlinarith [tail_nonneg (μ := μ) (2 * z)]

lemma integrableOn_one_div_strictTail (hu : ∀ z, 0 < tail μ z) (p q : ℝ) :
    IntegrableOn (fun x => 1 / μ.real (Ioi x)) (Ico p q) μ := by
  have hS : Antitone fun x => μ.real (Ioi x) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  refine Integrable.of_bound
    (measurable_const.div hS.measurable).aestronglyMeasurable (1 / tail μ q) ?_
  refine (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun x hx => ?_)
  have h : tail μ q ≤ μ.real (Ioi x) := measureReal_mono (Ici_subset_Ioi.2 hx.2)
  rw [Real.norm_of_nonneg (one_div_nonneg.2 measureReal_nonneg)]
  exact one_div_le_one_div_of_le (hu q) h

lemma log_ratio_le (hu : ∀ z, 0 < tail μ z) {p q : ℝ} (hpq : p ≤ q) :
    Real.log (tail μ p / tail μ q) ≤ ∫ x in Ico p q, 1 / μ.real (Ioi x) ∂μ := by
  set S : ℝ → ℝ := fun x => μ.real (Ioi x) with hSdef
  set a := tail μ q with ha_def
  set b := tail μ p with hb_def
  have ha : 0 < a := hu q
  have hb : 0 < b := hu p
  have hab : a ≤ b := tail_antitone hpq
  have hba : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  have hS : Antitone S := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have hST : ∀ x, S x ≤ tail μ x := fun x => measureReal_mono Ioi_subset_Ici_self
  have haS : ∀ x < q, a ≤ S x := fun x hx => measureReal_mono (Ici_subset_Ioi.2 hx)
  set ν := μ.restrict (Ico p q) with hν
  have hint : Integrable (fun x => 1 / S x) ν := integrableOn_one_div_strictTail hu p q
  set F : ℝ → ℝ := fun t => ν.real {x | t ≤ 1 / S x} with hF
  have hFanti : Antitone F := fun _ _ h => measureReal_mono fun _ hx => le_trans h hx
  have hνE : ∀ E : Set ℝ, E ⊆ Ico p q → ν.real E = μ.real E := fun E hE => by
    rw [measureReal_def, measureReal_def, hν, Measure.restrict_eq_self μ hE]
  -- layer cake
  have hlayer : ∫ x, 1 / S x ∂ν = ∫ t in (0)..(1 / a), F t := by
    rw [hint.integral_eq_integral_meas_le (ae_of_all _ fun x => one_div_nonneg.2
      measureReal_nonneg), intervalIntegral.integral_of_le (one_div_nonneg.2 ha.le)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => ?_
    have hta : 1 / a < t := not_le.1 fun h => ht.2 ⟨ht.1, h⟩
    have h0 : ν {x | t ≤ 1 / S x} = 0 := by
      rw [hν, Measure.restrict_apply' measurableSet_Ico]
      convert measure_empty (μ := μ)
      refine eq_empty_of_forall_notMem fun x hx => ?_
      exact (hta.trans_le hx.1).not_ge (one_div_le_one_div_of_le ha (haS x hx.2.2))
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  -- below `1 / b` the level set is all of `[p, q)`
  have hlow : ∫ t in (0)..(1 / b), F t = (b - a) / b := by
    have hc : EqOn F (fun _ => b - a) (uIcc 0 (1 / b)) := by
      intro t ht
      rw [uIcc_of_le (one_div_nonneg.2 hb.le)] at ht
      have hset : ν.real {x | t ≤ 1 / S x} = ν.real (Ico p q) := by
        refine congrArg ENNReal.toReal (measure_congr ?_)
        refine eventuallyEqSet_iff.2 ((ae_restrict_iff' measurableSet_Ico).2
          (ae_of_all _ fun x hx => ?_))
        refine iff_of_true (ht.2.trans ?_) hx
        exact one_div_le_one_div_of_le (ha.trans_le (haS x hx.2))
          ((hS hx.1).trans (hST p))
      have hm : μ.real (Ico p q) = b - a := by
        rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 hpq) measurableSet_Ici]
        rfl
      simp only [hF]
      rw [hset, hνE _ Subset.rfl, hm]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hkey : ∀ t ∈ Ioo (1 / b) (1 / a), 1 / t - a ≤ F t := by
    intro t ht
    have ht0 : 0 < t := (one_div_pos.2 hb).trans ht.1
    set u := 1 / t with hu_def
    have hau : a < u := (lt_one_div ht0 ha).1 ht.2
    have hub : u < b := (one_div_lt hb ht0).1 ht.1
    set C : Set ℝ := {x | p ≤ x ∧ S x ≤ u} with hC
    have hqC : q ∈ C := ⟨hpq, (hST q).trans hau.le⟩
    have hCbdd : BddBelow C := ⟨p, fun _ hx => hx.1⟩
    set c := sInf C with hc_def
    have hpc : p ≤ c := le_csInf ⟨q, hqC⟩ fun _ hx => hx.1
    have hcq : c ≤ q := csInf_le hCbdd hqC
    have hTc : u ≤ tail μ c := by
      refine tail_leftcont fun y hy => ?_
      rcases lt_or_ge y p with hyp | hyp
      · exact hub.le.trans (tail_antitone hyp.le)
      · have : u < S y := not_le.1 fun h => notMem_of_lt_csInf hy hCbdd ⟨hyp, h⟩
        exact this.le.trans (hST y)
    have hmem : ∀ x, c < x → x < q → t ≤ 1 / S x := by
      intro x hcx hxq
      obtain ⟨w, hw, hwx⟩ := exists_lt_of_csInf_lt ⟨q, hqC⟩ hcx
      have h1 : S x ≤ u := (hS hwx.le).trans hw.2
      exact (le_one_div (ha.trans_le (haS x hxq)) ht0).1 h1
    have hsub : ∀ E : Set ℝ, E ⊆ Ico p q → (∀ x ∈ E, t ≤ 1 / S x) → μ.real E ≤ F t := by
      intro E hE h
      rw [← hνE E hE]
      exact measureReal_mono h
    by_cases hSc : S c ≤ u
    · have hE : ∀ x ∈ Ico c q, t ≤ 1 / S x := by
        intro x hx
        rcases hx.1.eq_or_lt with h | h
        · rw [← h]
          exact (le_one_div (ha.trans_le (haS c (h ▸ hx.2))) ht0).1 hSc
        · exact hmem x h hx.2
      refine le_trans ?_ (hsub _ (Ico_subset_Ico_left hpc) hE)
      rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 hcq) measurableSet_Ici]
      exact sub_le_sub_right hTc a
    · have hcq' : c < q := hcq.lt_of_ne fun h => hSc (h ▸ (hST q).trans hau.le)
      have hE : ∀ x ∈ Ioo c q, t ≤ 1 / S x := fun x hx => hmem x hx.1 hx.2
      refine le_trans ?_ (hsub (Ioo c q) (fun x hx => ⟨hpc.trans hx.1.le, hx.2⟩) hE)
      have h1 : μ.real (Ioi c) ≤ μ.real (Ioo c q) + a := by
        rw [← Ioo_union_Ici_eq_Ioi hcq']
        exact measureReal_union_le _ _
      have h2 : u < S c := not_le.1 hSc
      simp only [hSdef] at h2
      linarith
  have hhigh : ∫ t in (1 / b)..(1 / a), (1 / t - a) ≤ ∫ t in (1 / b)..(1 / a), F t := by
    have h0 : (0 : ℝ) ∉ uIcc (1 / b) (1 / a) := by
      rw [uIcc_of_le hba]
      exact fun h => (one_div_pos.2 hb).not_ge h.1
    refine intervalIntegral.integral_mono_on_of_le_Ioo hba ?_ hFanti.intervalIntegrable hkey
    exact (intervalIntegral.intervalIntegrable_one_div
      (fun x hx h => h0 (h ▸ hx)) continuousOn_id).sub intervalIntegrable_const
  have hval : ∫ t in (1 / b)..(1 / a), (1 / t - a) = Real.log (b / a) - (b - a) / b := by
    have h0 : (0 : ℝ) ∉ uIcc (1 / b) (1 / a) := by
      rw [uIcc_of_le hba]
      exact fun h => (one_div_pos.2 hb).not_ge h.1
    rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_one_div
      (fun x hx h => h0 (h ▸ hx)) continuousOn_id) intervalIntegrable_const,
      integral_one_div h0, intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    · congr 1
      field_simp
    · field_simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hFanti.intervalIntegrable (a := 0) (b := 1 / b))
    (hFanti.intervalIntegrable (a := 1 / b) (b := 1 / a))
  change _ ≤ ∫ x, 1 / S x ∂ν
  linarith

lemma ratio_ge_window (hu : ∀ z, 0 < tail μ z) {z s : ℝ} (hs : 0 < s)
    (hD : ∀ t, 0 < t → t ≤ s → hazard μ (z + t) + hazard μ (z - t) - 2 * hazard μ z ≤ 1) :
    2 * Real.exp (-1) * (hazard μ z - hazard μ (z - s)) ≤ ratio μ z := by
  set κ := Real.exp (-1) * (tail μ z) ^ 2 with hκ
  have hpt : ∀ x ∈ Ico (z - s) z, κ * (1 / μ.real (Ioi x)) ≤ tail μ (2 * z - x) := by
    intro x hx
    have hSx : 0 < μ.real (Ioi x) :=
      (hu z).trans_le (measureReal_mono (Ici_subset_Ioi.2 hx.2))
    rw [mul_one_div]
    refine tail_leftcont fun y hy => ?_
    obtain ⟨x', hxx', hx'⟩ := exists_between (lt_min hx.2 (show x < 2 * z - y by linarith))
    obtain ⟨hx'z, hx'y⟩ := lt_min_iff.1 hx'
    refine le_trans ?_ (tail_antitone (show y ≤ 2 * z - x' by linarith))
    rw [div_le_iff₀ hSx]
    have hS : tail μ x' ≤ μ.real (Ioi x) := measureReal_mono (Ici_subset_Ioi.2 hxx')
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (tail_nonneg _))
    have h := hD (z - x') (by linarith) (by linarith [hx.1])
    rw [show z + (z - x') = 2 * z - x' by ring, sub_sub_cancel] at h
    rw [hκ, tail_eq_exp hu z, tail_eq_exp hu (2 * z - x'), tail_eq_exp hu x', sq,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hlog := log_ratio_le hu (show z - s ≤ z by linarith)
  rw [Real.log_div (hu _).ne' (hu _).ne'] at hlog
  have hH : hazard μ z - hazard μ (z - s) ≤ ∫ x in Ico (z - s) z, 1 / μ.real (Ioi x) ∂μ := by
    simp only [hazard]
    linarith
  have h1 : κ * (hazard μ z - hazard μ (z - s))
      ≤ ∫ x in Ico (z - s) z, tail μ (2 * z - x) ∂μ := by
    refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((integrableOn_one_div_strictTail hu _ _).const_mul κ)
      (integrable_tail_sub z μ).integrableOn measurableSet_Ico hpt
  have h2 : ∫ x in Ico (z - s) z, tail μ (2 * z - x) ∂μ ≤ ∫ x in Iio z, tail μ (2 * z - x) ∂μ :=
    setIntegral_mono_set (integrable_tail_sub z μ).integrableOn
      (ae_of_all _ fun _ => tail_nonneg _) (ae_of_all _ fun _ hx => hx.2)
  have hz := hu z
  rw [ratio, den_eq, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (h1.trans h2)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (num_ge z))
  rw [hκ]
  ring

end FeldheimRate
