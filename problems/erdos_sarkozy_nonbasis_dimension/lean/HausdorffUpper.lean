module

public import problems.erdos_sarkozy_nonbasis_dimension.lean.Definitions

@[expose] public section

namespace NonbasisDimension

open Set Filter MeasureTheory Metric
open scoped Classical ENNReal NNReal Topology

/-- The set of all real encodings whose first `m` binary membership digits match `B`. -/
noncomputable def prefixImage (m : ℕ) (B : Finset ℕ) : Set ℝ :=
  encode '' {A : Set ℕ | ∀ i < m, i ∈ A ↔ i ∈ B}

theorem mem_prefixImage {A : Set ℕ} {m : ℕ} {B : Finset ℕ}
    (h : ∀ i < m, i ∈ A ↔ i ∈ B) : encode A ∈ prefixImage m B :=
  ⟨A, h, rfl⟩

/-- Exact binary prefix diameter; this works even when endpoints have two expansions. -/
theorem ediam_prefixImage (m : ℕ) (B : Finset ℕ) :
    ediam (prefixImage m B) ≤ ENNReal.ofReal ((2 : ℝ)^m)⁻¹ := by
  apply Metric.ediam_le_of_forall_dist_le
  rintro _ ⟨A, hA, rfl⟩ _ ⟨C, hC, rfl⟩
  rw [Real.dist_eq]
  unfold encode
  apply Real.abs_ofDigits_sub_ofDigits_le
  intro i hi
  have h : i ∈ A ↔ i ∈ C := (hA i hi).trans (hC i hi).symm
  simp only [h]

/-- Hausdorff-Cantelli covering lemma with variable finite or countable families. -/
theorem hausdorffMeasure_limsup_zero {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    (s : Set ℝ) (a : ℝ) (U : ∀ n, ι n → Set ℝ) (r : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0))
    (hdiam : ∀ n i, ediam (U n i) ≤ r n)
    (hcov : ∀ N, s ⊆ ⋃ j, ⋃ i, U (j+N) i)
    (hcost : (∑' n, ∑' i, ediam (U n i) ^ a) ≠ ∞) :
    Measure.hausdorffMeasure a s = 0 := by
  let T (N : ℕ) (p : Σ j : ℕ, ι (j+N)) : Set ℝ := U (p.1+N) p.2
  let R (N : ℕ) : ℝ≥0∞ := ⨆ j : ℕ, r (j+N)
  have hR : Tendsto R atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨by simp, ?_⟩
    intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.1 hr).2 c hc)
    exact eventually_atTop.2 ⟨M, fun N hN => lt_of_le_of_lt
      (iSup_le fun j : ℕ => (hM (j+N) (by omega)).le) hcb⟩
  have ht : ∀ᶠ N in atTop, ∀ p, ediam (T N p) ≤ R N := by
    exact Eventually.of_forall fun N p => (hdiam _ _).trans (le_iSup (fun j : ℕ => r (j+N)) p.1)
  have hs : ∀ᶠ N in atTop, s ⊆ ⋃ p, T N p := by
    apply Eventually.of_forall
    intro N x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov N hx)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨⟨j,i⟩,hi⟩
  have hm := Measure.hausdorffMeasure_le_liminf_tsum a s R hR T ht hs
  have ht' : Tendsto (fun N => ∑' p : Σ j : ℕ, ι (j+N), ediam (T N p) ^ a) atTop (𝓝 0) := by
    simp only [T, tsum_sigma']
    exact ENNReal.tendsto_sum_nat_add _ hcost
  rw [ht'.liminf_eq] at hm
  exact le_antisymm hm bot_le

/-- Binary prefix diameter scale tends to zero as the number of specified digits tends to infinity. -/
theorem binaryScale_tendsto_zero : Tendsto (fun m : ℕ => ENNReal.ofReal (((2 : ℝ)^m)⁻¹)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [inv_pow, Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)

/-- The two lengths need not grow at the same rate. The cost is precisely the real sum
of the sparse prefix and full prefix family cardinalities times the diameter powers. -/
theorem hausdorffMeasure_two_prefix_families (a : ℝ) (ha : 0 ≤ a)
    (S : Set ℝ) (m l : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hl : Tendsto l atTop atTop)
    (F G : ℕ → Finset (Finset ℕ))
    (hcov : ∀ N, S ⊆ ⋃ j, (⋃ B : F (j+N), prefixImage (m (j+N)) B.val) ∪
      (⋃ B : G (j+N), prefixImage (l (j+N)) B.val))
    (hs : Summable (fun n => (F n).card * (((2 : ℝ)^(m n))⁻¹)^a +
      (G n).card * (((2 : ℝ)^(l n))⁻¹)^a)) : Measure.hausdorffMeasure a S = 0 := by
  let r (n : ℕ) : ℝ≥0∞ := max (ENNReal.ofReal (((2 : ℝ)^(m n))⁻¹))
    (ENNReal.ofReal (((2 : ℝ)^(l n))⁻¹))
  let U (n : ℕ) : (F n : Type) ⊕ (G n : Type) → Set ℝ :=
    Sum.elim (fun B => prefixImage (m n) B.val) (fun B => prefixImage (l n) B.val)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (binaryScale_tendsto_zero.comp hm).max (binaryScale_tendsto_zero.comp hl)
  have hd : ∀ n i, ediam (U n i) ≤ r n := by
    intro n i
    rcases i with i|i
    · exact (ediam_prefixImage _ _).trans (le_max_left _ _)
    · exact (ediam_prefixImage _ _).trans (le_max_right _ _)
  have hc : ∀ N, S ⊆ ⋃ j, ⋃ i, U (j+N) i := by
    intro N x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov N hx)
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rcases hj with hj|hj
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩
  apply hausdorffMeasure_limsup_zero S a U r hr hd hc
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
  rw [tsum_fintype, Fintype.sum_sum_type]
  simp only [U, Sum.elim_inl, Sum.elim_inr]
  calc
    _ ≤ (∑ _ : F n, ENNReal.ofReal (((2 : ℝ)^(m n))⁻¹)^a) +
        (∑ _ : G n, ENNReal.ofReal (((2 : ℝ)^(l n))⁻¹)^a) := by
      apply add_le_add <;> apply Finset.sum_le_sum <;> intro i hi <;>
        exact ENNReal.rpow_le_rpow (ediam_prefixImage _ _) ha
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) ha]
      simp

/-- Passing from zero Hausdorff measure above the endpoint to dimension at most one half. -/
theorem dimH_le_half_of_measures (S : Set ℝ)
    (hs : ∀ a : ℝ, 1/2 < a → Measure.hausdorffMeasure a S = 0) :
    dimH S ≤ (1/2 : ℝ≥0∞) := by
  apply dimH_le
  intro a ha
  by_contra! h
  have hh : ((1/2 : ℝ≥0) : ℝ≥0∞) < (a : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simpa using h
  have h' : (1/2 : ℝ) < (a : ℝ) := by exact_mod_cast (ENNReal.coe_lt_coe.mp hh)
  rw [hs _ h'] at ha
  simp at ha

/-- The arithmetic cover hypotheses at each sufficiently large missing integer imply the
actual Hausdorff dimension upper bound for the binary image of all infinite 3-nonbases. -/
theorem encodedGamma_three_dim_upper_of_families (m l : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hl : Tendsto l atTop atTop)
    (F G : ℕ → Finset (Finset ℕ)) (n₀ : ℕ)
    (hmiss : ∀ A : Set ℕ, ∀ n ≥ n₀, ¬ kSum A 3 n →
      (∃ B ∈ F n, ∀ i < m n, i ∈ A ↔ i ∈ B) ∨
      (∃ B ∈ G n, ∀ i < l n, i ∈ A ↔ i ∈ B))
    (hcost : ∀ a : ℝ, 1/2 < a → Summable (fun n =>
      (F n).card * (((2 : ℝ)^(m n))⁻¹)^a + (G n).card * (((2 : ℝ)^(l n))⁻¹)^a)) :
    dimH (encodedGamma 3) ≤ (1/2 : ℝ≥0∞) := by
  apply dimH_le_half_of_measures
  intro a ha
  refine hausdorffMeasure_two_prefix_families a (by linarith) _ m l hm hl F G ?_ (hcost a ha)
  intro N x hx
  rcases hx with ⟨A, hA, rfl⟩
  have hnon := hA.2
  unfold IsAsymptoticBasis at hnon
  push Not at hnon
  obtain ⟨n, hn, hmissn⟩ := hnon (max N n₀)
  have hN : N ≤ n := (le_max_left _ _).trans hn
  have hn₀ : n₀ ≤ n := (le_max_right _ _).trans hn
  refine mem_iUnion.mpr ⟨n-N, ?_⟩
  rw [Nat.sub_add_cancel hN]
  rcases hmiss A n hn₀ hmissn with ⟨B,hB,h⟩ | ⟨B,hB,h⟩
  · exact Or.inl (mem_iUnion.mpr ⟨⟨B,hB⟩,mem_prefixImage h⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨B,hB⟩,mem_prefixImage h⟩)

end NonbasisDimension
