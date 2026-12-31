module
public import problems.moreira_versteegen_sumset_growth.lean.RichSelection
public import problems.moreira_versteegen_sumset_growth.lean.RichCriterionMeasure

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory
open scoped BigOperators

/-- A positive fraction of a rich sequence still contains arbitrarily rich finite
sets in the original prefixes, after deleting any fixed finite set. -/
theorem rich_fraction {h : ℕ → ℕ} {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hr : RichSequence h F M) (hh : ∀ n, 1 ≤ h n)
    (G : ℕ → Finset ℤ) (hGF : ∀ n, G n ⊆ F n)
    {c : ℝ} (hc : 0 < c)
    (hfrac : ∀ᶠ n in atTop, c * ((F n).card : ℝ) ≤ ((G n).card : ℝ))
    (D : Finset ℤ) (K L : ℕ) :
    ∃ n, K ≤ M n ∧ ∃ S : Finset ℤ, S ⊆ G n ∧ Disjoint S D ∧
      S ⊆ Icc 1 (M n : ℤ) ∧ L * h (M n) ≤ S.card := by
  obtain ⟨R, hR⟩ := exists_nat_gt (((L + D.card : ℕ) : ℝ) / c)
  have hRc : ((L + D.card : ℕ) : ℝ) < c * (R : ℝ) := by
    have := (div_lt_iff₀ hc).mp hR
    linarith
  have hMR : ∀ᶠ n in atTop, K ≤ M n :=
    hr.endpoint_mono.tendsto_atTop.eventually (eventually_ge_atTop K)
  obtain ⟨n, hn⟩ := (hMR.and ((hr.rate R).and hfrac)).exists
  refine ⟨n, hn.1, G n \ D, sdiff_subset, sdiff_disjoint, ?_, ?_⟩
  · exact sdiff_subset.trans ((hGF n).trans (hr.subset_prefix n))
  have hhreal : (1 : ℝ) ≤ h (M n) := by exact_mod_cast hh (M n)
  have hcount : ((R * h (M n) : ℕ) : ℝ) ≤ ((F n).card : ℝ) := by exact_mod_cast hn.2.1
  push_cast at hcount hRc
  have hlarge : (L : ℝ) * h (M n) + D.card ≤ ((G n).card : ℝ) := by
    calc
      (L : ℝ) * h (M n) + D.card ≤ ((L : ℝ) + D.card) * h (M n) := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ D.card by positivity) (sub_nonneg.mpr hhreal)]
      _ ≤ c * ((R : ℝ) * h (M n)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hRc.le (by positivity)
      _ ≤ c * ((F n).card : ℝ) := mul_le_mul_of_nonneg_left hcount hc.le
      _ ≤ ((G n).card : ℝ) := hn.2.2
  have hlargeNat : L * h (M n) + D.card ≤ (G n).card := by exact_mod_cast hlarge
  have hsd := Finset.card_sdiff_add_card (G n) D
  have hU := card_le_card (subset_union_left : G n ⊆ G n ∪ D)
  omega

/-- Quantitative removal of an exceptional set from a positive fraction. -/
theorem fraction_minus_exception {F : ℕ → Finset ℤ} {P Q : ℤ → Prop}
    [DecidablePred P] [DecidablePred Q] {c : ℝ}
    (hfrac : ∀ᶠ n in atTop, c * ((F n).card : ℝ) ≤ ((F n).filter P).card)
    (hbad : ∀ᶠ n in atTop, (((F n).filter Q).card : ℝ) ≤ (c / 2) * (F n).card) :
    ∀ᶠ n in atTop, (c / 2) * ((F n).card : ℝ) ≤ ((F n).filter (fun t => P t ∧ ¬ Q t)).card := by
  filter_upwards [hfrac, hbad] with n hn hb
  have hsplit : ((F n).filter P) ⊆ (F n).filter (fun t => P t ∧ ¬Q t) ∪ (F n).filter Q := by
    intro t ht
    rw [mem_union]
    obtain ⟨htF, htP⟩ := mem_filter.mp ht
    by_cases h : Q t
    · right; exact mem_filter.mpr ⟨htF,h⟩
    · left; exact mem_filter.mpr ⟨htF,htP,h⟩
  have hcount := (card_le_card hsplit).trans (card_union_le _ _)
  have hcountr : (((F n).filter P).card : ℝ) ≤
      ((F n).filter (fun t => P t ∧ ¬ Q t)).card + ((F n).filter Q).card := by exact_mod_cast hcount
  linarith

/-- A direct finite Markov estimate turns the unchanged weak-correlation
mean-zero assertion into an eventually small exceptional fraction. -/
theorem weak_exception {F : ℕ → Finset ℤ} (hF : ∀ n, (F n).Nonempty)
    (w : ℤ → ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hmean : Tendsto (fun n => avg (F n) fun t => |w t|) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (((F n).filter fun t => a ≤ |w t|).card : ℝ) ≤ c * (F n).card := by
  have him : ∀ᶠ n in atTop, avg (F n) (fun t => |w t|) < a * c :=
    hmean.eventually (gt_mem_nhds (mul_pos ha hc))
  filter_upwards [him] with n hn
  let E := (F n).filter fun t => a ≤ |w t|
  have he : a * (E.card : ℝ) ≤ ∑ t ∈ F n, |w t| := calc
    a * (E.card : ℝ) = ∑ t ∈ E, a := by simp [mul_comm]
    _ ≤ ∑ t ∈ E, |w t| := sum_le_sum (fun t ht => (mem_filter.mp ht).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => abs_nonneg _)
  have hcard : (0 : ℝ) < (F n).card := by exact_mod_cast (hF n).card_pos
  have hmean' : (∑ t ∈ F n, |w t|) < a * c * (F n).card := (div_lt_iff₀ hcard).mp hn
  apply (le_of_mul_le_mul_left ?_ ha)
  simpa only [← mul_assoc] using he.trans hmean'.le

/-- The quantitative form of Claim A: prescribed positive-fraction returns in
ordinary prefixes, with arbitrary finite deletion. -/
theorem claimA_rich {h : ℕ → ℕ} {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hr : RichSequence h F M) (hh : ∀ n, 1 ≤ h n)
    (P : ℤ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 < c)
    (hfrac : ∀ᶠ n in atTop, c * ((F n).card : ℝ) ≤ ((F n).filter P).card)
    (D : Finset ℤ) (K L : ℕ) :
    ∃ N ≥ K, ∃ S : Finset ℤ, S ⊆ Icc 1 (N : ℤ) ∧ Disjoint S D ∧
      L * h N ≤ S.card ∧ ∀ t ∈ S, P t := by
  obtain ⟨n, hn, S, hSG, hdis, hSP, hsc⟩ :=
    rich_fraction hr hh (fun n => (F n).filter P) (fun _ => filter_subset _ _)
      hc hfrac D K L
  exact ⟨M n, hn, S, hSP, hdis, hsc, fun t ht => (mem_filter.mp (hSG ht)).2⟩

/-- The quantitative extraction used in Claim B from the original uniform
structured-correlation estimate and mean-zero weak remainder. The latter is
used along the actual rich sequence, never a translated sequence. -/
theorem claimB_rich {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {h : ℕ → ℕ} {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hr : RichSequence h F M) (hh : ∀ n, 1 ≤ h n)
    (P : ℤ → Prop) [DecidablePred P] (W : ℤ → Set X)
    (u w : ℤ → ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hfrac : ∀ᶠ n in atTop, c * ((F n).card : ℝ) ≤ ((F n).filter P).card)
    (hmeas : ∀ t, P t → MeasurableSet (W t))
    (hstruct : ∀ t, P t → 3 * η / 4 ≤ u t)
    (hcorr : ∀ t, P t → u t + w t ≤ μ.real (W t))
    (hmean : Tendsto (fun n => avg (F n) fun t => |w t|) atTop (𝓝 0))
    (D : Finset ℤ) (K L : ℕ) :
    ∃ N ≥ K, ∃ R : Finset ℤ, R ⊆ Icc 1 (N : ℤ) ∧ Disjoint R D ∧
      L * h N ≤ R.card ∧ (∀ t ∈ R, P t) ∧ 0 < μ (⋂ t ∈ R, W t) := by
  classical
  have hbad := weak_exception hr.nonempty w (show 0 < η / 4 by positivity)
    (show 0 < c / 2 by positivity) hmean
  have hgood := fraction_minus_exception (Q := fun t => η / 4 ≤ |w t|) hfrac hbad
  obtain ⟨A, hA⟩ := exists_nat_gt (((max 1 L : ℕ) : ℝ) / (η / 4))
  have hA' : ((max 1 L : ℕ) : ℝ) < η / 4 * (A : ℝ) := by
    have := (div_lt_iff₀ (show 0 < η / 4 by positivity)).mp hA
    linarith
  have hAp : 0 < A := by
    by_contra! hAp
    have hAz : A = 0 := by omega
    simp [hAz] at hA'
    norm_num at hA'
  obtain ⟨N, hN, S, hSP, hSD, hSc, hSf⟩ :=
    claimA_rich hr hh (fun t => P t ∧ ¬ η / 4 ≤ |w t|)
      (show 0 < c / 2 by positivity) hgood D K A
  have hScp : 0 < S.card := lt_of_lt_of_le (Nat.mul_pos hAp (hh N)) hSc
  obtain ⟨R, hRS, hRc, hRm⟩ := simultaneous_intersection μ S
    (card_pos.mp hScp) W (fun t ht => hmeas t (hSf t ht).1)
    (show 0 < η / 2 by positivity) (fun t ht => by
      have hg := hSf t ht
      have hw := (abs_lt.mp (lt_of_not_ge hg.2)).1
      linarith [hstruct t hg.1, hcorr t hg.1])
  refine ⟨N, hN, R, hRS.trans hSP, hSD.mono_left hRS, ?_,
    fun t ht => (hSf t (hRS ht)).1, hRm⟩
  have hAL : (L : ℝ) ≤ η / 4 * (A : ℝ) :=
    (show (L : ℝ) ≤ ((max 1 L : ℕ) : ℝ) by exact_mod_cast le_max_right 1 L).trans hA'.le
  have hScR : ((A : ℝ) * h N) ≤ (S.card : ℝ) := by exact_mod_cast hSc
  have he : (L : ℝ) * h N ≤ (R.card : ℝ) := calc
    (L : ℝ) * h N ≤ (η / 4 * (A : ℝ)) * h N := mul_le_mul_of_nonneg_right hAL (by positivity)
    _ = η / 4 * ((A : ℝ) * h N) := by ring
    _ ≤ η / 4 * (S.card : ℝ) := mul_le_mul_of_nonneg_left hScR (by positivity)
    _ ≤ (R.card : ℝ) := by convert hRc using 1; ring
  exact_mod_cast he

end MoreiraVersteegenGrowth
