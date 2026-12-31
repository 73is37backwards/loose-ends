module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter MeasureTheory
open scoped BigOperators

/-- Finite simultaneous return lemma. Uniform probability of each return set
produces a positive-measure intersection of a fixed fraction of the family. -/
theorem simultaneous_intersection {X ι : Type*} [MeasurableSpace X] [Countable ι] (μ : Measure X)
    [IsProbabilityMeasure μ] (S : Finset ι) (hS : S.Nonempty)
    (W : ι → Set X) (hm : ∀ t ∈ S, MeasurableSet (W t))
    {c : ℝ} (hc : 0 < c) (hw : ∀ t ∈ S, c ≤ μ.real (W t)) :
    ∃ R : Finset ι, R ⊆ S ∧ (c / 2) * (S.card : ℝ) ≤ (R.card : ℝ) ∧
      0 < μ (⋂ t ∈ R, W t) := by
  classical
  by_contra! hno
  let I : Finset ι → Set X := fun R => ⋂ t ∈ R, W t
  have hnull (R : Finset ι) (hsub : R ⊆ S) (hbig : c / 2 * S.card ≤ (R.card : ℝ)) :
      μ (I R) = 0 := le_bot_iff.mp (hno R hsub hbig)
  have hAE (R : Finset ι) : ∀ᵐ x ∂μ, R ⊆ S → c / 2 * S.card ≤ (R.card : ℝ) → x ∉ I R := by
    by_cases hR : R ⊆ S ∧ c / 2 * S.card ≤ (R.card : ℝ)
    · have hnot : ∀ᵐ x ∂μ, x ∉ I R := by
        rw [ae_iff]
        simpa using hnull R hR.1 hR.2
      filter_upwards [hnot] with x hx _ _
      exact hx
    · exact ae_of_all μ fun x hs hb => False.elim (hR ⟨hs,hb⟩)
  let C : X → ℝ := fun x => ∑ t ∈ S, (W t).indicator (fun _ => (1 : ℝ)) x
  have hcard (x : X) : C x = ((S.filter fun t => x ∈ W t).card : ℝ) := by
    simp only [C, Set.indicator_apply]
    rw [← Finset.sum_filter]
    simp
  have hbound : ∀ᵐ x ∂μ, C x ≤ c / 2 * S.card := by
    filter_upwards [ae_all_iff.mpr hAE] with x hx
    let R := S.filter fun t => x ∈ W t
    have hmem : x ∈ I R := by
      simp only [I, Set.mem_iInter]
      intro t ht
      exact (mem_filter.mp ht).2
    rw [hcard]
    exact le_of_not_ge (fun hb => hx R (filter_subset _ _) hb hmem)
  have hInt (t : ι) (ht : t ∈ S) : Integrable ((W t).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hm t ht)
  have hCInt : Integrable C μ := integrable_finsetSum S hInt
  have hlo : (S.card : ℝ) * c ≤ ∫ x, C x ∂μ := by
    change (S.card : ℝ) * c ≤ ∫ x, ∑ t ∈ S, (W t).indicator (fun _ => (1 : ℝ)) x ∂μ
    rw [integral_finsetSum S hInt]
    calc
      (S.card : ℝ) * c = ∑ t ∈ S, c := by simp
      _ ≤ _ := sum_le_sum (fun t ht => by
        rw [show (fun (_ : X) => (1 : ℝ)) = 1 from rfl, integral_indicator_one (hm t ht)]
        exact hw t ht)
  have hup : (∫ x, C x ∂μ) ≤ c / 2 * S.card := by
    have he := integral_mono_ae hCInt (integrable_const (c / 2 * (S.card : ℝ))) hbound
    simpa using he
  have hspos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  nlinarith [mul_pos hspos hc]

end MoreiraVersteegenGrowth
