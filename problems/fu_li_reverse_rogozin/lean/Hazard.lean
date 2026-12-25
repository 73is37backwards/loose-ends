module

public import problems.fu_li_reverse_rogozin.lean.RogozinCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace ReverseRogozin

theorem logConcave_product {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hLC : LogConcave f)
    {l u v r : ℝ} (hlu : l ≤ u) (hur : u ≤ r) (huv : u+v=l+r) :
    f l * f r ≤ f u * f v := by
  rcases hlu.eq_or_lt with h | hlu
  · subst u; have hv : v=r := by linarith
    simp [hv]
  rcases hur.eq_or_lt with h | hur
  · subst u; have hv : v=l := by linarith
    simp [hv,mul_comm]
  by_cases hfl : f l = 0
  · simp [hfl, mul_nonneg (hf _) (hf _)]
  by_cases hfr : f r = 0
  · simp [hfr, mul_nonneg (hf _) (hf _)]
  have hp : 0 < (u-l)/(r-l) := div_pos (sub_pos.mpr hlu) (by linarith)
  have hq : (u-l)/(r-l) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let t := (u-l)/(r-l)
  have ht0 : 0 < t := hp
  have ht1 : t < 1 := hq
  have hu : (1-t)*l + t*r = u := by
    dsimp [t]; field_simp [show r-l≠0 by linarith]; ring
  have hv : (1-(1-t))*l + (1-t)*r = v := by linarith [hu]
  have H := hLC l r t ht0 ht1
  have K := hLC l r (1-t) (by linarith) (by linarith)
  rw [hu] at H
  rw [hv, show 1 - (1-t) = t by ring] at K
  calc
    f l * f r = (f l ^ (1-t)*f l ^ t) * (f r ^ t * f r ^ (1-t)) := by
      rw [← Real.rpow_add (lt_of_le_of_ne (hf _) (Ne.symm hfl)),
        ← Real.rpow_add (lt_of_le_of_ne (hf _) (Ne.symm hfr))]
      simp [show 1-t+t=1 by ring, show t+(1-t)=1 by ring]
    _ = (f l ^ (1-t)*f r ^ t) * (f l ^ t * f r ^ (1-t)) := by ring
    _ ≤ f u * f v := mul_le_mul H K (mul_nonneg (Real.rpow_nonneg (hf _) _) (Real.rpow_nonneg (hf _) _)) (hf _)

def leftMass (f : ℝ → ℝ) (x : ℝ) := ∫ y in Iic x, f y

def rightMass (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi x, f y

theorem left_add_right_mass {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    leftMass f x + rightMass f x = ∫ y, f y := by
  unfold leftMass rightMass
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
    Iic_union_Ioi, setIntegral_univ]

theorem integral_shift_leftMass (f : ℝ → ℝ) (x : ℝ) :
    (∫ y in Iic (0:ℝ), f (y+x)) = leftMass f x := by
  let E := MeasurableEquiv.addRight x
  have H := E.measurableEmbedding.setIntegral_map (μ:=volume) f (Iic x)
  have he : (E:ℝ→ℝ) = fun z => z+x := rfl
  rw [he, (measurePreserving_add_right volume x).map_eq] at H
  have eq : (fun z : ℝ => z+x) ⁻¹' Iic x = Iic 0 := by
    ext z
    simp [mem_Iic]
  rw [eq] at H
  exact H.symm

theorem integral_shift_rightMass (f : ℝ → ℝ) (x : ℝ) :
    (∫ y in Ioi (0:ℝ), f (y+x)) = rightMass f x := by
  let E := MeasurableEquiv.addRight x
  have H := E.measurableEmbedding.setIntegral_map (μ:=volume) f (Ioi x)
  have he : (E:ℝ→ℝ) = fun z => z+x := rfl
  rw [he, (measurePreserving_add_right volume x).map_eq] at H
  have eq : (fun z : ℝ => z+x) ⁻¹' Ioi x = Ioi 0 := by
    ext z
    simp [mem_Ioi]
  rw [eq] at H
  exact H.symm

theorem integrable_shift {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun y => f (y+x)) :=
  ((measurePreserving_add_right volume x).integrable_comp hf.aestronglyMeasurable).2 hf

theorem left_hazard {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hLC : LogConcave f) {x m : ℝ} (hxm : x ≤ m) :
    f m * leftMass f x ≤ f x * leftMass f m := by
  have H : ∀ z ∈ Iic (0:ℝ), f m * f (z+x) ≤ f x * f (z+m) := by
    intro z hz
    have H := logConcave_product hn hLC (l:=z+x) (u:=x) (v:=z+m) (r:=m)
      (by have := hz; simp only [mem_Iic] at this; linarith) hxm (by ring)
    simpa [mul_comm] using H
  have h := integral_mono_ae ((integrable_shift hf x).integrableOn.const_mul (f m))
    ((integrable_shift hf m).integrableOn.const_mul (f x))
    ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ H))
  rw [integral_const_mul, integral_const_mul, integral_shift_leftMass, integral_shift_leftMass] at h
  exact h

theorem right_hazard {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hLC : LogConcave f) {x m : ℝ} (hmx : m ≤ x) :
    f m * rightMass f x ≤ f x * rightMass f m := by
  have H : ∀ z ∈ Ioi (0:ℝ), f m * f (z+x) ≤ f x * f (z+m) := by
    intro z hz
    have H := logConcave_product hn hLC (l:=m) (u:=x) (v:=z+m) (r:=z+x)
      hmx (by have := hz; simp only [mem_Ioi] at this; linarith) (by ring)
    exact H
  have h := integral_mono_ae ((integrable_shift hf x).integrableOn.const_mul (f m))
    ((integrable_shift hf m).integrableOn.const_mul (f x))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ H))
  rw [integral_const_mul, integral_const_mul, integral_shift_rightMass, integral_shift_rightMass] at h
  exact h

end ReverseRogozin
#print axioms ReverseRogozin.logConcave_product
#print axioms ReverseRogozin.left_hazard
#print axioms ReverseRogozin.right_hazard
