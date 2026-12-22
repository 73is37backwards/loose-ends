module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Activation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace Occupancy
noncomputable section

def primeParam (p : ℕ) (hp : 2 ≤ p) : I :=
  ⟨1 - 1/(p:ℝ), by
    have H : (2:ℝ) ≤ p := by exact_mod_cast hp
    constructor
    · have h : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith
    · have h : 0 ≤ 1/(p:ℝ) := by positivity
      linarith⟩

def activationParam (p : ℕ) (hp : 2 ≤ p) : I :=
  ⟨2/(p:ℝ), by
    have H : (2:ℝ) ≤ p := by exact_mod_cast hp
    exact ⟨by positivity, (div_le_iff₀ (by linarith)).2 (by linarith)⟩⟩

def halfParam : I := ⟨1/2, by norm_num⟩

def fair : Measure Bool := bernoulliMeasure true false halfParam
instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

abbrev Mark := Bool × (Bool × ℕ)

def markMeasure (p : ℕ) (hp : 2≤p) : Measure Mark :=
  (bernoulliMeasure true false (activationParam p hp)).prod
    (fair.prod (geometricMeasure (primeParam p hp)))
instance (p : ℕ) (hp : 2≤p) : IsProbabilityMeasure (markMeasure p hp) := by
  unfold markMeasure; infer_instance

def exponent (m : Mark) : ℕ := if m.1 && m.2.1 then m.2.2+1 else 0

def geometricPrimeModel {ι : Type*} (p : ι→ℕ) (hp : ∀ i,2≤p i) : Measure (ι→ℕ) :=
  Measure.infinitePi (fun i => geometricMeasure (primeParam (p i) (hp i)))
instance {ι : Type*} (p : ι→ℕ) (hp : ∀ i,2≤p i) : IsProbabilityMeasure (geometricPrimeModel p hp) := by
  unfold geometricPrimeModel; infer_instance

def markedModel {ι : Type*} (p : ι→ℕ) (hp : ∀ i,2≤p i) : Measure (ι→Mark) :=
  Measure.infinitePi (fun i => markMeasure (p i) (hp i))
instance {ι : Type*} (p : ι→ℕ) (hp : ∀ i,2≤p i) : IsProbabilityMeasure (markedModel p hp) := by
  unfold markedModel; infer_instance

theorem primeParam_ne_zero (p:ℕ) (hp:2≤p) : primeParam p hp ≠ 0 := by
  intro he
  have H : (2:ℝ) ≤ p := by exact_mod_cast hp
  have D : 1/(p:ℝ)<1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have he' := congrArg Subtype.val he
  change 1-1/(p:ℝ)=0 at he'
  linarith

theorem geometric_singleton_real (p : ℕ) (hp : 2≤p) (n : ℕ) :
    (geometricMeasure (primeParam p hp)).real {n} =
      (1-1/(p:ℝ))*(1/(p:ℝ))^n := by
  rw [geometricMeasure_real_singleton (primeParam_ne_zero p hp)]
  change (1-(1-1/(p:ℝ)))^n*(1-1/(p:ℝ))=_
  rw [sub_sub_cancel]
  ring

theorem local_active_probability (p : ℕ) (hp : 2≤p) :
    (markMeasure p hp).real {m | m.1=true} = 2/(p:ℝ) := by
  have E : {m:Mark | m.1=true} = ({true}:Set Bool) ×ˢ (univ : Set (Bool×ℕ)) := by ext m; simp
  rw [E,measureReal_def,markMeasure,Measure.prod_prod,measure_univ,mul_one]
  rw [← measureReal_def]
  simp [activationParam]

theorem local_both_probability (p : ℕ) (hp : 2≤p) :
    (markMeasure p hp).real {m | m.1=true ∧ m.2.1=true} = 1/(p:ℝ) := by
  have E : {m:Mark | m.1=true ∧ m.2.1=true} = ({true}:Set Bool) ×ˢ (({true}:Set Bool) ×ˢ (univ : Set ℕ)) := by ext m; simp
  rw [E,measureReal_def,markMeasure,Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,ENNReal.toReal_mul]
  change ((bernoulliMeasure true false (activationParam p hp)).real {true}) * fair.real {true} = _
  have h1 : (bernoulliMeasure true false (activationParam p hp)).real {true} = 2/(p:ℝ) := by
    simp [activationParam]
  have h2 : fair.real {true} = 1/2 := by simp [fair,halfParam]
  rw [h1,h2]
  ring

theorem local_exponent_law (p : ℕ) (hp : 2≤p) :
    (markMeasure p hp).map exponent = geometricMeasure (primeParam p hp) := by
  apply Measure.ext_of_singleton
  intro n
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [← measureReal_def,← measureReal_def,geometric_singleton_real,
    measureReal_def,Measure.map_apply (measurable_of_countable exponent) (measurableSet_singleton n),← measureReal_def]
  cases n with
  | zero =>
    have E : exponent ⁻¹' ({0}:Set ℕ) = {m:Mark | m.1=true ∧ m.2.1=true}ᶜ := by
      ext m
      rcases m with ⟨a,b,k⟩
      cases a <;> cases b <;> simp [exponent]
    rw [E,measureReal_compl MeasurableSet.of_discrete,local_both_probability]
    simp
  | succ n =>
    have E : exponent ⁻¹' ({n+1}:Set ℕ) = ({true}:Set Bool) ×ˢ (({true}:Set Bool) ×ˢ ({n}:Set ℕ)) := by
      ext m
      rcases m with ⟨a,b,k⟩
      cases a <;> cases b <;> simp [exponent]
    rw [E,measureReal_def,markMeasure,Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul]
    change (bernoulliMeasure true false (activationParam p hp)).real {true} * (fair.real {true} * (geometricMeasure (primeParam p hp)).real {n})=_
    have h1 : (bernoulliMeasure true false (activationParam p hp)).real {true} = 2/(p:ℝ) := by simp [activationParam]
    have h2 : fair.real {true} = 1/2 := by simp [fair,halfParam]
    rw [h1,h2,geometric_singleton_real,pow_succ]
    ring

theorem exponent_model_law {ι:Type*} (p:ι→ℕ) (hp:∀ i,2≤p i) :
    (markedModel p hp).map (fun ω i => exponent (ω i)) = geometricPrimeModel p hp := by
  unfold markedModel geometricPrimeModel
  rw [Measure.infinitePi_map_pi _ (fun _=>measurable_of_countable exponent)]
  congr 1
  funext i
  exact local_exponent_law (p i) (hp i)

#print axioms local_active_probability
#print axioms geometric_singleton_real
#print axioms local_exponent_law
#print axioms exponent_model_law
end
end Occupancy

