module
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeTransfer
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.DivisorGrowth
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ExponentMonotonic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators Topology
namespace Occupancy
noncomputable section

def powerfulExp (n:ℕ) : ℕ := if 2 ≤ n then n else 0
def thinParam (p:ℕ) : I := ⟨(p:ℝ)/(p+1), by constructor; positivity; exact (div_le_one (by positivity)).mpr (by linarith)⟩
def thinMeasure (p:ℕ) : Measure Bool := bernoulliMeasure true false (thinParam p)
instance (p:ℕ) : IsProbabilityMeasure (thinMeasure p) := by unfold thinMeasure; infer_instance

abbrev PowerMark := ℕ × (ℕ × Bool)
def powerfulMarkMeasure (p:ℕ) (hp:2≤p) : Measure PowerMark :=
  (geometricMeasure (primeParam p hp)).prod ((geometricMeasure (primeParam p hp)).prod (thinMeasure p))
instance (p:ℕ) (hp:2≤p) : IsProbabilityMeasure (powerfulMarkMeasure p hp) := by
  unfold powerfulMarkMeasure; infer_instance

def markedExponent (m:PowerMark) : ℕ :=
  if 2 ≤ m.1 then m.1 else if 0 < m.2.1 ∧ m.2.2=true then 1 else 0

theorem local_below_two (p:ℕ) (hp:2≤p) :
    (geometricMeasure (primeParam p hp)).real {n:ℕ | n<2} = 1-(1/(p:ℝ))^2 := by
  have E : {n:ℕ|n<2}=({0}:Set ℕ)∪{1} := by ext n; simp; omega
  rw [E,measureReal_union (by simp) (measurableSet_singleton _)]
  rw [geometric_singleton_real,geometric_singleton_real]
  ring

theorem local_thin_one (p:ℕ) (hp:2≤p) :
    ((geometricMeasure (primeParam p hp)).prod (thinMeasure p)).real
      ({n:ℕ|0<n} ×ˢ ({true}:Set Bool)) = 1/((p:ℝ)+1) := by
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,←measureReal_def,←measureReal_def,
      local_present_real]
  have h : (thinMeasure p).real {true} = (p:ℝ)/(p+1) := by simp [thinMeasure,thinParam]
  rw [h]
  field_simp

theorem local_powerful_mark_law (p:ℕ) (hp:2≤p) :
    (powerfulMarkMeasure p hp).map markedExponent = geometricMeasure (primeParam p hp) := by
  apply Measure.ext_of_singleton
  intro n
  rw [←ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ←measureReal_def,←measureReal_def,geometric_singleton_real,
      measureReal_def,Measure.map_apply (measurable_of_countable markedExponent) (measurableSet_singleton _),
      ←measureReal_def]
  rcases n with _|_|n
  · have H : markedExponent ⁻¹' ({0}:Set ℕ) =
        {n:ℕ | n<2} ×ˢ ({n:ℕ|0<n} ×ˢ ({true}:Set Bool))ᶜ := by
      ext m; rcases m with ⟨a,b,c⟩
      cases c <;> simp [markedExponent] <;> (first | omega | split_ifs <;> (first | omega | (simp_all; omega)))
    rw [H,measureReal_def,powerfulMarkMeasure,Measure.prod_prod,ENNReal.toReal_mul,←measureReal_def,←measureReal_def,
      local_below_two,measureReal_compl MeasurableSet.of_discrete,probReal_univ,local_thin_one]
    have h : (p:ℝ)≠0 := by positivity
    field_simp [h]
    ring
  · have H : markedExponent ⁻¹' ({1}:Set ℕ) =
        {n:ℕ | n<2} ×ˢ ({n:ℕ|0<n} ×ˢ ({true}:Set Bool)) := by
      ext m; rcases m with ⟨a,b,c⟩
      cases c <;> simp [markedExponent] <;> split_ifs <;> (first | omega | simp_all)
    rw [H,measureReal_def,powerfulMarkMeasure,Measure.prod_prod,ENNReal.toReal_mul,←measureReal_def,←measureReal_def,
      local_below_two,local_thin_one]
    have h : (p:ℝ)≠0 := by positivity
    field_simp [h]
    ring_nf
    field_simp [h]
  · have H : markedExponent ⁻¹' ({n+2}:Set ℕ) =
        ({n+2}:Set ℕ) ×ˢ (Set.univ : Set (ℕ×Bool)) := by
      ext m; rcases m with ⟨a,b,c⟩
      cases c <;> simp [markedExponent] <;> split_ifs <;> simp_all <;> omega
    rw [H,measureReal_def,powerfulMarkMeasure,Measure.prod_prod,measure_univ,mul_one,←measureReal_def,
      geometric_singleton_real]


def powerTau (n:ℕ) : ℝ := (powerfulExp n:ℝ)+1

theorem powerTau_nonneg (n:ℕ) : 0≤powerTau n := by unfold powerTau; positivity

theorem powerTau_integrable (p:ℕ) (hp:2≤p) :
    Integrable powerTau (geometricMeasure (primeParam p hp)) := by
  let r : ℝ := 1/(p:ℝ)
  have hr : 0≤r := by positivity
  have hr1 : r<1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega)))
  have hnorm : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr]
  rw [integrable_geometricMeasure_iff (primeParam_ne_zero p hp)]
  change Summable (fun n:ℕ => (1-(1-r))^n*(1-r)*‖powerTau n‖)
  simp only [sub_sub_cancel,Real.norm_eq_abs,abs_of_nonneg (powerTau_nonneg _)]
  have hs : Summable (fun n:ℕ => r^n * (1-r) * ((n:ℝ)+1)) := by
    convert (((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
      (summable_geometric_of_norm_lt_one hnorm)).mul_left (1-r)) using 1
    ext n; simp; ring
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (mul_nonneg (pow_nonneg hr _) (by linarith)) (powerTau_nonneg _)) ?_ hs
  intro n
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr _) (by linarith))
  unfold powerTau powerfulExp
  split_ifs <;> simp

theorem powerTau_mean_le (p:ℕ) (hp:2≤p) :
    (∫ n,powerTau n ∂geometricMeasure (primeParam p hp)) ≤ 1+4/(p:ℝ)^2 := by
  let r : ℝ := 1/(p:ℝ)
  have hr : 0≤r := by positivity
  have hr2 : r≤1/2 := (div_le_iff₀ (by positivity)).mpr (by
    have H : (2:ℝ)≤p := by exact_mod_cast hp
    linarith)
  have hr1 : r<1 := by linarith
  have hnorm : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr]
  have hs1 : Summable (fun n:ℕ => (n:ℝ)*r^n) := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs0 : Summable (fun n:ℕ => r^n) := summable_geometric_of_norm_lt_one hnorm
  rw [integral_geometricMeasure (primeParam_ne_zero p hp)]
  change (∑' n:ℕ,(1-(1-r))^n*(1-r)*powerTau n) ≤ 1+4/(p:ℝ)^2
  simp only [sub_sub_cancel]
  have hs : Summable (fun n:ℕ=>r^n*(1-r)*powerTau n) := by
    have H := (integrable_geometricMeasure_iff (primeParam_ne_zero p hp)).mp (powerTau_integrable p hp)
    simpa [primeParam,r,Real.norm_eq_abs,abs_of_nonneg (powerTau_nonneg _)] using H
  have H := hs.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ,Finset.sum_range_one] at H
  have h0 : powerTau 0=1 := by norm_num [powerTau,powerfulExp]
  have h1 : powerTau 1=1 := by norm_num [powerTau,powerfulExp]
  simp only [h0,h1,pow_zero,pow_one,mul_one,one_mul] at H
  have ht : (∑' n:ℕ, r^(n+2)*(1-r)*powerTau (n+2)) =
      (r^2*(1-r))*((∑' n:ℕ,(n:ℝ)*r^n)+3*(∑' n:ℕ,r^n)) := by
    simp only [powerTau,powerfulExp,show ∀ n:ℕ,2≤n+2 by omega,ite_true,Nat.cast_add,Nat.cast_ofNat]
    rw [←hs0.tsum_mul_left 3,←hs1.tsum_add (hs0.mul_left 3),←tsum_mul_left]
    congr 1; funext n; rw [pow_add]; ring
  rw [ht,tsum_coe_mul_geometric_of_norm_lt_one hnorm,tsum_geometric_of_lt_one hr hr1] at H
  have hformula : (∑' n:ℕ,r^n*(1-r)*powerTau n)=1+r^2*(2-r)/(1-r) := by
    rw [← H]
    field_simp [show 1-r≠0 by linarith]
    ring
  rw [hformula]
  have hbound : r^2*(2-r)/(1-r)≤4*r^2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (show 0≤2-3*r by linarith)]
  have he : 4*r^2=4/(p:ℝ)^2 := by dsimp [r]; ring
  linarith

#print axioms powerTau_mean_le

#print axioms local_powerful_mark_law
end
end Occupancy

