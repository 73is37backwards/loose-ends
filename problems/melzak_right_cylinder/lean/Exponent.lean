module
public import problems.melzak_right_cylinder.lean.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- The literal universal power lower bound sought in Problem 38, using
genuine right cylinders and a positive dimension-independent constant. -/
def UniversalCylinderExponent (a : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ), 2≤n → ∀ K : Set (E n), Body K →
    ∃ C : Set (E n), GenuineRightCylinder C ∧ Body C ∧ C⊆K ∧
      c/(n:ℝ)^a*vol K≤vol C

/-- The constructed anisotropic simplices rule out every exponent below 1/2. -/
theorem melzak38_no_smaller_exponent
    (P : ∀ n : ℕ, 2≤n → PublishedMarginalBound n) {a : ℝ}
    (ha : a<1/2) : ¬ UniversalCylinderExponent a := by
  rintro ⟨c,hc,h⟩
  let A : ℝ := 384*Real.sqrt 2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/2-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (A/c+1))
  let n := max 2 N
  have hn : 2≤n := le_max_left _ _
  have hnN : N≤n := le_max_right _ _
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hnexp : A/c+1≤(n:ℝ)^(1/2-a) := hN n hnN
  obtain ⟨K,hK,hKU⟩ := melzak38_upper hn (P n hn)
  obtain ⟨C,hC,_,hsub,hCL⟩ := h n hn K hK
  have hV := vol_pos hK
  have hap : 0<(n:ℝ)^a := Real.rpow_pos_of_pos hnR _
  have hhalf : 0<(n:ℝ)^(1/2:ℝ) := Real.rpow_pos_of_pos hnR _
  have hCU := hKU C (genuine_is_right hC) hsub
  change c/(n:ℝ)^a*vol K≤vol C at hCL
  change vol C≤(A/Real.sqrt (n:ℝ))*vol K at hCU
  have hle : c/(n:ℝ)^a≤A/(n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact le_of_mul_le_mul_right (hCL.trans hCU) hV
  have hcross : c*(n:ℝ)^(1/2:ℝ)≤A*(n:ℝ)^a :=
    (div_le_div_iff₀ hap hhalf).mp hle
  have hfinal : c*(n:ℝ)^(1/2-a)≤A := by
    rw [Real.rpow_sub hnR,← mul_div_assoc]
    exact (div_le_iff₀ hap).mpr hcross
  have hbad := mul_le_mul_of_nonneg_left hnexp hc.le
  rw [mul_add,mul_div_cancel₀ _ hc.ne',mul_one] at hbad
  linarith

/-- The exact set of admissible universal exponents is [1/2, ∞). -/
theorem melzak38_exponent_exact
    (I : ∀ n : ℕ, 2≤n → PublishedInball n)
    (P : ∀ n : ℕ, 2≤n → PublishedMarginalBound n) (a : ℝ) :
    UniversalCylinderExponent a ↔ (1:ℝ)/2≤a := by
  constructor
  · intro h
    by_contra! hsmall
    exact melzak38_no_smaller_exponent P hsmall h
  · intro ha
    refine ⟨1/32,by norm_num,?_⟩
    intro n hn K hK
    obtain ⟨C,hCg,hCb,hsub,hlo⟩ := melzak38_genuine_lower hn (I n hn) hK
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have hp : Real.sqrt (n:ℝ)≤(n:ℝ)^a := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 ha
    refine ⟨C,hCg,hCb,hsub,?_⟩
    calc
      _ = vol K/(32*(n:ℝ)^a) := by ring
      _ ≤ vol K/(32*Real.sqrt (n:ℝ)) :=
        div_le_div_of_nonneg_left (vol_nonneg K) (by positivity)
          (mul_le_mul_of_nonneg_left hp (by norm_num))
      _ ≤ _ := hlo

end
end MelzakCylinder
