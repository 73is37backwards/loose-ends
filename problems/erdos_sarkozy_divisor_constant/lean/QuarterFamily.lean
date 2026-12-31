module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationCore
public import problems.erdos_sarkozy_divisor_constant.lean.TiltedMass
public import problems.erdos_sarkozy_divisor_constant.lean.WeightUpper
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical
set_option autoImplicit false

noncomputable def quarterScore (n:ℕ) (U:Finset ℕ) : ℝ := ∑ p∈U,(ell n-ell p)
noncomputable def quarterTilt (M:ℝ) (n p:ℕ) : ℝ := exp (-(ell n-ell p)/M)

def quarterGood (n:ℕ) (M η:ℝ) (U:Finset ℕ) : Prop :=
  primeProduct U≤n ∧ (1-η)*M^2≤quarterScore n U ∧ quarterScore n U≤(1+η)*M^2

noncomputable def quarterFamily (n:ℕ) (P:Finset ℕ) (M η:ℝ) : Finset ℕ :=
  (P.powerset.filter (quarterGood n M η)).image primeProduct

theorem quarter_family_subset {n:ℕ} {P:Finset ℕ} {M η:ℝ}
    (hP:∀p∈P,Nat.Prime p) : quarterFamily n P M η⊆Icc 1 n := by
  intro a ha
  obtain ⟨U,hU,rfl⟩:=mem_image.mp ha
  have hsub := mem_powerset.mp (mem_filter.mp hU).1
  have hgood := (mem_filter.mp hU).2
  exact mem_Icc.mpr ⟨primeProduct_pos (fun p hp=>hP p (hsub hp)),hgood.1⟩

theorem quarter_family_squarefree {n:ℕ} {P:Finset ℕ} {M η:ℝ}
    (hP:∀p∈P,Nat.Prime p) {a:ℕ} (ha:a∈quarterFamily n P M η) :
    Squarefree a := by
  obtain ⟨U,hU,rfl⟩:=mem_image.mp ha
  exact primeProduct_squarefree (fun p hp=>hP p ((mem_powerset.mp (mem_filter.mp hU).1) hp))

theorem quarter_family_factors {n:ℕ} {P:Finset ℕ} {M η:ℝ}
    (hP:∀p∈P,Nat.Prime p) {a:ℕ} (ha:a∈quarterFamily n P M η) :
    a.primeFactors⊆P ∧ quarterGood n M η a.primeFactors := by
  obtain ⟨U,hU,rfl⟩:=mem_image.mp ha
  have hsub := mem_powerset.mp (mem_filter.mp hU).1
  rw [primeProduct_factors (fun p hp=>hP p (hsub hp))]
  exact ⟨hsub,(mem_filter.mp hU).2⟩

theorem quarter_log_tilt_sum (n:ℕ) (M:ℝ) (U:Finset ℕ) :
    ∑ p∈U,log (quarterTilt M n p) = -(quarterScore n U)/M := by
  unfold quarterTilt quarterScore
  simp only [Real.log_exp,neg_div,←sum_div,sum_neg_distrib]

/-- The good family has reciprocal mass between the tilted normalizer
times the minimum and maximum reciprocal adjustments. -/
theorem quarter_harmonic_sandwich {n:ℕ} (P:Finset ℕ) {M η:ℝ}
    (hP:∀p∈P,Nat.Prime p) (hM:0<M)
    (hMass:(1/2:ℝ)≤eventMass P (profileTilted (quarterTilt M n)) (quarterGood n M η)) :
    log (normalizer P (quarterTilt M n))+(1-η)*M-log 2≤log (H (quarterFamily n P M η:Set ℕ) n) ∧
    log (H (quarterFamily n P M η:Set ℕ) n)≤log (normalizer P (quarterTilt M n))+(1+η)*M := by
  classical
  let r := quarterTilt M n
  let G := quarterGood n M η
  let S := P.powerset.filter G
  let A : Set ℕ := quarterFamily n P M η
  let Z := normalizer P r
  have hr : ∀p∈P,0<r p := fun p hp=>exp_pos _
  have hZ : 0<Z := normalizer_pos (fun p hp=>(hP p hp).pos) hr
  have hG : ∀U⊆P,G U→primeProduct U≤n ∧ primeProduct U∈A ∧ ∑p∈U,log (r p)≤ -(1-η)*M := by
    intro U hU h
    refine ⟨h.1,mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hU,h⟩,rfl⟩,?_⟩
    rw [quarter_log_tilt_sum]
    apply (div_le_iff₀ hM).mpr
    nlinarith [h.2.1]
  have hlo := tilted_harmonic_lower A P r G hP hr hG hMass
  refine ⟨by linarith,?_⟩
  have hS : ∀U∈S,U⊆P := fun U hU=>mem_powerset.mp (mem_filter.mp hU).1
  have hPr : ∀U∈S,∀p∈U,Nat.Prime p := fun U hU p hp=>hP p (hS U hU hp)
  have hInj : Set.InjOn primeProduct (S:Set (Finset ℕ)) := by
    intro U hU V hV he
    have H := congrArg Nat.primeFactors he
    rw [primeProduct_factors (hPr U hU),primeProduct_factors (hPr V hV)] at H
    exact H
  have hEq : H A n=∑U∈S,(1:ℝ)/(primeProduct U) := by
    unfold H
    calc
      _=∑ a∈S.image primeProduct,(1:ℝ)/a := by
        apply sum_congr _ (fun _ _=>rfl)
        ext k
        simp only [mem_filter]
        constructor
        · intro h
          exact h.2
        · intro h
          exact ⟨quarter_family_subset hP h,h⟩
      _=_ := sum_image hInj
  have hExp : ∀U∈S,∏ p∈U,r p≥exp (-(1+η)*M) := by
    intro U hU
    have h := (mem_filter.mp hU).2
    have J : -(1+η)*M≤∑p∈U,log (r p) := by
      rw [quarter_log_tilt_sum]
      apply (le_div_iff₀ hM).mpr
      nlinarith [h.2.2]
    have K := Real.exp_le_exp.mpr J
    rw [←Real.log_prod (fun p hp=>(hr p (hS U hU hp)).ne'),Real.exp_log (prod_pos (fun p hp=>hr p (hS U hU hp)))] at K
    exact K
  have hmassle : eventMass P (profileTilted r) G≤1 := by
    change (∑U∈S,mass P U (profileTilted r))≤1
    rw [←mass_total P (profileTilted r)]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro U hU _
    exact mass_nonneg (mem_powerset.mp hU) (profileTilted_bounds (fun p hp=>(hP p hp).pos) hr)
  have hHbound : exp (-(1+η)*M)*H A n≤Z := by
    rw [hEq,mul_sum]
    calc
      _≤∑U∈S,(∏p∈U,r p)/(primeProduct U:ℝ) := by
        apply sum_le_sum
        intro U hU
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hExp U hU) (by positivity)
      _=∑U∈S,mass P U (profileTilted r)*Z := by
        apply sum_congr rfl
        intro U hU
        exact (mass_tilted_formula (hS U hU) (fun p hp=>(hP p hp).pos) hr).symm
      _=eventMass P (profileTilted r) G*Z := by rw [←sum_mul]; rfl
      _≤Z := by simpa using mul_le_mul_of_nonneg_right hmassle hZ.le
  have hH0 : 0<H A n := by
    -- use positive mass directly, not the sign of a logarithm
    obtain ⟨U,hU⟩ : S.Nonempty := by
      by_contra! h
      have hE : S=∅ := h
      change (1/2:ℝ)≤∑U∈S,mass P U (profileTilted r) at hMass
      rw [hE,sum_empty] at hMass
      norm_num at hMass
    have hterm : 0<(1:ℝ)/(primeProduct U) := by exact one_div_pos.mpr (by exact_mod_cast primeProduct_pos (hPr U hU))
    rw [hEq]
    exact hterm.trans_le (single_le_sum (f:=fun U=>(1:ℝ)/(primeProduct U)) (fun _ _=>by positivity) hU)
  have H := Real.log_le_log (by positivity : 0<exp (-(1+η)*M)*H A n) hHbound
  rw [Real.log_mul (exp_pos _).ne' hH0.ne',Real.log_exp] at H
  linarith

end ErdosSarkozySharp
