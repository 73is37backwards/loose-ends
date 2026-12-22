module

public import problems.erdos_hall_separable_density.lean.Blocks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators
open Finset
namespace Occupancy
noncomputable section
open ErdosHall

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype ι] [DecidableEq ι]

/-- Selection model: the expectation of a product of one-coordinate factors
factorizes with the stated Bernoulli means. -/
def ProductLaw (B : Ω→ι→Bool) (q : ι→ℝ) : Prop :=
  ∀ f : ι→ℝ, expect (fun ω=>∏ i, if B ω i then f i else 1)
    = ∏ i,(1+q i*(f i-1))

def topCount (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (z : ℝ) : ℕ :=
  (univ.filter (fun i=>z<ell i ∧ B ω i=true)).card

def sqLocal (x : ℝ) : ℝ := ((1+2*Real.cos x)/3)^2

def sqChar (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (θ : ℝ) : ℝ :=
  ∏ i, if B ω i then sqLocal (θ*ell i) else 1

def weightLocal (x : ℝ) : ℝ := (1+2*Real.cos x)^2/3

def tailWeight (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (z θ : ℝ) : ℝ :=
  ∏ i, if z<ell i ∧ B ω i=true then weightLocal (θ*ell i) else 1

theorem sqLocal_nonneg (x : ℝ) : 0≤sqLocal x := by unfold sqLocal; positivity

theorem sqLocal_le_one (x : ℝ) : sqLocal x≤1 := by
  unfold sqLocal
  have h1 := Real.neg_one_le_cos x
  have h2 := Real.cos_le_one x
  have h3 : -1≤(1+2*Real.cos x)/3 := by linarith
  have h4 : (1+2*Real.cos x)/3≤1 := by linarith
  nlinarith [mul_nonneg (by linarith : 0≤1-(1+2*Real.cos x)/3)
    (by linarith : 0≤1+(1+2*Real.cos x)/3)]

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem sqChar_nonneg (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (θ : ℝ) :
    0≤sqChar B ell ω θ := by
  unfold sqChar
  apply prod_nonneg
  intro i _
  split
  · exact sqLocal_nonneg _
  · norm_num

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem sqChar_le_one (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (θ : ℝ) :
    sqChar B ell ω θ≤1 := by
  unfold sqChar
  exact prod_le_one₀ (fun i _=>by split;exact sqLocal_nonneg _;norm_num)
    (fun i _=>by split;exact sqLocal_le_one _;norm_num)

theorem weightLocal_nonneg (x : ℝ) : 0≤weightLocal x := by unfold weightLocal; positivity

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem tailWeight_nonneg (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (z θ : ℝ) :
    0≤tailWeight B ell ω z θ := by
  unfold tailWeight
  exact prod_nonneg (fun i _=>by split;exact weightLocal_nonneg _;norm_num)

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem sqChar_tail (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (z θ : ℝ) :
    sqChar B ell ω θ ≤ (1/3:ℝ)^(topCount B ell ω z)*tailWeight B ell ω z θ := by
  unfold sqChar
  calc
    _ ≤ ∏ i, if z<ell i ∧ B ω i=true then sqLocal (θ*ell i) else 1 := by
      apply prod_le_prod₀
      · intro i _
        split
        · exact sqLocal_nonneg _
        · norm_num
      · intro i _
        by_cases hz : z<ell i <;> by_cases hb:B ω i=true
        · simp_all
        · simp_all
        · simpa [hz,hb] using sqLocal_le_one (θ*ell i)
        · simp_all
    _ = (∏ i, if z<ell i ∧ B ω i=true then (1/3:ℝ) else 1) * tailWeight B ell ω z θ := by
      rw [tailWeight,←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : z<ell i ∧ B ω i=true
      · simp [h,sqLocal,weightLocal]
        ring
      · simp [h]
    _ = _ := by
      rw [←prod_filter]
      simp [topCount]

theorem weightLocal_expansion (x : ℝ) :
    weightLocal x-1=(4/3:ℝ)*Real.cos x+(2/3:ℝ)*Real.cos (2*x) := by
  rw [weightLocal,Real.cos_two_mul]
  ring

def cosineSum (q ell : ι→ℝ) (z θ : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i=>z<ell i), q i*Real.cos (θ*ell i)

omit [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem tailWeight_expect_le (B : Ω→ι→Bool) (q ell : ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀ i,0≤q i) (hq1:∀i,q i≤1)
    (z θ C : ℝ) (hcos1:cosineSum q ell z θ≤C)
    (hcos2:cosineSum q ell z (2*θ)≤C) :
    expect (fun ω=>tailWeight B ell ω z θ)≤Real.exp (2*C) := by
  let f (i:ι) := if z<ell i then weightLocal (θ*ell i) else 1
  have he : (fun ω=>tailWeight B ell ω z θ) =
      fun ω=>∏ i, if B ω i then f i else 1 := by
    funext ω
    unfold tailWeight
    apply prod_congr rfl
    intro i _
    by_cases hz:z<ell i <;> by_cases hb:B ω i=true <;> simp [f,hz,hb]
  rw [he,hprod f]
  let g (i:ι) := q i*(f i-1)
  have hn : ∀i,0≤1+g i := by
    intro i
    have hf : 0≤f i := by unfold f; split;exact weightLocal_nonneg _;norm_num
    have hp := mul_nonneg (hq0 i) hf
    dsimp [g]
    nlinarith [hq1 i]
  calc
    _ ≤ ∏ i, Real.exp (g i) := by
      apply prod_le_prod₀ (fun i _=>hn i)
      intro i _
      linarith [Real.add_one_le_exp (g i)]
    _ = Real.exp (∑ i,g i) := by rw [Real.exp_sum]
    _ ≤ Real.exp (2*C) := by
      apply Real.exp_le_exp.mpr
      have hg : (∑ i,g i)=(4/3:ℝ)*cosineSum q ell z θ+(2/3:ℝ)*cosineSum q ell z (2*θ) := by
        unfold cosineSum
        rw [mul_sum,mul_sum,←sum_add_distrib,Finset.sum_filter]
        apply sum_congr rfl
        intro i _
        dsimp [g,f]
        split
        · rw [weightLocal_expansion]
          have harg : 2*(θ*ell i)=2*θ*ell i := by ring
          rw [harg]
          ring
        · ring
      rw [hg]
      linarith

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem topCount_mono_cut (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) {z z' : ℝ}
    (h : z≤z') : topCount B ell ω z'≤topCount B ell ω z := by
  unfold topCount
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  exact ⟨h.trans_lt hi.1,hi.2⟩

theorem one_third_pow_eq (n : ℕ) :
    (1/3:ℝ)^n=Real.exp (-(n:ℝ)*Real.log 3) := by
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3)]
  simp [one_div]

omit [DecidableEq ι] in
theorem masked_char_expect (B:Ω→ι→Bool) (q ell:ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀i,0≤q i) (hq1:∀i,q i≤1)
    (E:Finset Ω) (z θ t α C₀ C : ℝ) (hθ:0<θ) (ht:0<t)
    (_hα:0≤α)
    (hc1:cosineSum q ell z θ≤C) (hc2:cosineSum q ell z (2*θ)≤C)
    (hcount:∀ω∈E,α*(Real.log (θ*t)-C₀)≤(topCount B ell ω z:ℝ)) :
    expect (fun ω=>ind E ω*sqChar B ell ω θ) ≤
      Real.exp (α*Real.log 3*C₀+2*C)*(θ*t)^(-(α*Real.log 3)) := by
  let K := Real.exp (-(α*(Real.log (θ*t)-C₀))*Real.log 3)
  have hK : 0≤K := Real.exp_nonneg _
  have hp : expect (fun ω=>ind E ω*sqChar B ell ω θ) ≤
      expect (fun ω=>K*tailWeight B ell ω z θ) := by
    apply expect_mono
    intro ω
    by_cases hω : ω∈E
    · simp [ind,hω]
      have hpow : (1/3:ℝ)^topCount B ell ω z≤K := by
        rw [one_third_pow_eq]
        apply Real.exp_le_exp.mpr
        have hlog : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right (hcount ω hω) hlog]
      exact (sqChar_tail B ell ω z θ).trans
        (mul_le_mul_of_nonneg_right hpow (tailWeight_nonneg B ell ω z θ))
    · simp [ind,hω]
      exact mul_nonneg hK (tailWeight_nonneg B ell ω z θ)
  refine hp.trans ?_
  rw [ErdosHall.expect_mul]
  have htail := tailWeight_expect_le B q ell hprod hq0 hq1 z θ C hc1 hc2
  refine (mul_le_mul_of_nonneg_left htail hK).trans_eq ?_
  have hpos := mul_pos hθ ht
  rw [Real.rpow_def_of_pos hpos,←Real.exp_add]
  rw [←Real.exp_add]
  congr 1
  ring

#print axioms masked_char_expect
#print axioms sqChar_tail

end
end Occupancy

