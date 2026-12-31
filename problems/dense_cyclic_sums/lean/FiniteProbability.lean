module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

/-- A probability law on a finite sample space, written as real weights. -/
structure FinLaw (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω, prob ω = 1

namespace FinLaw

variable {Ω : Type*} [Fintype Ω]

def expect (P : FinLaw Ω) (f : Ω → ℝ) : ℝ := ∑ ω, P.prob ω * f ω

def variance (P : FinLaw Ω) (f : Ω → ℝ) : ℝ :=
  P.expect (fun ω => (f ω - P.expect f) ^ 2)

def covariance (P : FinLaw Ω) (f g : Ω → ℝ) : ℝ :=
  P.expect (fun ω => (f ω - P.expect f) * (g ω - P.expect g))

@[simp] theorem expect_const (P : FinLaw Ω) (c : ℝ) : P.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, P.sum_one]

theorem expect_nonneg (P : FinLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ P.expect f := Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (hf ω)

theorem expect_mono (P : FinLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    P.expect f ≤ P.expect g := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

theorem expect_add (P : FinLaw Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (P : FinLaw Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_const (P : FinLaw Ω) (f : Ω → ℝ) (c : ℝ) :
    P.expect (fun ω => f ω * c) = P.expect f * c := by
  rw [expect, expect, Finset.sum_mul]
  apply sum_congr rfl; intro ω _; ring

theorem expect_const_mul (P : FinLaw Ω) (c : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  simpa only [mul_comm] using P.expect_mul_const f c

theorem expect_sum {ι : Type*} (P : FinLaw Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem covariance_eq (P : FinLaw Ω) (f g : Ω → ℝ) :
    P.covariance f g = P.expect (fun ω => f ω * g ω) - P.expect f * P.expect g := by
  unfold covariance
  have h : (fun ω => (f ω - P.expect f) * (g ω - P.expect g)) =
      (fun ω => f ω * g ω - f ω * P.expect g - P.expect f * g ω + P.expect f * P.expect g) := by
    funext ω; ring
  rw [h, expect_add, expect_sub, expect_sub, expect_mul_const, expect_const_mul, expect_const]
  ring

theorem variance_eq (P : FinLaw Ω) (f : Ω → ℝ) :
    P.variance f = P.expect (fun ω => f ω ^ 2) - (P.expect f)^2 := by
  simpa only [variance, covariance, pow_two] using P.covariance_eq f f

theorem variance_nonneg (P : FinLaw Ω) (f : Ω → ℝ) : 0 ≤ P.variance f :=
  P.expect_nonneg fun _ω => sq_nonneg _

theorem variance_le (P : FinLaw Ω) {f : Ω → ℝ} {a : ℝ}
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ a) :
    P.variance f ≤ a * P.expect f := by
  rw [P.variance_eq]
  have h := P.expect_mono (f := fun ω => f ω ^ 2) (g := fun ω => a * f ω)
    (fun ω => by simpa only [pow_two] using mul_le_mul_of_nonneg_right (h1 ω) (h0 ω))
  rw [expect_const_mul] at h
  nlinarith [sq_nonneg (P.expect f)]

theorem covariance_le (P : FinLaw Ω) {f g : Ω → ℝ} {a b : ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hfa : ∀ ω, f ω ≤ a)
    (hg0 : ∀ ω, 0 ≤ g ω) (hgb : ∀ ω, g ω ≤ b)
    (ha : 0 ≤ a) : P.covariance f g ≤ a*b := by
  rw [P.covariance_eq]
  have h := P.expect_mono (f := fun ω => f ω * g ω) (g := fun _ => a*b)
    (fun ω => mul_le_mul (hfa ω) (hgb ω) (hg0 ω) ha)
  rw [expect_const] at h
  have hn := mul_nonneg (P.expect_nonneg hf0) (P.expect_nonneg hg0)
  linarith

theorem covariance_sum {ι κ : Type*} (P : FinLaw Ω) (s : Finset ι) (t : Finset κ)
    (f : ι → Ω → ℝ) (g : κ → Ω → ℝ) :
    P.covariance (fun ω => ∑ i ∈ s, f i ω) (fun ω => ∑ j ∈ t, g j ω) =
      ∑ i ∈ s, ∑ j ∈ t, P.covariance (f i) (g j) := by
  simp only [covariance_eq, expect_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem variance_sum {ι : Type*} (P : FinLaw Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    P.variance (fun ω => ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, ∑ j ∈ s, P.covariance (f i) (f j) := by
  simpa only [variance, covariance, pow_two] using P.covariance_sum s s f f

/-- Variance is additive for any finite family of pairwise uncorrelated functions. -/
theorem variance_sum_of_uncorrelated {ι : Type*} [DecidableEq ι] (P : FinLaw Ω)
    (s : Finset ι) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.covariance (f i) (f j)=0) :
    P.variance (fun ω => ∑ i ∈ s, f i ω)=∑ i ∈ s, P.variance (f i) := by
  rw [P.variance_sum]
  apply sum_congr rfl
  intro i hi
  calc
    _ = ∑ j ∈ s, if i=j then P.variance (f i) else 0 := by
      apply sum_congr rfl
      intro j hj
      split
      · rename_i he
        subst j
        simp [covariance, variance, pow_two]
      · rename_i he
        exact h i hi j hj he
    _ = _ := by simp [hi]

/-- Independent-coordinate or uncorrelated bounded nonnegative summands have
variance at most their common range bound times their total expected value. -/
theorem variance_sum_le_of_uncorrelated {ι : Type*} [DecidableEq ι] (P : FinLaw Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.covariance (f i) (f j)=0)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) (h1 : ∀ i ∈ s, ∀ ω, f i ω ≤ a) :
    P.variance (fun ω => ∑ i ∈ s, f i ω)≤ a * P.expect (fun ω => ∑ i ∈ s, f i ω) := by
  rw [P.variance_sum_of_uncorrelated s f h, P.expect_sum, Finset.mul_sum]
  exact sum_le_sum fun i hi => P.variance_le (h0 i hi) (h1 i hi)

/-- A covariance dependency neighborhood of uniform cardinality `d` bounds
variance even when the remaining summands need not be jointly independent. -/
theorem variance_sum_le_sparse_covariance {ι : Type*} [DecidableEq ι] (P : FinLaw Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (D : ι → Finset ι) (d : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hD : ∀ i ∈ s, (D i).card≤d)
    (h0 : ∀ i ∈ s, ∀ j ∈ s, j ∉ D i → P.covariance (f i) (f j)=0)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, j ∈ D i → P.covariance (f i) (f j)≤b) :
    P.variance (fun ω => ∑ i ∈ s, f i ω)≤ (s.card:ℝ)*(d:ℝ)*b := by
  rw [P.variance_sum]
  have hrow : ∀ i ∈ s, (∑ j ∈ s, P.covariance (f i) (f j))≤(d:ℝ)*b := by
    intro i hi
    calc
      _ ≤ ∑ j ∈ s, if j ∈ D i then b else 0 := by
        apply sum_le_sum
        intro j hj
        split
        · rename_i hmem
          exact h1 i hi j hj hmem
        · rename_i hnot
          exact le_of_eq (h0 i hi j hj hnot)
      _ = ((s.filter (fun j => j ∈ D i)).card:ℝ)*b := by rw [← sum_filter]; simp
      _ ≤ (d:ℝ)*b := by
        apply mul_le_mul_of_nonneg_right _ hb
        exact_mod_cast (Finset.card_le_card (show s.filter (fun j => j ∈ D i) ⊆ D i from fun j hj => (mem_filter.mp hj).2)).trans (hD i hi)
  calc
    _ ≤ ∑ _i ∈ s, (d:ℝ)*b := sum_le_sum hrow
    _ = _ := by simp [mul_assoc]

theorem expect_overrun_le_sqrt (P : FinLaw Ω) (f : Ω → ℝ) (t : ℝ)
    (h : P.expect f ≤ t) :
    P.expect (fun ω => max (f ω - t) 0) ≤ Real.sqrt (P.variance f) := by
  let g : Ω → ℝ := fun ω => |f ω - P.expect f|
  have hg : 0 ≤ P.expect g := P.expect_nonneg fun ω => abs_nonneg _
  have hv := P.variance_nonneg g
  rw [P.variance_eq] at hv
  have he : P.expect (fun ω => g ω ^ 2) = P.variance f := by
    simp [g, variance, sq_abs]
  rw [he] at hv
  have hsq := Real.sq_sqrt (P.variance_nonneg f)
  have hroot := Real.sqrt_nonneg (P.variance f)
  have hEg : P.expect g ≤ Real.sqrt (P.variance f) := by
    nlinarith
  apply le_trans (P.expect_mono (g := g) (fun ω => ?_)) hEg
  exact max_le (le_trans (sub_le_sub_left h _) (le_abs_self _)) (abs_nonneg _)

section Product

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq C]

/-- Independent samples with one (possibly different) law for each coordinate. -/
def productLaw (L : C → FinLaw A) : FinLaw (C → A) where
  prob ω := ∏ c, (L c).prob (ω c)
  nonneg ω := prod_nonneg fun c _ => (L c).nonneg (ω c)
  sum_one := by rw [← Fintype.prod_sum]; simp only [(FinLaw.sum_one), prod_const_one]

/-- Depends only on the indicated coordinates, with no measurability assumptions needed. -/
def dependsOn (S : Finset C) (f : (C → A) → ℝ) : Prop :=
  ∀ ω ω', (∀ c ∈ S, ω c = ω' c) → f ω = f ω'


private def splice (S : Finset C) (ω ω' : C → A) : C → A :=
  fun c => if c ∈ S then ω' c else ω c

private def swapEquiv (S : Finset C) : ((C → A) × (C → A)) ≃ ((C → A) × (C → A)) where
  toFun p := (splice S p.1 p.2, splice S p.2 p.1)
  invFun p := (splice S p.1 p.2, splice S p.2 p.1)
  left_inv p := by ext c <;> simp [splice] <;> split <;> simp_all
  right_inv p := by ext c <;> simp [splice] <;> split <;> simp_all

private theorem weight_swap (L : C → FinLaw A) (S : Finset C) (ω ω' : C → A) :
    (productLaw L).prob (splice S ω ω') * (productLaw L).prob (splice S ω' ω) =
      (productLaw L).prob ω * (productLaw L).prob ω' := by
  simp only [productLaw, ← prod_mul_distrib]
  apply prod_congr rfl
  intro c _
  by_cases hc : c ∈ S <;> simp [splice, hc, mul_comm]

/-- Coordinate-disjoint functions have factorized expectation. -/
theorem expect_mul_of_disjoint (L : C → FinLaw A) {S T : Finset C}
    {f g : (C → A) → ℝ} (hf : dependsOn S f) (hg : dependsOn T g)
    (hd : Disjoint S T) :
    (productLaw L).expect (fun ω => f ω * g ω) =
      (productLaw L).expect f * (productLaw L).expect g := by
  let P := productLaw L
  let F : ((C → A) × (C → A)) → ℝ := fun p => P.prob p.1 * P.prob p.2 * (f p.1 * g p.2)
  have hswap : ∑ p, F (swapEquiv T p) = ∑ p, F p := Equiv.sum_comp _ _
  have hfirst : ∑ p, F p = P.expect f * P.expect g := by
    rw [Fintype.sum_prod_type, expect, expect, Finset.sum_mul]
    apply sum_congr rfl; intro ω _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro ω' _
    dsimp [F]; ring
  have hsecond : ∑ p, F (swapEquiv T p) = P.expect (fun ω => f ω * g ω) := by
    rw [Fintype.sum_prod_type, expect]
    apply sum_congr rfl
    intro ω _
    calc
      (∑ ω', F (swapEquiv T (ω, ω'))) = ∑ ω', P.prob ω * P.prob ω' * (f ω * g ω) := by
        apply sum_congr rfl; intro ω' _
        change P.prob (splice T ω ω') * P.prob (splice T ω' ω) *
          (f (splice T ω ω') * g (splice T ω' ω)) = _
        rw [show f (splice T ω ω') = f ω from hf _ _ (by
          intro c hc; simp [splice, Finset.disjoint_left.mp hd hc])]
        rw [show g (splice T ω' ω) = g ω from hg _ _ (by
          intro c hc; simp [splice, hc])]
        exact congrArg (fun w : ℝ => w * (f ω * g ω)) (weight_swap L T ω ω')
      _ = P.prob ω * (f ω * g ω) := by
        calc
          _ = ∑ ω', P.prob ω' * (P.prob ω * (f ω * g ω)) := by
            apply sum_congr rfl; intro ω' _; ring
          _ = _ := by rw [← sum_mul, P.sum_one, one_mul]
  exact hsecond.symm.trans (hswap.trans hfirst)

theorem covariance_of_disjoint (L : C → FinLaw A) {S T : Finset C}
    {f g : (C → A) → ℝ} (hf : dependsOn S f) (hg : dependsOn T g)
    (hd : Disjoint S T) : (productLaw L).covariance f g = 0 := by
  rw [covariance_eq, expect_mul_of_disjoint L hf hg hd, sub_self]

private def updateSwap (c : C) : ((C → A) × A) ≃ ((C → A) × A) where
  toFun p := (Function.update p.1 c p.2, p.1 c)
  invFun p := (Function.update p.1 c p.2, p.1 c)
  left_inv p := by
    apply Prod.ext
    · funext d; by_cases hd : d = c <;> simp_all
    · simp
  right_inv p := by
    apply Prod.ext
    · funext d; by_cases hd : d = c <;> simp_all
    · simp

private theorem weight_update_swap (L : C → FinLaw A) (c : C) (ω : C → A) (a : A) :
    (productLaw L).prob (Function.update ω c a) * (L c).prob (ω c) =
      (productLaw L).prob ω * (L c).prob a := by
  simp only [productLaw]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ (fun d => (L d).prob (ω d)) (Finset.mem_univ c)]
  simp only [Function.update_self]
  have hh : (∏ d ∈ (Finset.univ.erase c), (L d).prob (Function.update ω c a d)) =
      ∏ d ∈ (Finset.univ.erase c), (L d).prob (ω d) := by
    apply prod_congr rfl; intro d hd
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
  rw [hh]; ring

/-- Resampling one coordinate from its own law leaves the product expectation unchanged. -/
theorem expect_update_mix (L : C → FinLaw A) (c : C) (f : (C → A) → ℝ) :
    (L c).expect (fun a => (productLaw L).expect (fun ω => f (Function.update ω c a))) =
      (productLaw L).expect f := by
  let P := productLaw L
  let F : ((C → A) × A) → ℝ := fun p => P.prob p.1 * (L c).prob p.2 * f p.1
  have hswap : ∑ p, F (updateSwap c p) = ∑ p, F p := Equiv.sum_comp _ _
  have hfirst : ∑ p, F p = P.expect f := by
    rw [Fintype.sum_prod_type, expect]
    apply sum_congr rfl; intro ω _
    calc
      _ = ∑ a, (L c).prob a * (P.prob ω * f ω) := by
        apply sum_congr rfl; intro a _; dsimp [F]; ring
      _ = _ := by rw [← sum_mul, (L c).sum_one, one_mul]
  have hsecond : ∑ p, F (updateSwap c p) =
      (L c).expect (fun a => P.expect (fun ω => f (Function.update ω c a))) := by
    rw [Fintype.sum_prod_type, expect, Finset.sum_comm]
    apply sum_congr rfl; intro a _
    rw [expect, Finset.mul_sum]
    apply sum_congr rfl; intro ω _
    change P.prob (Function.update ω c a) * (L c).prob (ω c) *
      f (Function.update ω c a) = _
    rw [show P.prob (Function.update ω c a) * (L c).prob (ω c) =
      P.prob ω * (L c).prob a from weight_update_swap L c ω a]
    ring
  exact hsecond.symm.trans (hswap.trans hfirst)

theorem expect_coordinate (L : C → FinLaw A) (c : C) (f : A → ℝ) :
    (productLaw L).expect (fun ω => f (ω c)) = (L c).expect f := by
  symm
  simpa only [Function.update_self, expect_const] using
    expect_update_mix L c (fun ω => f (ω c))

theorem expect_le_of_sections (L : C → FinLaw A) (c : C) (f : (C → A) → ℝ) (b : ℝ)
    (h : ∀ a, (productLaw L).expect (fun ω => f (Function.update ω c a)) ≤ b) :
    (productLaw L).expect f ≤ b := by
  rw [← expect_update_mix L c f]
  exact le_trans ((L c).expect_mono h) (le_of_eq ((L c).expect_const b))

end Product
end FinLaw
end DenseCyclicSums
