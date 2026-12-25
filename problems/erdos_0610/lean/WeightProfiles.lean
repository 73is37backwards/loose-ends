module

public import problems.erdos_0610.lean.Profiles
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V]

private theorem half_le_log_one_add {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : a / 2 ≤ Real.log (1 + a) := by
  have hp : 0 < 1 + a := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hh
  have h : (1+a)⁻¹ = 1 - a/(1+a) := by field_simp; ring
  rw [h] at hh
  have hdiv : a/2 ≤ a/(1+a) := div_le_div_of_nonneg_left ha hp (by linarith)
  linarith

theorem weighted_class_bound (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (hF : CliqueConstraint G R F) (D : ℝ) (hD : 0 < D) (f : V → ℝ)
    (hf : ∀ x, 0 < f x ∧ f x ≤ 1) (S P : Finset V) (hS : SafeLocal G R S) (M : ℕ)
    (hZ : (∑ A ∈ F, weight G D f A) ≤ (2:ℝ)^M) :
    (∑ x ∈ profileClass G R F S P, f x) ≤ 2*(M:ℝ) := by
  classical
  let T := profileClass G R F S P
  change (∑ x ∈ T, f x) ≤ 2*(M:ℝ)
  have hTF : T.powerset ⊆ F := profile_powerset_subset G R F hF S P hS
  have hprod : (∏ x ∈ T, (1+f x)) ≤ (2:ℝ)^M := by
    calc
      _ = ∑ A ∈ T.powerset, ∏ x ∈ A, f x := by
        simpa [add_comm] using Finset.prod_add f (fun _ => (1:ℝ)) T
      _ = ∑ A ∈ T.powerset, weight G D f A := by
        apply sum_congr rfl
        intro A hA
        rw [weight, profile_edgeCount_zero G R F S P hS A (mem_powerset.mp hA), pow_zero, mul_one]
      _ ≤ ∑ A ∈ F, weight G D f A :=
        sum_le_sum_of_subset_of_nonneg hTF (fun A _ _ => (weight_pos G D hD f (fun x => (hf x).1) A).le)
      _ ≤ _ := hZ
  have hp : 0 < ∏ x ∈ T, (1+f x) := prod_pos (fun x hx => by have := (hf x).1; positivity)
  have hlogprod := Real.log_le_log hp hprod
  rw [Real.log_pow] at hlogprod
  rw [Real.log_prod (fun x hx => by have := (hf x).1; positivity)] at hlogprod
  have hsmall : (∑ x ∈ T, f x / 2) ≤ ∑ x ∈ T, Real.log (1+f x) :=
    sum_le_sum (fun x hx => half_le_log_one_add (hf x).1.le (hf x).2)
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  rw [← Finset.sum_div] at hsmall
  have hM : 0 ≤ (M:ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog2 hM]

private theorem one_add_inv_pow_le_three (t : ℕ) {s : ℕ} (hs : s ≤ 2*t) :
    (1+1/((2*t+1:ℕ):ℝ))^s ≤ 3 := by
  let D : ℝ := ((2*t+1:ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : (s:ℝ) ≤ D := by dsimp [D]; exact_mod_cast (show s ≤ 2*t+1 by omega)
  have h1 : 1 + 1/D ≤ Real.exp (1/D) := by simpa [add_comm] using Real.add_one_le_exp (1/D)
  have h2 := pow_le_pow_left₀ (show 0 ≤ 1+1/D by positivity) h1 s
  rw [← Real.exp_nat_mul] at h2
  have h3 : (s:ℝ)*(1/D) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hD).mpr hD1
  exact h2.trans ((Real.exp_le_exp.mpr h3).trans Real.exp_one_lt_three.le)

def candidateWeight (G : SimpleGraph V) (D : ℝ) (f : V → ℝ) (S : Finset V) (x : V) : ℝ :=
   f x * (1/D)^(2*(neighbors G S x).card)

theorem weighted_candidate_bound (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (hF : CliqueConstraint G R F) (t M : ℕ) (f : V → ℝ)
    (hf : ∀ x, 0 < f x ∧ f x ≤ 1) (S : Finset V) (hS : SafeLocal G R S)
    (hs : S.card ≤ 2*t)
    (hZ : (∑ A ∈ F, weight G ((2*t+1:ℕ):ℝ) f A) ≤ (2:ℝ)^M) :
    (∑ x ∈ candidates G R F S, candidateWeight G ((2*t+1:ℕ):ℝ) f S x) ≤ 6*(M:ℝ) := by
  classical
  let D : ℝ := ((2*t+1:ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ 2*t+1 by omega)
  have hDinv : 1/D ≤ 1 := (div_le_one hD).mpr hD1
  change (∑ x ∈ candidates G R F S, candidateWeight G D f S x) ≤ _
  have hmap : ∀ x ∈ candidates G R F S, neighbors G S x ∈ S.powerset := by
    intro x hx
    exact mem_powerset.mpr (fun x hx => (mem_neighbors.mp hx).1)
  rw [← sum_fiberwise_of_maps_to hmap (candidateWeight G D f S)]
  calc
    _ = ∑ P ∈ S.powerset, (∑ x ∈ profileClass G R F S P, candidateWeight G D f S x) := rfl
    _ ≤ ∑ P ∈ S.powerset, (2*(M:ℝ))*(1/D)^P.card := by
      apply sum_le_sum
      intro P hP
      calc
        _ = ∑ x ∈ profileClass G R F S P, f x * (1/D)^(2*P.card) := by
          apply sum_congr rfl
          intro x hx
          simp [candidateWeight,(mem_profileClass.mp hx).2]
        _ = (∑ x ∈ profileClass G R F S P, f x) * (1/D)^(2*P.card) := by rw [sum_mul]
        _ ≤ (2*(M:ℝ))*(1/D)^(2*P.card) := mul_le_mul_of_nonneg_right
            (weighted_class_bound G R F hF D hD f hf S P hS M hZ) (by positivity)
        _ ≤ (2*(M:ℝ))*(1/D)^P.card := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) hDinv (by omega)) (by positivity)
    _ = (2*(M:ℝ))*(1+1/D)^S.card := by
      rw [← mul_sum]
      congr 1
      simpa [add_comm, prod_const] using (Finset.prod_add (fun _ : V => (1/D)) (fun _ => (1:ℝ)) S).symm
    _ ≤ 6*(M:ℝ) := by
      have hh := one_add_inv_pow_le_three t hs
      change (1+1/D)^S.card ≤ 3 at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(M:ℝ) by positivity)]

end Clique610
