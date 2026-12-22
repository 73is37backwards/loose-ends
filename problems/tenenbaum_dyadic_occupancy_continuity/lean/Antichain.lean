module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic

@[expose] public section
open Finset
namespace Occupancy
noncomputable section

/-- At a positive level, a function strictly decreasing upon proper inclusion
from a positive value has an antichain of Boolean patterns. -/
theorem level_antichain {I : Type*} [Fintype I] [DecidableEq I]
    (f:Finset I→ℝ) (z:ℝ) (hz:0<z)
    (hstrict:∀ A B:Finset I,A⊂B → 0<f A → f B<f A) :
    IsAntichain (·⊆·) ((univ.filter (fun A:Finset I=>f A=z)):Set (Finset I)) := by
  classical
  intro a ha b hb hne hab
  have ha' : f a=z := (mem_filter.mp ha).2
  have hb' : f b=z := (mem_filter.mp hb).2
  have H := hstrict a b (ssubset_of_subset_of_ne hab hne) (ha'.symm ▸ hz)
  rw [ha',hb'] at H
  exact lt_irrefl _ H

/-- Uniform fair Boolean patterns have the usual Sperner level-set bound. -/
theorem level_card_bound {I:Type*} [Fintype I] [DecidableEq I]
    (f:Finset I→ℝ) (z:ℝ) (hz:0<z)
    (hstrict:∀ A B:Finset I,A⊂B → 0<f A → f B<f A) :
    ((univ : Finset (Finset I)).filter (fun A=>f A=z)).card ≤
      (Fintype.card I).choose (Fintype.card I/2) :=
  (level_antichain f z hz hstrict).sperner

/-- The fair-bit maximum antichain fraction on an even number of bits. -/
def centralRate (n:ℕ) : ℝ := (n.centralBinom:ℝ)/(4:ℝ)^n

theorem centralRate_nonneg (n:ℕ) : 0≤centralRate n := by unfold centralRate;positivity

theorem centralRate_succ (n:ℕ) : centralRate (n+1) = centralRate n * ((2*(n:ℝ)+1)/(2*(n:ℝ)+2)) := by
  have H := Nat.succ_mul_centralBinom_succ n
  have H' : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ)=2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by exact_mod_cast H
  unfold centralRate
  rw [pow_succ]
  field_simp
  nlinarith

/-- A simple quantitative upper bound sufficient for convergence to zero. -/
theorem centralRate_square_bound (n:ℕ) : ((n:ℝ)+1)*(centralRate n)^2≤1 := by
  induction n with
  | zero => norm_num [centralRate,Nat.centralBinom]
  | succ n ih =>
    rw [centralRate_succ,Nat.cast_succ]
    have H : ((n:ℝ)+2)*((2*(n:ℝ)+1)/(2*(n:ℝ)+2))^2≤(n:ℝ)+1 := by
      have hp : (0:ℝ)<2*(n:ℝ)+2 := by positivity
      rw [div_pow,←mul_div_assoc]
      apply (div_le_iff₀ (pow_pos hp _)).2
      nlinarith
    have H' := mul_le_mul_of_nonneg_right H (sq_nonneg (centralRate n))
    exact (by nlinarith : ((n:ℝ)+1+1)*(centralRate n*((2*(n:ℝ)+1)/(2*(n:ℝ)+2)))^2≤((n:ℝ)+1)*(centralRate n)^2).trans ih

/-- On 2n freely activated fair bits the positive-level probability is at
most centralRate n, whose square times n+1 is at most one. -/
theorem even_level_prob_bound {I:Type*} [Fintype I] [DecidableEq I]
    (n:ℕ) (hI:Fintype.card I=2*n) (f:Finset I→ℝ) (z:ℝ) (hz:0<z)
    (hstrict:∀ A B:Finset I,A⊂B → 0<f A → f B<f A) :
    (((univ : Finset (Finset I)).filter (fun A=>f A=z)).card:ℝ)/2^(2*n)≤centralRate n := by
  have H := level_card_bound f z hz hstrict
  rw [hI,show 2*n/2=n by omega] at H
  unfold centralRate
  have He : (2:ℝ)^(2*n)=4^n := by rw [pow_mul];norm_num
  rw [He]
  exact div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)

/-- For every positive error choose a finite even number of activated bits
so that every positive-level antichain has smaller fair mass. -/
theorem centralRate_small (ε:ℝ) (hε:0<ε) : ∃ n:ℕ,∀ m≥n,centralRate m<ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε^2)
  refine ⟨n,?_⟩
  intro m hm
  have H := centralRate_square_bound m
  have hε2 : 0<ε^2 := sq_pos_of_pos hε
  have hn' := (div_lt_iff₀ hε2).1 hn
  have hm' : (n:ℝ)≤m := by exact_mod_cast hm
  by_contra! h
  have H1 := pow_le_pow_left₀ hε.le h 2
  have H2 := mul_le_mul_of_nonneg_left H1 (show 0≤(m:ℝ)+1 by positivity)
  have H3 := mul_le_mul_of_nonneg_right hm' hε2.le
  linarith

#print axioms level_card_bound
#print axioms centralRate_square_bound
#print axioms even_level_prob_bound
#print axioms centralRate_small
end
end Occupancy
