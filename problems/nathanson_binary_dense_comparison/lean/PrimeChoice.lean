module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

namespace DenseBinary
open Filter
open scoped Topology
noncomputable section

theorem exists_large_prime_trial (D : ℕ) :
    ∃ q k : ℕ,q.Prime ∧ D<q ∧ 5+36*k<q ∧ (2*(q:ℝ))*(63/64)^k<1 := by
  have H := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=63/64) (by norm_num)
  have ht : Tendsto (fun k : ℕ => (k:ℝ)*(63/64)^k) atTop (𝓝 0) := by
    simpa using H.tendsto_atTop_zero
  have ht' : Tendsto (fun k : ℕ => 288*((k:ℝ)*(63/64)^k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht
  have hsmall : ∀ᶠ k : ℕ in atTop, 288*((k:ℝ)*(63/64)^k)<1 :=
    ht'.eventually_lt_const (by norm_num)
  obtain ⟨k,hk,hks⟩ := ((eventually_ge_atTop (max D 1)).and hsmall).exists
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (72*k) (by omega)
  refine ⟨q,k,hq,by omega,by omega,?_⟩
  have hhi' : (q:ℝ)≤144*(k:ℝ) := by exact_mod_cast (show q≤144*k by omega)
  calc
    _ ≤ 288*((k:ℝ)*(63/64)^k) := by
      have hh : (2*(q:ℝ))≤288*(k:ℝ) := by linarith
      calc
        _ ≤ (288*(k:ℝ))*(63/64)^k := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by ring
    _ < 1 := hks

theorem cast_nat_ne_zero {q n : ℕ} [NeZero q] (hn : 0<n) (hq : n<q) :
    (n:ZMod q)≠0 := by
  intro h
  have H := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hq] at H
  omega

theorem cast_nat_ne_cast {q m n : ℕ} [NeZero q] (hm : m<q) (hn : n<q)
    (hne : m≠n) : (m:ZMod q)≠(n:ZMod q) := by
  intro h
  have H := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at H
  exact hne H

theorem ratios_distinct_of_same_sum (u v a b : ℕ) (_hu : 0<u) (hv : 0<v)
    (ha : 0<a) (hb : 0<b) (hUV : v≤u) (hAB : b≤a) (hS : u+v=a+b)
    (hne : u≠a) : u*b≠v*a ∧ u*a≠v*b := by
  constructor
  · intro h
    have H : u*(a+b)=a*(u+v) := by nlinarith
    rw [← hS] at H
    exact hne (mul_right_cancel₀ (by omega : u+v≠0) H)
  · intro h
    have h1 : u*a≥v*a := Nat.mul_le_mul_right _ hUV
    have h2 : v*a≥v*b := Nat.mul_le_mul_left _ hAB
    have h3 : u*a=v*a := by omega
    have h4 : v*a=v*b := by omega
    have huv : u=v := mul_right_cancel₀ (by omega : a≠0) h3
    have hab : a=b := mul_left_cancel₀ (by omega : v≠0) h4
    omega

#print axioms exists_large_prime_trial
#print axioms ratios_distinct_of_same_sum
end
end DenseBinary
