module
public import problems.erdos_0983.lean.growth.Hypergraph
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

/-- The familiar binomial bound, derived from one nonnegative exponential
series term. -/
theorem choose_le_exp_ratio_pow (n k : ℕ) (hk : 0<k) :
    (n.choose k:ℝ) ≤ (Real.exp 1*(n:ℝ)/k)^k := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have H := Real.pow_div_factorial_le_exp (k:ℝ) hk'.le k
  have he : Real.exp (k:ℝ)= (Real.exp 1)^k := by rw [← Real.exp_nat_mul]; simp
  rw [he] at H
  calc
    (n.choose k:ℝ) ≤ (n:ℝ)^k/(k.factorial:ℝ) := Nat.choose_le_pow_div _ _
    _ = ((n:ℝ)/k)^k*((k:ℝ)^k/(k.factorial:ℝ)) := by rw [div_pow]; field_simp
    _ ≤ ((n:ℝ)/k)^k*(Real.exp 1)^k := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- A simpler sufficient numerical bound for the uniform-subset union bound. -/
theorem hypergraph_bound_of_small {M N T d r : ℕ} (hN:0<N) (hd:2≤d)
    (hB : (Real.exp 1)^2 * T * M * (r:ℝ)^(d-2) / ((d.factorial:ℝ)*N) ≤ 1/2) :
    (∑ u∈Finset.range (r+1), (M.choose u:ℝ)*(T.choose (u+1):ℝ)*
      ((u.choose d:ℝ)/N)^(u+1)) < 1 := by
  let e := Real.exp 1
  have he : 0<e := Real.exp_pos _
  have he1 : 1≤e := by simp [e]
  let C : ℝ := d.factorial*N
  have hC : 0<C := by dsimp [C]; positivity
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  let B := e^2*T*M*(r:ℝ)^(d-2)/C
  have hB' : B≤1/2 := hB
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hterm : ∀u∈Finset.range (r+1), (M.choose u:ℝ)*(T.choose (u+1):ℝ)*
      ((u.choose d:ℝ)/N)^(u+1) ≤ (1/2:ℝ)^(u+1) := by
    intro u hu
    by_cases hdu : d≤u
    · by_cases huM : u≤M
      · have hu0 : 0<u := by omega
        have hu' : (0:ℝ)<u := by exact_mod_cast hu0
        have hur : u≤r := by have H := Finset.mem_range.mp hu; omega
        have huM' : (u:ℝ)≤M := by exact_mod_cast huM
        have hK : 0≤(u.choose d:ℝ)/N := by positivity
        let X := e*T*(u:ℝ)^(d-1)/C
        let Y := e*M/u
        let Z := e^2*T*M*(u:ℝ)^(d-2)/C
        have hX0 : 0≤X := by dsimp [X]; positivity
        have hY0 : 0≤Y := by dsimp [Y]; positivity
        have hZ0 : 0≤Z := by dsimp [Z]; positivity
        have huPow : (u:ℝ)^d = (u:ℝ)^(d-1)*(u:ℝ) := by rw [← pow_succ,show d-1+1=d by omega]
        have huPow' : (u:ℝ)^(d-1) = (u:ℝ)^(d-2)*(u:ℝ) := by rw [←pow_succ,show d-2+1=d-1 by omega]
        have hK' : (u.choose d:ℝ)/N ≤ (u:ℝ)^d/C := by
          calc
            _ ≤ ((u:ℝ)^d/(d.factorial:ℝ))/N := div_le_div_of_nonneg_right (Nat.choose_le_pow_div _ _) hN'.le
            _ = _ := by dsimp [C]; ring
        have hCT : (T.choose (u+1):ℝ) ≤ (e*T/u)^(u+1) := by
          apply (choose_le_exp_ratio_pow T (u+1) (by omega)).trans
          apply pow_le_pow_left₀ (by positivity)
          dsimp [e]
          push_cast
          exact div_le_div_of_nonneg_left (by positivity) hu' (by linarith)
        have hTX : (T.choose (u+1):ℝ)*((u.choose d:ℝ)/N)^(u+1) ≤ X^(u+1) := by
          calc
            _ ≤ (e*T/u)^(u+1)*((u:ℝ)^d/C)^(u+1) :=
              mul_le_mul hCT (pow_le_pow_left₀ hK hK' _) (by positivity) (by positivity)
            _ = _ := by
              rw [← mul_pow]
              congr 1
              dsimp [X]
              rw [huPow]
              field_simp
        have hYX : Y*X=Z := by
          dsimp [Y,X,Z]
          rw [huPow']
          field_simp
        have hXZ : X≤Z := by
          dsimp [X,Z]
          rw [huPow']
          apply div_le_div_of_nonneg_right _ hC.le
          calc
            _ = (e*T*(u:ℝ)^(d-2))*u := by ring
            _ ≤ (e*T*(u:ℝ)^(d-2))*(e*M) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact huM'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr he1) (show (0:ℝ)≤M by positivity)])
            _ = _ := by ring
        have hZB : Z≤B := by
          dsimp [Z,B]
          apply div_le_div_of_nonneg_right _ hC.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hur) _
        calc
          _ = (M.choose u:ℝ)*((T.choose (u+1):ℝ)*((u.choose d:ℝ)/N)^(u+1)) := by ring
          _ ≤ Y^u*X^(u+1) := mul_le_mul (choose_le_exp_ratio_pow M u hu0) hTX (by positivity) (by positivity)
          _ = Z^u*X := by rw [pow_succ,←mul_assoc,←mul_pow,hYX]
          _ ≤ B^u*B := mul_le_mul (pow_le_pow_left₀ hZ0 hZB _) (hXZ.trans hZB) hX0 (by positivity)
          _ ≤ (1/2:ℝ)^u*(1/2:ℝ) := mul_le_mul (pow_le_pow_left₀ hB0 hB' _) hB' hB0 (by positivity)
          _ = _ := (pow_succ _ _).symm
      · rw [Nat.choose_eq_zero_of_lt (by omega : M<u),Nat.cast_zero,zero_mul,zero_mul]
        positivity
    · rw [Nat.choose_eq_zero_of_lt (by omega : u<d),Nat.cast_zero,zero_div,zero_pow (by omega : u+1≠0),mul_zero]
      positivity
  have hs : ∀ n : ℕ, (∑ u∈Finset.range n,(1/2:ℝ)^(u+1))=1-(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [hs]
  have H : 0<(1/2:ℝ)^(r+1) := by positivity
  linarith

end Erdos983Intermediate.Growth
