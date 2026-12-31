module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Rearrange the divisor sum as a finite sum over the quotients. -/
theorem weighted_divisor_reindex (N:ℕ) (f g:ℕ→ℝ) :
  (∑ n∈Icc 1 N, ∑ d∈n.divisors, f (n/d)*g d) =
  ∑ m∈Icc 1 N, ∑ d∈Icc 1 (N/m), f m*g d := by
  classical
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.1/a.2,a.2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨n,d⟩ := a
    rw [Finset.mem_sigma] at ha ⊢
    obtain ⟨hn,hd⟩ := ha
    have hn' := mem_Icc.mp hn
    change 1≤n ∧ n≤N at hn'
    have hdn := (Nat.mem_divisors.mp hd).1
    have hdpos : 0<d := by
      by_contra! h
      have hd0:d=0:=by omega
      subst d
      simp at hdn
      omega
    have hdle : d≤n := Nat.le_of_dvd (by omega) hdn
    have hm : 0<n/d := Nat.div_pos hdle hdpos
    change n/d∈Icc 1 N ∧ d∈Icc 1 (N/(n/d))
    refine ⟨mem_Icc.mpr ⟨by omega,(Nat.div_le_self _ _).trans hn'.2⟩,mem_Icc.mpr ⟨by omega,?_⟩⟩
    apply (Nat.le_div_iff_mul_le hm).mpr
    simpa [Nat.mul_comm d (n/d),Nat.div_mul_cancel hdn] using hn'.2
  · intro a ha b hb he
    obtain ⟨n,d⟩:=a
    obtain ⟨m,e⟩:=b
    simp only [Finset.mem_sigma] at ha hb
    have hd := (Nat.mem_divisors.mp ha.2).1
    have he' := (Nat.mem_divisors.mp hb.2).1
    have H := congrArg Sigma.fst he
    have J := congrArg (fun z : Sigma (fun _ : ℕ => ℕ)=>z.2) he
    simp at H J
    have hh:n=m:=by
      calc
        n = n/d*d := (Nat.div_mul_cancel hd).symm
        _ = m/e*e := by rw [H,J]
        _ = m := Nat.div_mul_cancel he'
    subst m; subst e; rfl
  · intro b hb
    obtain ⟨m,d⟩:=b
    rw [Finset.mem_sigma] at hb
    have hm := mem_Icc.mp hb.1
    have hd := mem_Icc.mp hb.2
    change 1≤m ∧ m≤N at hm
    change 1≤d ∧ d≤N/m at hd
    have hprod : m*d≤N := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0<m)).mp hd.2
    have hpos : 0<m*d := Nat.mul_pos (by omega) (by omega)
    have he : (⟨m*d,d⟩:Sigma (fun _ : ℕ=>ℕ)) ∈ (Icc 1 N).sigma Nat.divisors := by
      rw [Finset.mem_sigma]
      change m*d∈Icc 1 N ∧ d∈(m*d).divisors
      exact ⟨mem_Icc.mpr ⟨by omega,hprod⟩,Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,by omega⟩⟩
    refine ⟨⟨m*d,d⟩,he,?_⟩
    simp [Nat.mul_div_cancel _ (by omega : 0<d)]
  · intro a ha
    rfl

/-- A nonnegative divisor-monotone function has a universal Chebyshev bound
on its logarithmically weighted summatory function. -/
theorem divisor_monotone_logsum_le (f:ℕ→ℝ) (N:ℕ)
    (hf:∀ a,0≤f a) (hdiv:∀ {a b:ℕ},0<a→0<b→a∣b→f b≤f a) :
    (∑ n∈Icc 1 N,f n*log (n:ℝ)) ≤
      (log 4+4)*(N:ℝ)*(∑ m∈Icc 1 N,f m/(m:ℝ)) := by
  calc
    _ = ∑ n∈Icc 1 N,∑ d∈n.divisors,f n*ArithmeticFunction.vonMangoldt d := by
      apply sum_congr rfl
      intro n hn
      rw [←ArithmeticFunction.vonMangoldt_sum,mul_sum]
    _ ≤ ∑ n∈Icc 1 N,∑ d∈n.divisors,f (n/d)*ArithmeticFunction.vonMangoldt d := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro d hd
      have hn' := mem_Icc.mp hn
      have H := Nat.mem_divisors.mp hd
      have hnd := Nat.div_mul_cancel H.1
      have hdpos : 0<d := by
        by_contra! hc
        have hd0:d=0:=by omega
        subst d
        simp at H
      have hm:0<n/d := Nat.div_pos (Nat.le_of_dvd (by omega) H.1) hdpos
      have hdd:n/d∣n := ⟨d,hnd.symm⟩
      exact mul_le_mul_of_nonneg_right (hdiv hm (by omega) hdd) ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ m∈Icc 1 N,∑ d∈Icc 1 (N/m),f m*ArithmeticFunction.vonMangoldt d :=
      weighted_divisor_reindex N f ArithmeticFunction.vonMangoldt
    _ ≤ ∑ m∈Icc 1 N,(log 4+4)*(N:ℝ)*(f m/(m:ℝ)) := by
      apply sum_le_sum
      intro m hm
      have hm1 := (mem_Icc.mp hm).1
      have hmp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
      have hψ : (∑ d∈Icc 1 (N/m),ArithmeticFunction.vonMangoldt d) ≤ (log 4+4)*((N/m:ℕ):ℝ) := by
        have H := Chebyshev.psi_le_const_mul_self (x:=((N/m:ℕ):ℝ)) (by positivity)
        have eq : Ioc 0 (N/m)=Icc 1 (N/m) := by
          ext i; simp only [mem_Ioc,mem_Icc]; omega
        simpa [Chebyshev.psi, Nat.floor_natCast,eq] using H
      have hquot : ((N/m:ℕ):ℝ)≤(N:ℝ)/m := (le_div_iff₀ hmp).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
      have hc : 0≤log 4+4 := by have H := log_nonneg (by norm_num : (1:ℝ)≤4); linarith
      calc
        _ = f m*(∑ d∈Icc 1 (N/m),ArithmeticFunction.vonMangoldt d) := by rw [mul_sum]
        _ ≤ f m*((log 4+4)*((N/m:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hψ (hf m)
        _ ≤ f m*((log 4+4)*((N:ℝ)/m)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquot hc) (hf m)
        _ = _ := by ring
    _ = _ := by rw [mul_sum]

#print axioms weighted_divisor_reindex
#print axioms divisor_monotone_logsum_le
end ErdosSarkozySharp
