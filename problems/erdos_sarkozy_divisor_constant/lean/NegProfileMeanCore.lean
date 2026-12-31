module
public import problems.erdos_sarkozy_divisor_constant.lean.SameCutoffSummatory
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def negMeanConstant : ℝ := 2+4*(log 4+4)

theorem primepower_logsum_le (f:ℕ→ℝ) (N:ℕ)
    (hf:∀ a,0≤f a) (hdiv:∀ {m d:ℕ},0<m→ArithmeticFunction.vonMangoldt d≠0→f (m*d)≤2*f m) :
    (∑ n∈Icc 1 N,f n*log (n:ℝ)) ≤
      (2*(log 4+4))*(N:ℝ)*(∑ m∈Icc 1 N,f m/(m:ℝ)) := by
  calc
    _ = ∑ n∈Icc 1 N,∑ d∈n.divisors,f n*ArithmeticFunction.vonMangoldt d := by
      apply sum_congr rfl
      intro n hn
      rw [←ArithmeticFunction.vonMangoldt_sum,mul_sum]
    _ ≤ ∑ n∈Icc 1 N,∑ d∈n.divisors,(2*f (n/d))*ArithmeticFunction.vonMangoldt d := by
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
      by_cases hz:ArithmeticFunction.vonMangoldt d=0
      · simp [hz]
      · have hb:=hdiv hm hz
        rw [hnd] at hb
        exact mul_le_mul_of_nonneg_right hb ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ m∈Icc 1 N,∑ d∈Icc 1 (N/m),(2*f m)*ArithmeticFunction.vonMangoldt d :=
      weighted_divisor_reindex N (fun m=>2*f m) ArithmeticFunction.vonMangoldt
    _ ≤ ∑ m∈Icc 1 N,(2*(log 4+4))*(N:ℝ)*(f m/(m:ℝ)) := by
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
        _ = (2*f m)*(∑ d∈Icc 1 (N/m),ArithmeticFunction.vonMangoldt d) := by rw [mul_sum]
        _ ≤ (2*f m)*((log 4+4)*((N/m:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hψ (mul_nonneg (by norm_num) (hf m))
        _ ≤ (2*f m)*((log 4+4)*((N:ℝ)/m)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquot hc) (mul_nonneg (by norm_num) (hf m))
        _ = _ := by ring
    _ = _ := by rw [mul_sum]

theorem primepower_sum_le (f:ℕ→ℝ) {N:ℕ} (hN:2≤N)
    (hf:∀ a,0≤f a)
    (hdiv:∀ {m d:ℕ},0<m→ArithmeticFunction.vonMangoldt d≠0→f (m*d)≤2*f m) :
    (∑ n∈Icc 1 N,f n) ≤
      negMeanConstant*(N:ℝ)/log (N:ℝ)*(∑ m∈Icc 1 N,f m/(m:ℝ)) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNl : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  let t:=N.sqrt
  have ht1 : 1≤t := Nat.le_sqrt'.mpr (by omega)
  have htN : t≤N := Nat.sqrt_le_self _
  have hts : Disjoint (Icc 1 t) (Ioc t N) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
  have hsplit : Icc 1 t ∪ Ioc t N = Icc 1 N := by
    ext i; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  have hsum : (∑ n∈Icc 1 N,f n) = (∑ n∈Icc 1 t,f n)+(∑ n∈Ioc t N,f n) := by
    rw [←sum_union hts,hsplit]
  let E := ∑ m∈Icc 1 N,f m/(m:ℝ)
  have hE:0≤E:=sum_nonneg (fun a _=>div_nonneg (hf a) (by positivity))
  have hsmall : (∑ n∈Icc 1 t,f n) ≤ (t:ℝ)*E := by
    rw [mul_sum]
    calc
      _ ≤ ∑ n∈Icc 1 t,(t:ℝ)*(f n/(n:ℝ)) := by
        apply sum_le_sum
        intro n hn
        have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n from (mem_Icc.mp hn).1)
        have hnt:(n:ℝ)≤t:=by exact_mod_cast (mem_Icc.mp hn).2
        rw [←mul_div_assoc]
        apply (le_div_iff₀ hn0).mpr
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hnt (hf n)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun n hn=>mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans htN⟩)
        (fun n _ _=>mul_nonneg (by positivity) (div_nonneg (hf n) (by positivity)))
  have ht_real : (t:ℝ)≤sqrt (N:ℝ) := by
    have H : (t:ℝ)^2≤N := by exact_mod_cast Nat.sqrt_le' N
    exact (le_sqrt (by positivity) (by exact_mod_cast (show 0≤N by omega))).mpr H
  have hlarge : (∑ n∈Ioc t N,f n) ≤ (2/log (N:ℝ))*(∑ n∈Icc 1 N,f n*log (n:ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ n∈Ioc t N,(2/log (N:ℝ))*(f n*log (n:ℝ)) := by
        apply sum_le_sum
        intro n hn
        have hn' := mem_Ioc.mp hn
        have hn1:1≤n := by omega
        have H : (N:ℝ)≤(n:ℝ)^2 := by exact_mod_cast (Nat.sqrt_lt'.mp hn'.1).le
        have hl := log_le_log hN0 H
        rw [log_pow] at hl
        norm_num at hl
        have hratio : (1:ℝ)≤(2/log (N:ℝ))*log (n:ℝ) := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hNl).mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hratio (hf n)]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi; exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1; omega,(mem_Ioc.mp hi).2⟩
        · intro i hi _
          exact mul_nonneg (by positivity) (mul_nonneg (hf i) (log_nonneg (by exact_mod_cast (mem_Icc.mp hi).1)))
  have hlog : log (N:ℝ)≤2*sqrt (N:ℝ) := by
    have H := log_le_rpow_div (ε:=(1:ℝ)/2) (by positivity : 0≤(N:ℝ)) (by norm_num)
    rw [←sqrt_eq_rpow] at H
    linarith
  have hroot : sqrt (N:ℝ)≤2*(N:ℝ)/log (N:ℝ) := by
    apply (le_div_iff₀ hNl).mpr
    have H := mul_le_mul_of_nonneg_left hlog (sqrt_nonneg (N:ℝ))
    nlinarith [sq_sqrt (show 0≤(N:ℝ) by positivity)]
  have hweighted := primepower_logsum_le f N hf hdiv
  calc
    _ = _ := hsum
    _ ≤ sqrt (N:ℝ)*E+(2/log (N:ℝ))*((2*(log 4+4))*(N:ℝ)*E) :=
      add_le_add (hsmall.trans (mul_le_mul_of_nonneg_right ht_real hE)) (hlarge.trans (mul_le_mul_of_nonneg_left hweighted (by positivity)))
    _ ≤ (2*(N:ℝ)/log (N:ℝ))*E+(2/log (N:ℝ))*((2*(log 4+4))*(N:ℝ)*E) := by
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_right hroot hE
    _ = _ := by unfold negMeanConstant E; ring


#print axioms primepower_sum_le
end ErdosSarkozySharp
