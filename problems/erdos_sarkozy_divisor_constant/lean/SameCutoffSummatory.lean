module
public import problems.erdos_sarkozy_divisor_constant.lean.SameCutoffMean
public import Mathlib.Data.Nat.Sqrt
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def sameCutoffMeanConstant : ℝ := 2+2*(log 4+4)

theorem divisor_monotone_sum_le (f:ℕ→ℝ) {N:ℕ} (hN:2≤N)
    (hf:∀ a,0≤f a) (hf1:∀ a,f a≤1) (hone:f 1=1)
    (hdiv:∀ {a b:ℕ},0<a→0<b→a∣b→f b≤f a) :
    (∑ n∈Icc 1 N,f n) ≤
      sameCutoffMeanConstant*(N:ℝ)/log (N:ℝ)*(∑ m∈Icc 1 N,f m/(m:ℝ)) := by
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
  have hsmall : (∑ n∈Icc 1 t,f n) ≤ (t:ℝ) := by
    calc
      _ ≤ ∑ _n∈Icc 1 t,(1:ℝ) := sum_le_sum (fun n _=>hf1 n)
      _ = _ := by simp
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
  let E := ∑ m∈Icc 1 N,f m/(m:ℝ)
  have hE : 1≤E := by
    have H := single_le_sum (s:=Icc 1 N) (f:=fun m=>f m/(m:ℝ))
      (fun i _=>div_nonneg (hf i) (by positivity)) (a:=1) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    simpa [E,hone] using H
  have hlog : log (N:ℝ)≤2*sqrt (N:ℝ) := by
    have H := log_le_rpow_div (ε:=(1:ℝ)/2) (by positivity : 0≤(N:ℝ)) (by norm_num)
    rw [←sqrt_eq_rpow] at H
    linarith
  have hroot : sqrt (N:ℝ)≤2*(N:ℝ)/log (N:ℝ) := by
    apply (le_div_iff₀ hNl).mpr
    have H := mul_le_mul_of_nonneg_left hlog (sqrt_nonneg (N:ℝ))
    nlinarith [sq_sqrt (show 0≤(N:ℝ) by positivity)]
  have hweighted := divisor_monotone_logsum_le f N hf hdiv
  calc
    _ = _ := hsum
    _ ≤ sqrt (N:ℝ)+(2/log (N:ℝ))*((log 4+4)*(N:ℝ)*E) :=
      add_le_add (hsmall.trans ht_real) (hlarge.trans (mul_le_mul_of_nonneg_left hweighted (by positivity)))
    _ ≤ (2*(N:ℝ)/log (N:ℝ))*E+(2/log (N:ℝ))*((log 4+4)*(N:ℝ)*E) := by
      apply add_le_add_left
      exact hroot.trans (le_mul_of_one_le_right (by positivity) hE)
    _ = _ := by unfold sameCutoffMeanConstant E; ring

#print axioms divisor_monotone_sum_le
end ErdosSarkozySharp
