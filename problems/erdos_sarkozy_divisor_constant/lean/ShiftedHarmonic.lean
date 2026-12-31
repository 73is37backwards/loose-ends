module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Analysis.PSeries
@[expose] public section
namespace ErdosSarkozySharp
open Finset
open scoped BigOperators

theorem shifted_harmonic_le (P:Finset ℕ) {N:ℕ} (hP:∀p∈P,2≤p∧p≤N) :
    ∑p∈P,1/((p:ℝ)-1) ≤ (∑p∈P,1/(p:ℝ))+2 := by
  have H : ∀p∈P, (1:ℝ)/((p:ℝ)-1)≤1/(p:ℝ)+2/(p:ℝ)^2 := by
    intro p hp
    have H2 : (2:ℝ)≤p := by exact_mod_cast (hP p hp).1
    have H1 : 0<(p:ℝ)-1 := by linarith
    have H0 : 0<(p:ℝ) := by linarith
    field_simp
    nlinarith
  calc
    _ ≤ ∑p∈P,(1/(p:ℝ)+2/(p:ℝ)^2) := sum_le_sum H
    _ = (∑p∈P,1/(p:ℝ))+2*(∑p∈P,1/(p:ℝ)^2) := by
      rw [sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ _ := by
      have hsub : P⊆Ioc 1 N := by
        intro p hp
        exact mem_Ioc.mpr ⟨by have := (hP p hp).1; omega,(hP p hp).2⟩
      have HT : ∑p∈P,1/(p:ℝ)^2≤1 := by
        calc
          _ ≤ ∑p∈Ioc 1 N,1/(p:ℝ)^2 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>by positivity)
          _ ≤ _ := by
            by_cases hN:1≤N
            · have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : (1:ℕ)≠0) hN
              simpa [one_div] using H.trans (sub_le_self _ (by positivity : 0≤(N:ℝ)⁻¹))
            · have he : N=0 := by omega
              simp [he]
      linarith
#print axioms shifted_harmonic_le
end ErdosSarkozySharp
