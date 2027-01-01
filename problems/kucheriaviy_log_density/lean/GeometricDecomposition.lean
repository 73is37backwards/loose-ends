module
public import problems.kucheriaviy_log_density.lean.GeometricFiber
public import problems.kucheriaviy_log_density.lean.WeightedSpernerVectors
public import problems.kucheriaviy_log_density.lean.CriticalMaximum

@[expose] public section
namespace Kucheriaviy
open Finset
noncomputable section

theorem primitive_selected_prime_upper {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {z H : ℝ} (hz : 0<z)
    (hAnti : ∀ E : Finset (Fin d → ℕ),
      (∀ e ∈ E, ∀ f ∈ E, e ≤ f → e = f) →
        ∑ e ∈ E, WeightedSperner.vectorWeight (selectedRatio z p) e ≤ H)
    (N : ℕ) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hP : Primitive A) :
    ∑ a ∈ A, weight z a ≤ H * roughMass z p N := by
  classical
  have hpos : ∀ a ∈ A, a ≠ 0 := by
    intro a ha
    have := (Finset.mem_Icc.mp (hA ha)).1
    omega
  have hrough : ∀ a ∈ A, selectedCore p a ∈ roughSet p N := by
    intro a ha
    have hr := selectedCore_rough hp hinj (hpos a ha)
    have hle := (selectedCore_le p a).trans (Finset.mem_Icc.mp (hA ha)).2
    exact mem_roughSet.mpr ⟨Finset.mem_Icc.mpr ⟨hr.1, hle⟩, hr⟩
  have hsum : ∑ b ∈ roughSet p N, ∑ a ∈ selectedFiber p A b, weight z a =
      ∑ a ∈ A, weight z a := by
    unfold selectedFiber
    exact Finset.sum_fiberwise_of_maps_to hrough (weight z)
  rw [← hsum]
  calc
    _ ≤ ∑ b ∈ roughSet p N, weight z b * H := by
      apply Finset.sum_le_sum
      intro b hb
      exact primitive_fiber_bound hp hinj hz hAnti hpos hP (mem_roughSet.mp hb).2.1.ne'
    _ = H * roughMass z p N := by rw [roughMass, ← Finset.sum_mul, mul_comm]

theorem maximum_selected_prime_upper {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {z H : ℝ} (hz : 0<z)
    (hAnti : ∀ E : Finset (Fin d → ℕ),
      (∀ e ∈ E, ∀ f ∈ E, e ≤ f → e = f) →
        ∑ e ∈ E, WeightedSperner.vectorWeight (selectedRatio z p) e ≤ H)
    (N : ℕ) : maximumMass z N ≤ H * roughMass z p N := by
  obtain ⟨A, hA, hP, hM⟩ := maximumMass_attained z N
  rw [hM]
  exact primitive_selected_prime_upper hp hinj hz hAnti N hA hP

theorem maximum_selected_prime_upper_rankMass {d : ℕ} {p : Fin (d+1) → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {z H : ℝ} (hz : 0<z)
    (hH : ∀ k, WeightedSperner.rankMass (selectedRatio z p) k ≤ H)
    (N : ℕ) : maximumMass z N ≤ H * roughMass z p N := by
  apply maximum_selected_prime_upper hp hinj hz _ N
  intro E hE
  exact WeightedSperner.exponent_antichain_bound (selectedRatio z p)
    (fun i => div_pos hz (Nat.cast_pos.mpr (hp i).pos)) E hE H hH

end
end Kucheriaviy
