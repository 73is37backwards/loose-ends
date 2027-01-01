module
public import problems.kucheriaviy_log_density.lean.CriticalFinite

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset

def candidates (N : ℕ) : Finset (Finset ℕ) := by classical exact (Icc 1 N).powerset.filter Primitive

theorem candidate_mem {N : ℕ} {A : Finset ℕ} : A∈candidates N ↔ A⊆Icc 1 N ∧ Primitive A := by
  classical
  simp [candidates]

def candidateMasses (z : ℝ) (N : ℕ) : Finset ℝ := by classical exact (candidates N).image (fun A => ∑ a∈A,weight z a)

theorem candidates_nonempty (z : ℝ) (N : ℕ) : (candidateMasses z N).Nonempty := by
  classical
  refine ⟨0,mem_image.mpr ⟨∅,candidate_mem.mpr ⟨empty_subset _,?_⟩,by simp⟩⟩
  simp [Primitive]

def maximumMass (z : ℝ) (N : ℕ) : ℝ := (candidateMasses z N).max' (candidates_nonempty z N)

def maximumDensity (z : ℝ) (N : ℕ) : ℝ := maximumMass z N / totalWeight z N

theorem maximumMass_attained (z : ℝ) (N : ℕ) : ∃ A⊆Icc 1 N, Primitive A ∧ maximumMass z N=∑ a∈A,weight z a := by
  classical
  have h := Finset.max'_mem (candidateMasses z N) (candidates_nonempty z N)
  obtain ⟨A,hA,hM⟩ := mem_image.mp h
  obtain ⟨hs,hp⟩ := candidate_mem.mp hA
  exact ⟨A,hs,hp,hM.symm⟩

theorem mass_le_maximum (z : ℝ) (N : ℕ) (A : Finset ℕ) (hs : A⊆Icc 1 N) (hp : Primitive A) :
    ∑ a∈A,weight z a ≤ maximumMass z N := by
  classical
  apply Finset.le_max' (candidateMasses z N)
  exact mem_image.mpr ⟨A,candidate_mem.mpr ⟨hs,hp⟩,rfl⟩

theorem maximum_supercritical {z : ℝ} (hz : 2≤z) (N : ℕ) : maximumMass z N=totalWeight z N-totalWeight z (N/2) := by
  rw [←top_sum_eq_sub]
  apply le_antisymm
  · obtain ⟨A,hs,hp,he⟩ := maximumMass_attained z N
    rw [he]
    exact maximum_topInterval hz N A hs hp
  · exact mass_le_maximum z N _ (topInterval_sub N) (topInterval_primitive N)

theorem maximum_supercritical_formula {z : ℝ} (hz : 2≤z) (N : ℕ) :
    maximumMass z N = (1-(z/2)⁻¹)*totalWeight z N+(z/2)⁻¹*oddWeightSum z N := by
  have h := weight_recurrence z N
  rw [maximum_supercritical hz]
  have hr : z/2≠0 := by linarith
  field_simp [hr]
  linarith

theorem maximum_subcritical_upper {z : ℝ} (hz : 0≤z) (hz2 : z≤2) (N : ℕ) : maximumMass z N≤oddWeightSum z N := by
  obtain ⟨A,hs,hp,he⟩ := maximumMass_attained z N
  rw [he]
  exact subcritical_odd_upper hz hz2 N A hs hp

theorem maximum_subcritical_lower {z : ℝ} (hz : 0≤z) (hz2 : z≤2) (N k : ℕ) :
    (z/2)^k*(∑ a∈goodOdds (N/2^k) k,weight z a)≤maximumMass z N :=
  (fill_weight_lower hz hz2 _ k).trans (mass_le_maximum z N _ (fill_subset N k) (fill_primitive _ _))

end
end Kucheriaviy
