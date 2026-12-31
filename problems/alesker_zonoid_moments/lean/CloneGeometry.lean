module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace AleskerMoment
open scoped BigOperators
open Finset
noncomputable section

/-- The nonnegative weight assigned to an original label by a family of
clones with weights lambda. -/
def groupedWeights {m n:ℕ} (f:Fin n→Fin m) (lam:Fin n→ℝ) (i:Fin m):ℝ :=
  ∑ j∈(univ : Finset (Fin n)).filter (fun j=>f j=i),lam j

theorem groupedWeights_nonneg {m n:ℕ} (f:Fin n→Fin m) (lam:Fin n→ℝ)
    (hlam:∀j,0≤lam j) (i:Fin m):0≤groupedWeights f lam i := by
  unfold groupedWeights
  exact sum_nonneg (fun j _=>hlam j)

/-- Cloning a centered segment and summing its nonnegative weights gives
exactly the same weighted Minkowski set, including empty and zero-weight
fibers. This is the geometric part of polarization. -/
theorem weightedSum_clone {d m n:ℕ} (U:Fin m→Vec d) (f:Fin n→Fin m)
    (lam:Fin n→ℝ) (hlam:∀j,0≤lam j) :
    weightedSum (fun j=>centeredSegment (U (f j))) lam =
      weightedSum (fun i=>centeredSegment (U i)) (groupedWeights f lam) := by
  classical
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    choose t htlo hthi ht using hz
    let r : Fin m→ℝ:=fun i=>∑ j∈(univ : Finset (Fin n)).filter (fun j=>f j=i),lam j*t j
    have hb (i:Fin m) : -groupedWeights f lam i≤r i ∧ r i≤groupedWeights f lam i := by
      constructor
      · unfold groupedWeights r
        rw [←sum_neg_distrib]
        exact sum_le_sum (fun j _=>by nlinarith [mul_le_mul_of_nonneg_left (htlo j) (hlam j)])
      · unfold groupedWeights r
        exact sum_le_sum (fun j _=>by simpa using mul_le_mul_of_nonneg_left (hthi j) (hlam j))
    let t' : Fin m→ℝ := fun i=>if groupedWeights f lam i=0 then 0 else r i/groupedWeights f lam i
    let z' : Fin m→Vec d := fun i=>t' i • U i
    refine ⟨z',?_ ,?_⟩
    · intro i
      refine ⟨t' i,?_ ,?_ ,rfl⟩
      · dsimp [t']; split
        · norm_num
        · rename_i hne
          have hp:0<groupedWeights f lam i:=(lt_of_le_of_ne (groupedWeights_nonneg f lam hlam i) (Ne.symm hne))
          exact (le_div_iff₀ hp).mpr (by simpa using (hb i).1)
      · dsimp [t']; split
        · norm_num
        · rename_i hne
          have hp:0<groupedWeights f lam i:=(lt_of_le_of_ne (groupedWeights_nonneg f lam hlam i) (Ne.symm hne))
          exact (div_le_iff₀ hp).mpr (by simpa using (hb i).2)
    · have hprod (i:Fin m) : groupedWeights f lam i*t' i=r i := by
        dsimp [t']; split
        · rename_i he
          have hb' := hb i
          rw [he] at hb' ⊢
          linarith
        · rename_i hne
          field_simp [hne]
      calc
        _ = ∑ j : Fin n,(lam j*t j) • U (f j) := by simp only [ht,smul_smul]
        _ = ∑ i : Fin m,∑ j∈(univ : Finset (Fin n)).filter (fun j=>f j=i),(lam j*t j) • U (f j) := by
          symm
          exact sum_fiberwise_of_maps_to (fun j _=>Finset.mem_univ (f j)) _
        _ = ∑ i : Fin m,r i • U i := by
          apply sum_congr rfl
          intro i _
          unfold r
          rw [sum_smul]
          apply sum_congr rfl
          intro j hj
          rw [(mem_filter.mp hj).2]
        _ = _ := by
          apply sum_congr rfl
          intro i _
          rw [show z' i=t' i • U i from rfl,smul_smul,hprod]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fun j=>z (f j),fun j=>hz (f j),?_⟩
    calc
      _ = ∑ i : Fin m,∑ j∈(univ : Finset (Fin n)).filter (fun j=>f j=i),lam j • z i := by
        apply sum_congr rfl
        intro i _
        unfold groupedWeights
        rw [sum_smul]
      _ = ∑ i : Fin m,∑ j∈(univ : Finset (Fin n)).filter (fun j=>f j=i),lam j • z (f j) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ = _ := sum_fiberwise_of_maps_to (fun j _=>Finset.mem_univ (f j)) _

end
#print axioms groupedWeights_nonneg
#print axioms weightedSum_clone
end AleskerMoment
