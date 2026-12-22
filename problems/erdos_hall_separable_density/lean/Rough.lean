module

public import problems.erdos_hall_separable_density.lean.Endpoint
public import problems.erdos_hall_separable_density.lean.Periodic
public import problems.erdos_hall_separable_density.lean.Mertens
public import problems.erdos_hall_separable_density.lean.Blocks

@[expose] public section
open Finset Filter Function
open scoped BigOperators
namespace ErdosHall
noncomputable section

def modelResidue (P : Finset ℕ) (hp : ∀ p∈P,p.Prime)
    (cap n : ℕ) : (∀ i : ↑P, Fin (i.val^(cap+1))) :=
  fun i=>residue (i.val^(cap+1)) (pow_pos (hp i.val i.property).pos _) n

/-- The pullback of a finite model event has the predicted natural density. -/
theorem model_preimage_hasDensity (P : Finset ℕ) (hp : ∀ p∈P,p.Prime)
    (cap : ℕ) (E : Finset (∀ i : ↑P, Fin (i.val^(cap+1)))) :
    HasDensity {n : ℕ | modelResidue P hp cap n∈E} (eventProb E) := by
  classical
  let m : ↑P→ℕ := fun i=>i.val^(cap+1)
  have hm : ∀ i,0<m i := fun i=>pow_pos (hp i.val i.property).pos _
  have hc : Pairwise (fun i j => (m i).Coprime (m j)) :=
    prime_power_coprime Subtype.val (fun _=>cap)
      (fun i=>hp i.val i.property) Subtype.val_injective
  have H := crt_periodic_density_raw m hm hc E
  have hC : ∀ N, prefixCount {n : ℕ | modelResidue P hp cap n∈E} N =
      ((Icc 1 N).filter (fun n=>(fun i=>residue (m i) (hm i) n)∈E)).card := by
    intro N
    unfold prefixCount prefixSet
    congr 1
    ext n
    simp only [mem_filter,Set.mem_ofPred_eq]
    rfl
  unfold HasDensity densityAt eventProb
  simp_rw [hC]
  exact H

/-- Removing the divisibility events at the finitely many primes up to P
has natural density equal to the corresponding Mertens finite product. -/
theorem rough_hasDensity (P : ℕ) : HasDensity (Rough P) (primeProd P) := by
  classical
  let I := primesUpTo P
  let p : ↑I→ℕ := Subtype.val
  have hp : ∀ i,(p i).Prime := fun i=>(mem_filter.mp i.property).2
  have hinj : Injective p := Subtype.val_injective
  have hmem : ∀ n : ℕ,n∈Rough P ↔ ∀ i : ↑I,¬p i∣n := by
    intro n
    constructor
    · intro h i
      exact h (p i) (hp i) (by
        have H := mem_range.mp (mem_filter.mp i.property).1
        exact Nat.le_of_lt_succ H)
    · intro h q hq hqP
      have hI : q∈I := mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩
      exact h ⟨q,hI⟩
  have hprod : (∏ i : ↑I,(1-1/(p i:ℝ)))=primeProd P := by
    simpa only [I,p,primeProd,inv_eq_one_div] using
      (Finset.prod_coe_sort I (fun i : ℕ => 1-1/(i:ℝ)))
  have h := rough_density_raw p hp hinj
  rw [hprod] at h
  unfold HasDensity densityAt prefixCount prefixSet
  simp_rw [hmem]
  exact h

#print axioms model_preimage_hasDensity
#print axioms rough_hasDensity
end
end ErdosHall

