module


public import problems.mary_partition_residues.lean.EvenAryUnbounded
public import problems.mary_partition_residues.lean.EvenAryArithmetic
public import problems.mary_partition_residues.lean.EvenAryGrow

@[expose] public section

namespace EvenAry

theorem oddUnitWitness_of_ne_three {v : ℕ} (hv2 : 2≤v) (hv3 : v≠3)
    (hvo : v%2=1) : OddUnitWitness v := by
  intro a ha ha' hao
  obtain ⟨u,j,k,hu,hu',hu4,hj,hj',hjo,heq⟩ :=
    EvenAryArithmetic.witness v a (by omega) hvo ha ha' hao
  exact ⟨u,j,k,by omega,hu',hu4,hj,hj',hjo,heq⟩

theorem all_residues {B : ℕ → ℕ} {v : ℕ}
    (h0 : B 0 = 1) (hv2 : 2≤v) (hv3 : v≠3)
    (hev : ∀ t, B (t+1)=B t+B ((t+1)/(2*v)))
    {r : ℕ} (hr : r<4*v) (N : ℕ) :
    ∃ t, N<t ∧ B t%(4*v)=r := by
  have hv : 1≤v := by omega
  apply unbounded_residue h0 hv hev hv2 (oddUnitWitness_of_ne_three hv2 hv3) _ hr N
  intro a s t hsuit ht hst
  exact state_grow hv hev hsuit ht hst

end EvenAry
