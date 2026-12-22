module

public import problems.nathanson_rminimal_bases.lean.Build
public import problems.nathanson_rminimal_bases.lean.ChainCoverage
public import problems.nathanson_rminimal_bases.lean.AnchorInit
public import problems.nathanson_rminimal_bases.lean.ScheduledWitness

@[expose] public section

open Filter

namespace NathansonRMinimal

/-- Nathanson's Problem 20 (2008): for each h≥3 and r≥2, there exists
an r-minimal asymptotic basis of order h. Moreover its natural density is 1/h.
Every representation has exactly h summands, with repetitions allowed,
and the deletion criterion includes infinite subsets. -/
theorem nathanson_problem20 (h r : ℕ) (hh : 3≤h) (hr : 2≤r) :
    ∃ A : Set ℕ, AsymptoticBasis h A ∧ rMinimal h r A ∧
      Tendsto (fun n : ℕ => (excludedCount A n : ℝ)/(n+1 : ℝ)) atTop (nhds (1/(h:ℝ))) := by
  classical
  let k := h-1
  have hk : k+1=h := by dsimp [k]; omega
  have hk2 : 2≤k := by dsimp [k]; omega
  have hpos : 0<h := by omega
  have hk0 : 0<k := by omega
  have hkh : k<h := by omega
  have hr0 : 0<r := by omega
  let Good := fun (_ : ℕ) s S (e : Extension s) => StageGood h k r s S e
  have build : LocalBuilder (h:=h) (r:=r) (k:=k) Good := actual_builder hk hk2 hr
  let init := anchorInit h k r hpos
  let C := builtChain Good build init
  let T (j : ℕ) := chooseSelected h r (anchorBase h r) j (history Good build init j)
  let A := AOf h C.D C.F
  have hgood : ∀ j,StageGood h k r (C.s j) (T j) (C.e j) :=
    fun j=>(extensions_spec Good build init j).2
  have hL : ∀j,(C.e j).L=protection k r j (C.s j) :=
    fun j=>(extensions_spec Good build init j).1
  have h0 : (C.s 0).F=∅ := rfl
  have hanchor : ∀ U V : Multiset ℕ, U.card≤2*k → V.card≤2*k →
      (∀x∈U,x∈(C.s 0).D) → (∀x∈V,x∈(C.s 0).D) → U.sum=V.sum → U=V := by
    intro U V hU hV hDU hDV hS
    exact anchor_equal_sums k r U V hU hV hDU hDV hS
  have hrobust := C.chain_robust hk hk0 hr0 T hgood hL h0 hanchor
    (anchorSet k r) (anchorSet_card k r) (anchorSet_subset k r) (anchorSet_disjoint k r)
  have hmin : rMinimal h r A := by
    apply rMinimal_of_robust_witness
    · intro S hSA hS
      exact hrobust S hS
    · intro S hSA hS N
      exact scheduled_witness Good build init hkh
        (fun j s R e hhgood=>hhgood.witness_bad) S hSA hS N
  have hA : AsymptoticBasis h A := by
    have H := hrobust ∅ (by simpa using hr0)
    simpa [A] using H
  have hsp := C.sparse_D_F T hgood hL h0
  have hden : Tendsto (fun n : ℕ => (excludedCount A n : ℝ)/(n+1 : ℝ))
        atTop (nhds (1/(h:ℝ))) := by
    change Tendsto (fun n : ℕ => (excludedCount (AOf h C.D C.F) n : ℝ)/(n+1 : ℝ))
      atTop (nhds (1/(h:ℝ)))
    rw [C.AOf_eq_residueBasis h]
    exact residue_basis_density h hpos C.D C.F hsp.1 hsp.2
  exact ⟨A,hA,hmin,hden⟩

#print axioms nathanson_problem20

end NathansonRMinimal

