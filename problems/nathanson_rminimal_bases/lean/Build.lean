module

public import problems.nathanson_rminimal_bases.lean.WitnessExtension
public import problems.nathanson_rminimal_bases.lean.LocalGood
public import problems.nathanson_rminimal_bases.lean.SplitSelection
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace NathansonRMinimal

/-- Turn the explicit finite numerical construction into the continuation used
in the infinite schedule. The input selected set may mix both residue classes. -/
theorem actual_builder {h k r : ℕ} (hk : k+1=h) (hk2 : 2≤k) (hr : 2≤r) :
    LocalBuilder (h:=h) (r:=r) (k:=k)
      (fun _ s S e=>StageGood h k r s S e) := by
  classical
  have hh : 2≤h := by omega
  have hk0 : 0<k := by omega
  intro j s S hS
  let L := protection k r j s
  let C0 := chosenC h s S
  let B0 := chosenB h s S
  have hc : ∀d∈C0,d≤s.M ∧ d∉s.F := chosenC_valid hh hS
  have hb : B0⊆s.D := chosenB_valid hh hS
  have hcard : C0.card+B0.card=r := chosen_card hh hS
  have hL : s.M<L := protection_gt k r j s
  obtain ⟨W⟩ := witness_extension k r s.M L s.D s.F C0 B0 hk2 hr hL.le
    s.D_bound s.F_bound hc hb hcard
  let e : Extension s :=
    ⟨W.Lnew,W.Fnew,W.Gnew,L,W.N,hL,W.hN,
      fun x hx=>(W.hLbound x hx).1,fun x hx=>(W.hLbound x hx).2,
      fun x hx=>(W.hFbound x hx).1,fun x hx=>(W.hFbound x hx).2⟩
  have hrep (i : Sum (↑C0) (↑B0)) :
      qRep k e.out.D e.out.F e.N (W.terms i) (W.comp i) := W.hrep i
  have hci : Fintype.card (Sum (↑C0) (↑B0))=r := by simpa using hcard
  let φ : Sum (↑C0) (↑B0) ≃ Fin r := Fintype.equivFinOfCardEq hci
  let t (i : Fin r) := liftRep h (W.terms (φ.symm i)) (W.comp (φ.symm i))
  refine ⟨e,rfl,?_⟩
  refine ⟨W.hLsize,W.hFsize,W.hGsize,W.hGvalid,W.hlocal,W.hdel,?_,?_⟩
  · refine ⟨t,?_,?_,?_,?_⟩
    · intro i
      dsimp [t]
      rw [liftRep_card,(hrep (φ.symm i)).1,hk]
    · intro i
      dsimp [t]
      rw [liftRep_sum,(hrep (φ.symm i)).1,(hrep (φ.symm i)).2.2.1]
    · intro i x hx
      exact liftRep_mem (hrep (φ.symm i)) x hx
    · intro i j hij
      have hneq := fun he=>hij (φ.symm.injective he)
      have hd := W.hdisjoint (φ.symm i) (φ.symm j) hneq
      exact liftRep_disjoint hh hd.1 hd.2
  · intro hn
    obtain ⟨b,d,hq,havoid⟩ := (rep_iff_qRep hk hk0).mp hn
    obtain ⟨i,hi,hd⟩ := W.hexact b d hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    rw [hi,hd] at havoid
    cases i with
    | inl c =>
      have hCS : h*c.val∈S := (Finset.mem_filter.mp c.property).2
      have hmem : h*c.val∈liftRep h (W.terms (Sum.inl c)) (W.comp (Sum.inl c)) := by
        apply Multiset.mem_add.mpr
        exact Or.inr (by simp [W.hselectedC c])
      exact havoid _ hmem hCS
    | inr b =>
      have hBS : h*b.val+1∈S := (Finset.mem_filter.mp b.property).2
      have hmem : h*b.val+1∈liftRep h (W.terms (Sum.inr b)) (W.comp (Sum.inr b)) := by
        apply Multiset.mem_add.mpr
        exact Or.inl (Multiset.mem_map.mpr ⟨b.val,W.hselectedB b,rfl⟩)
      exact havoid _ hmem hBS

#print axioms actual_builder

end NathansonRMinimal

