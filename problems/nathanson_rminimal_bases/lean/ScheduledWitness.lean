module

public import problems.nathanson_rminimal_bases.lean.Chain

@[expose] public section

namespace NathansonRMinimal

/-- Each locally obstructed witness survives as an obstruction in the final basis,
and the recurrent schedule makes the obstruction unbounded. -/
theorem scheduled_witness {h r k : ℕ} {base : Finset ℕ}
    (Good : (j : ℕ) → (s : Stage) → Finset ℕ → Extension s → Prop)
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good)
    (init : BasedStage h r base) (hk : k<h)
    (localBad : ∀ j s S e, Good j s S e →
      ¬ HasSumRep h (AOf h e.out.D e.out.F \ (↑S : Set ℕ)) (h*e.N+k))
    (S : Finset ℕ)
    (hS : (↑S : Set ℕ) ⊆ AOf h (builtChain Good build init).D (builtChain Good build init).F)
    (hc : S.card=r) (N : ℕ) :
    ∃ n≥N, ¬ HasSumRep h (AOf h (builtChain Good build init).D (builtChain Good build init).F \ (↑S : Set ℕ)) n := by
  let C := builtChain Good build init
  have hh : 0<h := by omega
  obtain ⟨j,hj,hsel⟩ := repeatedly_selected Good build init hh S hS hc N
  have hgood := (extensions_spec Good build init j).2
  rw [hsel] at hgood
  have hbad := localBad _ _ _ _ hgood
  change ¬HasSumRep h (AOf h (C.e j).out.D (C.e j).out.F \ (↑S : Set ℕ))
    (h*(C.e j).N+k) at hbad
  have hM : (C.s (j+1)).M = (C.e j).N := congrArg Stage.M (C.succ_eq j)
  refine ⟨h*(C.e j).N+k, ?_, ?_⟩
  · have hMge : j+1≤(C.e j).N := by simpa only [hM] using C.index_le_M (j+1)
    have hmul := Nat.mul_le_mul_right (C.e j).N (show 1≤h by omega)
    simp only [one_mul] at hmul
    omega
  · intro hn
    have H := (C.rep_freeze (j:=j+1) hk (↑S : Set ℕ)).mp (by rwa [hM])
    rw [C.succ_eq] at H
    exact hbad H

#print axioms scheduled_witness

end NathansonRMinimal

