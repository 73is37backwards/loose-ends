module
public import problems.lew_compound_laplacian.lean.CanonicalUpper
public import problems.lew_compound_laplacian.lean.FermionSource
@[expose] public section

namespace LewSharpOrder
open Lew.Pinning Lew.Fermion LewEnergy
open scoped BigOperators

noncomputable section

/-- Each unordered edge of a finite simple graph is represented exactly once,
    using its increasing pair of vertex labels. The relation A is the graph. -/
def graphEdges {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] :
    Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ A e.1 e.2)

/-- Lew's M_k in the k-element occupation basis, with the exact diagonal and
    exchange signs of Lemma 4.1 of the original paper. -/
def graphM {n k : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] :
    SectorCfg n k → SectorCfg n k → ℝ :=
  lewMatrix (graphEdges A) Prod.fst Prod.snd

/-- Unrestricted upper bound for **every** nonzero real vector in the original
    k-occupation sector of Lew's matrix. No decomposition as a wedge, Gaussian
    assumption, or analytic premise is imposed on the vector. The finite
    graph can be arbitrary, including disconnected graphs and isolated vertices. -/
theorem lew_rayleigh_upper {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Fin n → Fin n → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i)
    (f : SectorCfg n k → ℝ) (hf : (Wave.wgt f).mass ≠ 0) :
    Wave.energy (graphM A) f - (graphEdges A).card ≤ 25*(k:ℝ)^(4/3 : ℝ) := by
  have hedge (e : Fin n × Fin n) (he : e ∈ graphEdges A) : e.1 ≠ e.2 :=
    ne_of_lt (Finset.mem_filter.mp he).2.1
  unfold graphM
  rw [rayleigh_particle_hole (graphEdges A) Prod.fst Prod.snd hedge f hf]
  by_cases hn : 2 ≤ n
  · have hh : n-k<n := by omega
    have H := canonical_upper hn hh A hirr hsym (holeSector f)
    have hsub : n-(n-k)=k := by omega
    simpa [graphEdges,hsub] using H
  · have hempty : graphEdges A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hl := (Finset.mem_filter.mp he).2.1
      have hv : e.1.val < e.2.val := hl
      have hlt : e.2.val < n := e.2.isLt
      omega
    rw [hempty]
    simp
    positivity

end
end LewSharpOrder

#print axioms LewSharpOrder.lew_rayleigh_upper
