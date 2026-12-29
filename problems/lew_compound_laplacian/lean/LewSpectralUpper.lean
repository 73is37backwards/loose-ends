module
public import problems.lew_compound_laplacian.lean.FermionLargest
public import problems.lew_compound_laplacian.lean.LewUpper
public import Mathlib.Combinatorics.SimpleGraph.Finite
@[expose] public section
open scoped BigOperators
namespace LewSharpOrder
open Lew.Fermion
open scoped Sym2
noncomputable section

/-- The order on vertex labels counts every unordered graph edge once, exactly. -/
theorem graphEdges_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphEdges G.Adj).card = G.edgeFinset.card := by
  apply Finset.card_bij (fun e _ => s(e.1,e.2))
  · intro e he
    exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2.2
  · intro x hx y hy he
    have Hx := (Finset.mem_filter.mp hx).2.1
    have Hy := (Finset.mem_filter.mp hy).2.1
    rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Prod.ext hl hr
    · exact False.elim ((not_lt.mpr Hx.le) (by simpa only [← hr,← hl] using Hy))
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have ha : G.Adj a b := G.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne ha.ne with hlt | hgt
      · exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,ha⟩,rfl⟩
      · exact ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt,ha.symm⟩,Sym2.eq_swap⟩

/-- Largest eigenvalue of the actual real symmetric fixed-sector matrix (Lew 4.1).
Eigenvalues are sorted in non-increasing order, not taken with an arbitrary basis index. -/
def largestMk {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : k≤n) : ℝ := by
  classical
  exact largestLew (graphEdges G.Adj) Prod.fst Prod.snd
    (fun _ he => ne_of_lt (Finset.mem_filter.mp he).2.1) hk

/-- Unrestricted spectral upper bound in Lew's Problem 7.2. The only hypotheses
are the original finite simple graph, k≥1 and k≤n. Every k, not just large k. -/
theorem lew_spectral_upper {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : 1 ≤ k) (hkn : k ≤ n) :
    largestMk G hkn - (Nat.card G.edgeSet : ℝ) ≤ 25*(k:ℝ)^(4/3 : ℝ) := by
  classical
  let T := graphEdges G.Adj
  have hedge (e : Fin n × Fin n) (he : e ∈ T) : e.1 ≠ e.2 :=
    ne_of_lt (Finset.mem_filter.mp he).2.1
  obtain ⟨f,hf,he⟩ := eigenvalues_realized
    (particleMatrix (k:=k) T Prod.fst Prod.snd) (lew_hermitian T Prod.fst Prod.snd hedge) ⟨0,sector_card_pos hkn⟩
  have H := lew_rayleigh_upper hk hkn G.Adj (fun _ => G.irrefl) G.adj_comm f (wave_mass_ne_zero _ hf)
  change largestMk G hkn = Lew.Pinning.Wave.energy (graphM G.Adj) f at he
  rw [← he,graphEdges_card,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] at H
  exact H

end
end LewSharpOrder
#print axioms LewSharpOrder.graphEdges_card
#print axioms Lew.Fermion.largest_dominates
#print axioms LewSharpOrder.lew_spectral_upper
