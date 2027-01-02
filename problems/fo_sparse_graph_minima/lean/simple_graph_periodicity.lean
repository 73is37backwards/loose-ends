module

public import problems.fo_sparse_graph_minima.lean.simple_graph_decomposition

/-! The sparse-periodicity theorem on actual labelled finite simple graphs. -/

@[expose] public section

noncomputable section

namespace FiniteFO

open SparseProfiles

/-- The minimum over all models of order `n`, stated by an attaining graph and its comparison. -/
def MinimumGraph (A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) {n : ℕ}
    (G : SimpleGraph (Fin n)) : Prop :=
  A n G ∧ ∀ H, A n H → edgeCount G ≤ edgeCount H

/-- One common period and cutoff, with exact affine minima on all sparse residue classes. -/
def SparsePeriodicity (A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ (M N B : ℕ), 0 < M ∧ ∀ c : Fin M,
    (∀ n ≥ N, n % M = c.1 → ∀ G : SimpleGraph (Fin n), A n G → n ≤ edgeCount G + B) ∨
    ∃ (r : ℕ) (z : ℤ), 0 < r ∧ ∀ n ≥ N, n % M = c.1 →
      ∃ G : SimpleGraph (Fin n), MinimumGraph A G ∧
        (r:ℤ) * (edgeCount G:ℤ) - ((r:ℤ)-1) * n = z ∧ edgeCount G + B < n

/-- For every finite first-order sentence, actual finite simple graphs obey sparse periodicity. -/
theorem simpleGraph_FO_sparse_periodicity (F : Formula 0) :
    SparsePeriodicity (fun _ G => Denotes G.Adj F EmptyAssignment) := by
  obtain ⟨M,N,B,hM,hcases⟩ := ordinary_FO_sparse_periodicity F
  refine ⟨M,N,B,hM,fun c => ?_⟩
  rcases hcases c with hd | hs
  · left
    intro n hn hc G hG
    obtain ⟨L,hLn,hLe,htruth⟩ := decompose_graph G F
    have H := hd L (htruth.mpr hG) (by rwa [hLn]) (by rwa [hLn])
    simpa only [hLn,hLe] using H
  · right
    obtain ⟨r,z,hr,hw⟩ := hs
    refine ⟨r,z,hr,fun n hn hc => ?_⟩
    obtain ⟨L,hL,hLn,hweight,hbelow,hmin⟩ := hw n hn hc
    obtain ⟨G,hGe,htruth⟩ := realize_graph hLn F
    refine ⟨G, ⟨htruth.mpr hL, ?_⟩, ?_, ?_⟩
    · intro H hH
      obtain ⟨L',hL'n,hL'e,htruth'⟩ := decompose_graph H F
      rw [hGe, ← hL'e]
      exact hmin L' (htruth'.mpr hH) hL'n
    · rwa [hGe]
    · rwa [hGe]

end FiniteFO
