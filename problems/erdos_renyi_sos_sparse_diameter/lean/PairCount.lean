module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Reach
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Interval
@[expose] public section

namespace ERSGolden

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- High-degree vertices relative to a cutoff `T`. -/
def highSet (T : ℕ) : Finset V := Finset.univ.filter (fun v => T < G.degree v)

/-- Ordered pairs reached by a walk of exactly `j` edges. -/
noncomputable def shortPairs (j : ℕ) : Finset (V × V) :=
  Finset.univ.biUnion (fun u => ({u} : Finset V) ×ˢ reachSet G j u)

omit [DecidableRel G.Adj] in
theorem mem_shortPairs {j : ℕ} {u v : V} : (u,v) ∈ shortPairs G j ↔
    ∃ p : G.Walk u v, p.length = j := by
  simp [shortPairs, Finset.mem_biUnion]

theorem shortPairs_card_le {k : ℕ} (hG : degreeBound G k) (j : ℕ) :
    (shortPairs G (j+1)).card ≤ 2 * edgeCount G * k^j := by
  classical
  calc
    _ ≤ ∑ u : V, (({u} : Finset V) ×ˢ reachSet G (j+1) u).card := Finset.card_biUnion_le
    _ ≤ ∑ u : V, G.degree u * k^j := by
      apply Finset.sum_le_sum
      intro u _
      simpa using reachSet_card_le G hG j u
    _ = _ := by rw [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges, edgeCount]

/-- Pairs whose walk passes through a low-degree vertex at position `j`. -/
noncomputable def badPairs (d T j : ℕ) : Finset (V × V) :=
  (Finset.univ \ highSet G T).biUnion (fun v => reachSet G j v ×ˢ reachSet G (d-j) v)

theorem badPairs_mem_of_walk {d T j : ℕ} {u v : V} (p : G.Walk u v)
    (hp : p.length = d) (hj : j ≤ d) (hlo : G.degree (p.getVert j) ≤ T) :
    (u,v) ∈ badPairs G d T j := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨p.getVert j, ?_, ?_⟩
  · simp [highSet, hlo]
  · rw [Finset.mem_product, reachSet_mem_symm (u := p.getVert j) (v := u), mem_reachSet, mem_reachSet]
    exact ⟨⟨p.take j, by simp [hp, min_eq_left hj]⟩, ⟨p.drop j, by simp [hp]⟩⟩

theorem badPairs_card_le {k d T j : ℕ} (hG : degreeBound G k)
    (hj : 0 < j) (hj' : j < d) :
    (badPairs G d T j).card ≤ 2 * edgeCount G * T * k^(d-2) := by
  classical
  have hpow : k^(j-1) * k^(d-j-1) = k^(d-2) := by
    rw [← pow_add]; congr 1; omega
  calc
    _ ≤ ∑ v ∈ Finset.univ \ highSet G T, (reachSet G j v ×ˢ reachSet G (d-j) v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ Finset.univ \ highSet G T, G.degree v * T * k^(d-2) := by
      apply Finset.sum_le_sum
      intro v hv
      have hlo : G.degree v ≤ T := by simpa [highSet] using hv
      have h1 := reachSet_card_le G hG (j-1) v
      have h2 := reachSet_card_le G hG (d-j-1) v
      have h1' : j-1+1=j := by omega
      have h2' : d-j-1+1=d-j := by omega
      rw [h1'] at h1
      rw [h2'] at h2
      rw [Finset.card_product]
      calc
        _ ≤ (G.degree v * k^(j-1)) * (G.degree v * k^(d-j-1)) := Nat.mul_le_mul h1 h2
        _ = G.degree v * G.degree v * k^(d-2) := by rw [← hpow]; ac_rfl
        _ ≤ G.degree v * T * k^(d-2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
    _ ≤ ∑ v : V, G.degree v * T * k^(d-2) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges, edgeCount]

omit [DecidableEq V] in
/-- A high cutoff set consumes at least `T` degrees per vertex. -/
theorem highSet_card_mul_le (T : ℕ) : (highSet G T).card * T ≤ 2 * edgeCount G := by
  classical
  calc
    _ = ∑ _v ∈ highSet G T, T := by simp
    _ ≤ ∑ v ∈ highSet G T, G.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      exact Nat.le_of_lt (by simpa [highSet] using hv)
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges, edgeCount]

end ERSGolden
