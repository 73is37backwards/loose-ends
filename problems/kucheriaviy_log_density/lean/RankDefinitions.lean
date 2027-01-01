module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

def rankLayer (d k : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact ((univ : Finset (Fin d → Fin (k+1))).image
    (fun e => fun i => (e i).val)).filter (fun e => (∑ i, e i) = k)

theorem mem_rankLayer {d k : ℕ} {e : Fin d → ℕ} :
    e ∈ rankLayer d k ↔ (∑ i, e i) = k := by
  classical
  simp only [rankLayer, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · exact And.right
  · intro he
    have h : ∀ i, e i < k+1 := by
      intro i
      have hh := single_le_sum (f:=e) (fun j _ => Nat.zero_le (e j)) (mem_univ i)
      omega
    exact ⟨⟨fun i => ⟨e i,h i⟩, rfl⟩,he⟩

def vectorWeight {d : ℕ} (q : Fin d → ℝ) (e : Fin d → ℕ) : ℝ := ∏ i, q i ^ e i

def rankMass {d : ℕ} (q : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ e ∈ rankLayer d k, vectorWeight q e

theorem vectorWeight_pos {d : ℕ} {q : Fin d → ℝ} (hq : ∀ i, 0 < q i) (e : Fin d → ℕ) :
    0 < vectorWeight q e := by
  unfold vectorWeight
  exact prod_pos fun i _ => pow_pos (hq i) _

end
end Kucheriaviy.WeightedSperner
