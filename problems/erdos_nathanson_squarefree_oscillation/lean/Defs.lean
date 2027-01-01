module
public import Mathlib
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

/-- The order-h sumset uses exactly h terms; repeats are permitted. -/
def Represents (h : ℕ) (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n

def IsBasis (h : ℕ) (A : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Represents h A n

noncomputable def initialSegment (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical exact (Finset.range (n+1)).filter (· ∈ A)

noncomputable def reps (h : ℕ) (A : Set ℕ) (n : ℕ) : Finset (Finset ℕ) := by
  classical exact ((initialSegment A n).powersetCard h).filter (fun t => ∑ a ∈ t, a = n)

noncomputable def support (h : ℕ) (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (reps h A n).biUnion id

noncomputable def incident (h : ℕ) (A : Set ℕ) (n a : ℕ) : Finset (Finset ℕ) :=
  (reps h A n).filter (a ∈ ·)

/-- Tuple abundance: ordered distinct entries at least a fixed proportion of n. -/
def BalancedRich (h : ℕ) (E : Set ℕ) : Prop := by
  classical
  exact ∃ eta c : ℝ, 0 < eta ∧ 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
    c * (n : ℝ)^(h-1) ≤ ((Finset.univ.filter (fun a : Fin h → Fin (n+1) =>
      Function.Injective a ∧ (∀ i, (a i : ℕ) ∈ E ∧ eta * n ≤ (a i : ℕ)) ∧
      ∑ i, (a i : ℕ) = n)).card : ℝ)

/-- Sparse reservoir: enough strict representations; bounded incidence and common support;
    any fixed additive perturbation of the initialSegment count grows too slowly to fill a linear interval. -/
def Reservoir (h : ℕ) (X : Set ℕ) : Prop :=
  (∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ (reps h X n).card) ∧
  (∃ c : ℕ, ∀ n a, (incident h X n a).card ≤ c) ∧
  (∃ d : ℕ, ∀ m n, m ≠ n → ((support h X m) ∩ (support h X n)).card ≤ d) ∧
  (∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
    ((initialSegment X n).card + C : ℝ)^(h-1) ≤ ε * n)

/-- Lower density in a form equivalent to liminf E(n)/n > 1/2. -/
def Dense (E : Set ℕ) : Prop :=
  ∃ δ : ℝ, 1/2 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, δ * n ≤ (initialSegment E n).card

/-- For a chosen target, a packet associates exactly h−1 fresh host elements to each label. -/
structure Packet (h : ℕ) (E X : Set ℕ) (V T : Finset ℕ) (w B : ℕ) where
  block : T → Finset ℕ
  card_block : ∀ b, (block b).card = h-1
  sum_block : ∀ b, (∑ x ∈ block b, x) + b.val = w
  fresh : ∀ b x, x ∈ block b → x ∈ E ∧ x ∉ X ∧ x ∉ V ∧ B < x
  disjoint : ∀ b c, b ≠ c → Disjoint (block b) (block c)
  old_only : ∀ a : Fin h → ℕ, (∀ i, a i ∈ X ∨ a i ∈ V) → ∑ i, a i = w →
    Function.Injective a ∧ ∀ i, a i ∈ X
  exhaustive : ∀ a : Fin h → ℕ,
    (∀ i, a i ∈ X ∨ a i ∈ V ∨ ∃ b, a i ∈ block b) → ∑ i, a i = w →
    (∃ i b, a i ∈ block b) →
    ∃ b : T, ∃ i : Fin h, a i = b.val ∧ ∀ j, j ≠ i → a j ∈ block b

end SquarefreeOscillation
