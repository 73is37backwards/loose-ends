module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace NonbasisDimension

open scoped Classical

/-- The literal binary encoding of Erdős–Sárközy (1978), p. 411. -/
noncomputable def encode (A : Set ℕ) : ℝ :=
  Real.ofDigits (fun n => if n ∈ A then (1 : Fin 2) else 0)

/-- A sum of exactly k elements; repetitions are allowed. -/
def kSum (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = k ∧ (∀ x ∈ l, x ∈ A) ∧ l.sum = n

def IsAsymptoticBasis (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, kSum A k n

def Gamma (k : ℕ) : Set (Set ℕ) :=
  {A | A.Infinite ∧ ¬ IsAsymptoticBasis A k}

noncomputable def encodedGamma (k : ℕ) : Set ℝ :=
  encode '' Gamma k

theorem kSum_three_intro {A : Set ℕ} {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) : kSum A 3 (a+b+c) := by
  refine ⟨[a,b,c], by simp, ?_, by simp [Nat.add_comm, Nat.add_left_comm]⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem kSum_shift {A : Set ℕ} {k n a r : ℕ} (ha : a ∈ A)
    (h : kSum A k n) : kSum A (k+r) (n+r*a) := by
  rcases h with ⟨l, hl, hA, hs⟩
  refine ⟨l ++ List.replicate r a, by simp [hl], ?_, by simp [hs]⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · obtain rfl := List.eq_of_mem_replicate hx
    exact ha

theorem Gamma_mono {k : ℕ} (hk : 3 ≤ k) : Gamma k ⊆ Gamma 3 := by
  intro A hA
  refine ⟨hA.1, ?_⟩
  intro hB
  obtain ⟨a, ha⟩ := hA.1.nonempty
  obtain ⟨N,hN⟩ := hB
  apply hA.2
  refine ⟨N+(k-3)*a, ?_⟩
  intro n hn
  have hsub : N ≤ n - (k-3)*a := by omega
  have hh := kSum_shift (r:= k-3) ha (hN _ hsub)
  have heq : n-(k-3)*a + (k-3)*a = n := by omega
  have hkk : 3+(k-3) = k := by omega
  simpa only [heq,hkk] using hh

end NonbasisDimension
