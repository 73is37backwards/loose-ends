module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Squarefree
@[expose] public section

namespace SquarefreeOscillation

def Oscillation (h s : ℕ) (A : Set ℕ) : Prop :=
  ∀ F G : Finset ℕ, (↑F : Set ℕ) ⊆ A → Disjoint (↑G : Set ℕ) A →
    (IsBasis h ((A \ ↑F) ∪ ↑G) ↔ F.card < G.card + s)

def IsMinimalBasis (h : ℕ) (A : Set ℕ) : Prop :=
  IsBasis h A ∧ ∀ B : Set ℕ, B ⊂ A → ¬ IsBasis h B

def IsMaximalNonbasis (h : ℕ) (A : Set ℕ) : Prop :=
  ¬ IsBasis h A ∧ ∀ B : Set ℕ, A ⊂ B → IsBasis h B

theorem basis_mono {h : ℕ} {A B : Set ℕ} (H : A ⊆ B) (hA : IsBasis h A) : IsBasis h B := by
  obtain ⟨N,hN⟩ := hA
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a,ha,hs⟩ := hN n hn
  exact ⟨a, fun i => H (ha i), hs⟩

theorem minimal_of_oscillation {h : ℕ} {A : Set ℕ} (H : Oscillation h 1 A) : IsMinimalBasis h A := by
  classical
  constructor
  · simpa using (H ∅ ∅ (by simp) (by simp)).mpr (by simp)
  · intro B hBA hB
    obtain ⟨a,haA,haB⟩ := Set.exists_of_ssubset hBA
    have hb : IsBasis h (A \ {a}) := basis_mono (by
      intro x hx
      exact ⟨hBA.le hx, fun hx1 => haB ((Set.mem_singleton_iff.mp hx1) ▸ hx)⟩) hB
    have H' := H {a} ∅ (by simpa) (by simp)
    have hb' : IsBasis h ((A \ ↑({a} : Finset ℕ)) ∪ ↑(∅ : Finset ℕ)) := by simpa using hb
    simpa using H'.mp hb'

theorem maximal_of_oscillation {h : ℕ} {A : Set ℕ} (H : Oscillation h 0 A) : IsMaximalNonbasis h A := by
  classical
  constructor
  · intro hA
    have hA' : IsBasis h ((A \ ↑(∅ : Finset ℕ)) ∪ ↑(∅ : Finset ℕ)) := by simpa using hA
    simpa using (H ∅ ∅ (by simp) (by simp)).mp hA'
  · intro B hAB
    obtain ⟨b,hbB,hbA⟩ := Set.exists_of_ssubset hAB
    have H' := H ∅ {b} (by simp) (by simpa using hbA)
    have hb : IsBasis h (A ∪ {b}) := by simpa using H'.mpr (by simp)
    exact basis_mono (by
      intro x hx
      rcases hx with hx | hx
      · exact hAB.le hx
      · simpa only [Set.mem_singleton_iff.mp hx] using hbB) hb

/-- The order-two source proposition applies even though the higher-order result permits all exchanges. -/
theorem no_order_two_oscillating_nonbasis (A : Set ℕ)
    (hA : A ⊆ {n : ℕ | 0 < n ∧ Squarefree n}) : ¬ Oscillation 2 0 A := by
  intro H
  have hM := maximal_of_oscillation H
  apply no_absolute_maximal_order_two A hA hM.1
  intro b hb
  apply hM.2
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, ?_⟩
  intro heq
  exact hb (heq ▸ Set.mem_union_right A (Set.mem_singleton b))

/-- A one-element deletion from an absolutely oscillating basis is an absolute maximal nonbasis. -/
theorem deletion_maximal {h : ℕ} {A : Set ℕ} (H : Oscillation h 1 A) (x : ℕ) (hx : x∈A) :
    IsMaximalNonbasis h (A \ {x}) := by
  classical
  constructor
  · intro hb
    have H' := H {x} ∅ (by simpa) (by simp)
    have hb' : IsBasis h ((A \ ↑({x} : Finset ℕ)) ∪ ↑(∅ : Finset ℕ)) := by simpa using hb
    simpa using H'.mp hb'
  · intro B hB
    obtain ⟨y,hyB,hyA⟩ := Set.exists_of_ssubset hB
    have hsub : (A \ {x}) ∪ {y} ⊆ B := by
      intro z hz
      exact hz.elim (fun h => hB.le h) (fun h => by simpa only [Set.mem_singleton_iff.mp h] using hyB)
    apply basis_mono hsub
    by_cases hxy : y=x
    · subst y
      have heq : A \ {x} ∪ {x} = A := by ext z; by_cases hz:z=x <;> simp [hz,hx]
      rw [heq]
      exact (minimal_of_oscillation H).1
    · have hnot : y ∉ A := by
        intro hy; exact hyA ⟨hy, hxy⟩
      have H' := H {x} {y} (by simpa) (by simpa using hnot)
      simpa using H'.mpr (by simp)

/-- A one-element addition to an absolutely oscillating nonbasis is a minimal basis. -/
theorem addition_minimal {h : ℕ} {A : Set ℕ} (H : Oscillation h 0 A) (x : ℕ) (hx : x∉A) :
    IsMinimalBasis h (A ∪ {x}) := by
  classical
  constructor
  · have H' := H ∅ {x} (by simp) (by simpa using hx)
    simpa using H'.mpr (by simp)
  · intro B hB hb
    obtain ⟨y,hyA,hyB⟩ := Set.exists_of_ssubset hB
    have hsub : B ⊆ (A ∪ {x}) \ {y} := by
      intro z hz
      exact ⟨hB.le hz,fun hz' => hyB (Set.mem_singleton_iff.mp hz' ▸ hz)⟩
    have hb' := basis_mono hsub hb
    by_cases hxy : y=x
    · subst y
      have heq : (A ∪ {x}) \ {x} = A := by ext z; by_cases hz:z=x <;> simp [hz,hx]
      rw [heq] at hb'
      exact (maximal_of_oscillation H).1 hb'
    · have hy : y∈A := hyA.resolve_right hxy
      have E : (A ∪ {x}) \ {y} = (A \ {y}) ∪ {x} := by ext z; by_cases hz:z=y <;> simp [hz,hxy]
      rw [E] at hb'
      have H' := H {y} {x} (by simpa) (by simpa using hx)
      have hb'' : IsBasis h ((A \ ↑({y} : Finset ℕ)) ∪ ↑({x} : Finset ℕ)) := by simpa using hb'
      simpa using H'.mp hb''

end SquarefreeOscillation
