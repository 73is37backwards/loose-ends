module

public import Mathlib.Data.Nat.Basic

/-! Local within-zone rules and linear order force distinct coarse types
to have distinct incidences toward a third type. -/

@[expose] public section

namespace OrientedBlowup

variable {J : Type*}

structure CoarseZoneDirections (P : J → J → Prop) where
  level : J → ℕ
  cyclic : ℕ → Prop
  ordered : ∀ i j, level i < level j → P i j ∧ ¬ P j i
  singleton : ∀ i j, level i = level j → ¬ cyclic (level i) → i = j
  separated : ∀ i j, i ≠ j → level i = level j → cyclic (level i) →
    ∃ k, level k = level i ∧ k ≠ i ∧ k ≠ j ∧ ¬ (P i k ↔ P j k)
  mixed : ∀ i, cyclic (level i) →
    ∃ a b, level a = level i ∧ level b = level i ∧ a ≠ i ∧ b ≠ i ∧ P i a ∧ ¬ P i b
  between : ∀ i j, level i < level j → ¬ cyclic (level i) → ¬ cyclic (level j) →
    ∃ k, level i < level k ∧ level k < level j

theorem CoarseZoneDirections.separate_ordered {P : J → J → Prop}
    (Z : CoarseZoneDirections P) {i j : J} (h : Z.level i < Z.level j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ¬ (P i k ↔ P j k) := by
  by_cases ci : Z.cyclic (Z.level i)
  · obtain ⟨a,b,ha,hb,hai,hbi,ia,nib⟩ := Z.mixed i ci
    have e : Z.level a < Z.level j := by simpa only [ha] using h
    exact ⟨a,hai,fun t => (Nat.ne_of_lt e) (congrArg Z.level t),
      fun er => (Z.ordered a j e).2 (er.mp ia)⟩
  · by_cases cj : Z.cyclic (Z.level j)
    · obtain ⟨a,b,ha,hb,haj,hbj,ja,njb⟩ := Z.mixed j cj
      have e : Z.level i < Z.level b := by simpa only [hb] using h
      exact ⟨b,fun t => (Nat.ne_of_lt e) (congrArg Z.level t).symm,hbj,
        fun er => njb (er.mp (Z.ordered i b e).1)⟩
    · obtain ⟨k,hik,hkj⟩ := Z.between i j h ci cj
      exact ⟨k,fun t => (Nat.ne_of_lt hik) (congrArg Z.level t).symm,
        fun t => (Nat.ne_of_lt hkj) (congrArg Z.level t),
        fun er => (Z.ordered k j hkj).2 (er.mp (Z.ordered i k hik).1)⟩

theorem CoarseZoneDirections.separate_types {P : J → J → Prop}
    (Z : CoarseZoneDirections P) {i j : J} (ne : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ¬ (P i k ↔ P j k) := by
  rcases Nat.lt_trichotomy (Z.level i) (Z.level j) with (lt | he | gt)
  · exact Z.separate_ordered lt
  · classical
    have cyc : Z.cyclic (Z.level i) := by
      by_contra e
      exact ne (Z.singleton i j he e)
    obtain ⟨k,_,ki,kj,hn⟩ := Z.separated i j ne he cyc
    exact ⟨k,ki,kj,hn⟩
  · obtain ⟨k,kj,ki,h⟩ := Z.separate_ordered gt
    exact ⟨k,ki,kj,fun e => h e.symm⟩

theorem CoarseZoneDirections.separate_lift {I : Type*} {P : J → J → Prop}
    (Z : CoarseZoneDirections P) {f : I → J} (onto : Function.Surjective f)
    {i j : I} (ne : f i ≠ f j) :
    ∃ k, f k ≠ f i ∧ f k ≠ f j ∧ ¬ (P (f i) (f k) ↔ P (f j) (f k)) := by
  obtain ⟨k,ki,kj,h⟩ := Z.separate_types ne
  obtain ⟨l,rfl⟩ := onto k
  exact ⟨l,ki,kj,h⟩

end OrientedBlowup
