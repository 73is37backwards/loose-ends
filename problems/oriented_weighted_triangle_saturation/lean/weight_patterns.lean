module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_high_final

/-! The three weights are either distinct, all equal, or have a unique
exceptional weight that is larger or smaller than the repeated one. -/

@[expose] public section

namespace OrientedBlowup

theorem finite_triangle_labels_cover : ∀ a b c : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by decide +kernel

theorem finite_triangle_third : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c := by decide +kernel

theorem weight_patterns (w : Fin 3 → ℕ) :
    Function.Injective w ∨ (∃ s, ∀ i, w i = s) ∨
    (∃ lo s u, u < s ∧ ∀ i, w i = if i = lo then u else s) ∨
    (∃ hi s u, u < s ∧ ∀ i, w i = if i = hi then s else u) := by
  classical
  by_cases inj : Function.Injective w
  · exact Or.inl inj
  · right
    obtain ⟨a,b,eq,ne⟩ : ∃ a b, w a = w b ∧ a ≠ b := by
      by_contra hn
      apply inj
      intro a b eq
      by_contra ne
      exact hn ⟨a,b,eq,ne⟩
    obtain ⟨c,ac,bc⟩ := finite_triangle_third a b ne
    have common (i : Fin 3) (ni : i ≠ c) : w i = w a := by
      rcases finite_triangle_labels_cover a b c ne ac bc i with (rfl | rfl | rfl)
      · rfl
      · exact eq.symm
      · exact (ni rfl).elim
    rcases Nat.lt_trichotomy (w c) (w a) with (lt | he | gt)
    · exact Or.inr (Or.inl ⟨c,w a,w c,lt,fun i => by
        by_cases e : i = c
        · subst i; simp
        · simp only [ite_eq_right e]; exact common i e⟩)
    · exact Or.inl ⟨w a,fun i => by
        by_cases e : i = c
        · exact e.symm ▸ he
        · exact common i e⟩
    · exact Or.inr (Or.inr ⟨c,w c,w a,gt,fun i => by
        by_cases e : i = c
        · subst i; simp
        · simp only [ite_eq_right e]; exact common i e⟩)

end OrientedBlowup
