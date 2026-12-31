module
public import problems.dense_cyclic_sums.lean.TemplateMatching

@[expose] public section

noncomputable section

namespace DenseCyclicSums

universe u

/-- The uniform labelled version of published LWZ Lemma 2.16. Its threshold
is independent of the vertex type and the labels: the abstract template of
size 7m can be relabelled to any two parts with 2m designated flexible
vertices. This is the external generic graph premise used by the final
asymptotic theorem. -/
def UniformMontgomeryTemplateInputs : Prop :=
  ∃ m₀ : ℕ, 0<m₀ ∧ ∀ {P : Type u} [DecidableEq P], ∀ m≥m₀,
    ∀ A B FA FB : Finset P,
      A.card=7*m → B.card=7*m → FA⊆A → FB⊆B → FA.card=2*m → FB.card=2*m →
        ∃ E, RobustBipartiteTemplate A B FA FB m E

theorem UniformMontgomeryTemplateInputs.specialize
    (h : UniformMontgomeryTemplateInputs.{u}) (P : Type u) [DecidableEq P] :
    MontgomeryTemplateInputs P := by
  obtain ⟨m₀,hm₀,h⟩ := h
  exact ⟨m₀,hm₀,@h P _⟩

end DenseCyclicSums
