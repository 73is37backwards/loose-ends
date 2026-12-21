module

public import problems.prime_tournament_blowup_saturation.lean.size_universal
public import problems.prime_tournament_blowup_saturation.lean.blocks_universal

/-! The core classification for every prime tournament of order at least three. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

theorem core_classification_all (C : Copy A Q s) (h : CoreRules A Q s)
    (hA : Oriented A) (hQ : Tournament Q) (hp : IsPrime Q)
    (hs : 2 ≤ s) (hq : 3 ≤ Fintype.card I) :
    Fintype.card V = (Fintype.card I+1)*s ∧ Tournament (quotientArc A) ∧
      CommonCard (quotientArc A) Q ∧
      (∀ j : Classes A, j.1.card = s) ∧
      ∀ x y, A x y ↔ quotientArc A (classOf A x) (classOf A y) := by
  have hn := core_size_universal C h hQ hp hs hq
  have hb : Blocks A s := core_blocks_universal h hQ.2 hA.1 hn hq hs
  exact ⟨hn,quotient_tournament hA hb,quotient_card h hQ.2 hQ.1.1 hb hA.1 hn hs hq,
    class_size hb,fun x y => quotient_uniform h hQ.2 hb hA.1 hn hs hq⟩

end OrientedBlowup
