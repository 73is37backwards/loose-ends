module

public import problems.oriented_double_weight_saturation.lean.parent_necessity
public import problems.oriented_double_weight_saturation.lean.carousel

/-! Exact eventual saturation in the parent case and linear growth otherwise. The carousel formula has an explicit machine-checked witness. The converse identification of all prime parents uses the external critical-tournament classification. -/

@[expose] public section

namespace OrientedBlowup

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Q : I → I → Prop} {u n : ℕ}

/-- The formal classification is by a prime parent with prescribed double
cards. Identifying that tournament as a carousel is an external theorem. -/
theorem classified_oneDouble_weighted_saturation (h : I) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 2 ≤ u)
    (hn : (Fintype.card I+2)*u ≤ n)
    (large : 2*((Fintype.card I+2).choose 2*u^2)+2 ≤ n) :
    (HasOneDoubleParent Q h →
      (∃ B : Fin n → Fin n → Prop, Oriented B ∧
        GeneralWeightedLiteralSat B Q (oneDoubleWeight h u) ∧
        (arcs B).card = (Fintype.card I+2).choose 2*u^2) ∧
      (∀ B : Fin n → Fin n → Prop, Oriented B →
        GeneralWeightedLiteralSat B Q (oneDoubleWeight h u) →
        (Fintype.card I+2).choose 2*u^2 ≤ (arcs B).card)) ∧
    (¬ HasOneDoubleParent Q h →
      (∃ B : Fin n → Fin n → Prop, Oriented B ∧
        GeneralWeightedLiteralSat B Q (oneDoubleWeight h u) ∧
        (arcs B).card ≤ ((Fintype.card I+1)*u)*n) ∧
      (∀ B : Fin n → Fin n → Prop, Oriented B →
        GeneralWeightedLiteralSat B Q (oneDoubleWeight h u) →
        n ≤ 2*(arcs B).card+1)) := by
  constructor
  · intro yes
    obtain ⟨R,hR,primeR,cards⟩ := yes
    exact ⟨oneDouble_prime_parent_witness hR primeR hQ.2 (by omega) (by omega)
      (Fintype.card_fin _) cards hn,
      fun _ hO hS => oneDouble_sat_arc_lower h hQ hp hq hu hO hS (by simpa using large)⟩
  · intro no
    have hw (i : I) : 0 < oneDoubleWeight h u i := by
      unfold oneDoubleWeight
      split <;> omega
    have nwide : (∑ i, oneDoubleWeight h u i) ≤ Fintype.card (Fin n) := by
      rw [oneDoubleWeight_sum,Fintype.card_fin]
      exact (Nat.mul_le_mul_right u (by omega)).trans hn
    obtain ⟨B,hO,hS,hcount⟩ := weighted_base_linear_upper_at_order hQ hq hw nwide
    rw [oneDoubleWeight_sum,Fintype.card_fin] at hcount
    exact ⟨⟨B,hO,hS,hcount⟩,fun _ hO hS => by
      simpa using oneDouble_linear_lower_without_parent h hQ hp hq hu hO no hS⟩

end OrientedBlowup

namespace OrientedBlowup

/-- Literal eventual minimum for the carousel-based independent blow-up
with one class of size 2u and the other classes of size u. -/
theorem oneDouble_carousel_exact_at_order (k : ℕ) (hk : 0 < k) (h : Fin (2*k+1))
    {u n : ℕ} (hu : 2 ≤ u) (hn : (2*k+3)*u ≤ n)
    (large : 2*((2*k+3).choose 2*u^2)+2 ≤ n) :
    (∃ B : Fin n → Fin n → Prop, Oriented B ∧
      GeneralWeightedLiteralSat B (carouselArc k) (oneDoubleWeight h u) ∧
      (arcs B).card = (2*k+3).choose 2*u^2) ∧
    ∀ B : Fin n → Fin n → Prop, Oriented B →
      GeneralWeightedLiteralSat B (carouselArc k) (oneDoubleWeight h u) →
      (2*k+3).choose 2*u^2 ≤ (arcs B).card := by
  refine ⟨oneDouble_carousel_witness k hk h (by omega) hn,?_⟩
  intro B hB hs
  have equ : Fintype.card (Fin (2*k+1))+2 = 2*k+3 := by simp
  rw [← equ] at large ⊢
  have hq : 3 ≤ Fintype.card (Fin (2*k+1)) := by rw [Fintype.card_fin]; omega
  exact oneDouble_sat_arc_lower h (carouselArc_tournament k) (carouselArc_prime k)
    hq hu hB hs (by simpa using large)

end OrientedBlowup
