module

public import problems.serradilla_merinero_gap_swaps.lean.Orbit

@[expose] public section
namespace SwapOrbit

/-- The selected next positive member is indeed the multiplicity. -/
theorem nextMultiplicity {S A p q r D} (h : Data S A p q r D)
    (i : Nat) (hi : i<r) :
    0<p (i+1) ∧ Stage S p q i (p (i+1)) ∧
      ∀ n, 0<n → Stage S p q i n → p (i+1)≤n := by
  have hp := h.pp i hi
  exact ⟨by omega,Or.inl ⟨h.pmem i hi,Or.inr hp⟩,pmin h i hi⟩

/-- At the pre-swap stage, the selected gap is missing and exactly A lies above it. -/
theorem nextGap {S A p q r D} (h : Data S A p q r D)
    (i : Nat) (hi : i<r) :
    ¬ Stage S p q i (q (i+1)) ∧
      ∀ n, q (i+1)<n → (¬ Stage S p q i n ↔ A n) := by
  constructor
  · intro hm
    rcases hm with ⟨hs,_⟩ | ⟨j,hj,hji,he⟩
    · exact h.qgap (i+1) (by omega) (by omega) hs
    · have hlt := h.qstrict j (i+1) hj (by omega) (by omega)
      omega
  · intro n hn
    constructor
    · intro hnmem
      classical
      by_cases ha : A n
      · exact ha
      · exfalso
        apply hnmem
        rcases h.above (i+1) n (by omega) (by omega) hn ha with hS | ⟨j,hj,hji,he⟩
        · have hb := h.qbound (i+1) (by omega) (by omega)
          have hp : p i≤D := by
            by_cases h0 : i=0
            · rw [h0,h.p0]
              omega
            · exact h.pbound i (by omega) (by omega)
          exact Or.inl ⟨hS,Or.inr (by omega)⟩
        · exact Or.inr ⟨j,hj,by omega,he⟩
    · exact stageAvoid h (by omega)

/-- Conditions sufficient to identify the terminal stage with the stated canonical set. -/
theorem terminalStage {S A p q r D} (h : Data S A p q r D)
    (hLow : ∀ n, 0<n → n≤D → S n → ∃ j, 0<j ∧ j≤r ∧ p j=n)
    (hHigh : ∀ n, D<n → ¬ S n → ¬ A n → ∃ j, 0<j ∧ j≤r ∧ q j=n) :
    ∀ n, Stage S p q r n ↔ ¬ (0<n ∧ n≤D) ∧ ¬ A n := by
  have hpmono (a b : Nat) (hab : a≤b) (hbr : b≤r) : p a≤p b := by
    induction b with
    | zero =>
      have : a=0 := by omega
      subst a
      exact Nat.le_refl _
    | succ b ih =>
      by_cases he : a=b+1
      · subst a
        exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h.pp b (by omega)))
  intro n
  constructor
  · intro hm
    refine ⟨?_,fun ha => stageAvoid h (Nat.le_refl _) ha hm⟩
    rintro ⟨hpos,hnd⟩
    rcases hm with ⟨hs,hz|hp⟩ | ⟨j,hj,hjr,he⟩
    · omega
    · obtain ⟨j,hj,hjr,he⟩ := hLow n hpos hnd hs
      have hh := hpmono j r hjr (Nat.le_refl r)
      omega
    · have hh := h.qbound j hj hjr
      omega
  · rintro ⟨hn,ha⟩
    by_cases hz : n=0
    · exact Or.inl ⟨hz ▸ h.mon.1,Or.inl hz⟩
    · have hnd : D<n := by omega
      by_cases hS : S n
      · have hb : p r≤D := by
          by_cases h0 : r=0
          · rw [h0,h.p0]; omega
          · exact h.pbound r (by omega) (Nat.le_refl _)
        exact Or.inl ⟨hS,Or.inr (by omega)⟩
      · exact Or.inr (hHigh n hnd hS ha)

end SwapOrbit
