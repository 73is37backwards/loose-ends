module

public import Lean

@[expose] public section
namespace SwapOrbit

def AddMon (S : Nat → Prop) : Prop :=
  S 0 ∧ ∀ {a b : Nat}, S a → S b → S (a+b)

def Stage (S : Nat → Prop) (p q : Nat → Nat) (i n : Nat) : Prop :=
  (S n ∧ (n=0 ∨ p i<n)) ∨ (∃ j, 0<j ∧ j≤i ∧ q j=n)

structure Data (S A : Nat → Prop) (p q : Nat → Nat) (r D : Nat) : Prop where
  mon : AddMon S
  p0 : p 0=0
  pp : ∀ i, i<r → p i < p (i+1)
  pmem : ∀ i, i<r → S (p (i+1))
  pbound : ∀ i, 0<i → i≤r → p i≤D
  pne : ∀ i n, i<r → p i<n → n<p (i+1) → ¬ S n
  qbound : ∀ i, 0<i → i≤r → D<q i
  qgap : ∀ i, 0<i → i≤r → ¬ S (q i)
  qstrict : ∀ i j, 0<i → i<j → j≤r → q j<q i
  Aoutside : ∀ n, A n → ¬ S n
  Aq : ∀ n i, A n → 0<i → i≤r → n≠q i
  above : ∀ i n, 0<i → i≤r → q i<n → ¬ A n →
    S n ∨ (∃ j, 0<j ∧ j<i ∧ q j=n)

def Conditions (S A : Nat → Prop) (p q : Nat → Nat) (r : Nat) : Prop :=
  (∀ i j, 0<i → i≤r → 0<j → j≤r → ¬ A (q i+q j)) ∧
  (∀ i a, 0<i → i≤r → A a → q i<a → S (a-q i) → a-q i≤p i)

theorem pmin {S A p q r D} (h : Data S A p q r D) (i : Nat) (hi : i<r) :
    ∀ n, 0<n → Stage S p q i n → p (i+1)≤n := by
  intro n hn hs
  rcases hs with ⟨hs,hzero | hgt⟩ | ⟨j,hj,hji,hqj⟩
  · omega
  · by_cases hlt : n<p (i+1)
    · exact False.elim (h.pne i n hi hgt hlt hs)
    · omega
  · have hh := h.qbound j hj (by omega)
    have hp := h.pbound (i+1) (by omega) (by omega)
    omega

theorem stageStep {S A p q r D} (h : Data S A p q r D) (i n : Nat) (hi : i<r) :
    Stage S p q (i+1) n ↔ (Stage S p q i n ∧ n≠p (i+1)) ∨ q (i+1)=n := by
  have hp := h.pp i hi
  constructor
  · intro hn
    rcases hn with ⟨hs,hz|hg⟩ | ⟨j,hj,hji,he⟩
    · have hpos : 0<p (i+1) := by omega
      exact Or.inl ⟨Or.inl ⟨hs,Or.inl hz⟩,by omega⟩
    · exact Or.inl ⟨Or.inl ⟨hs,Or.inr (by omega)⟩,by omega⟩
    · by_cases hj' : j=i+1
      · exact Or.inr (hj' ▸ he)
      · have hq := h.qbound j hj (by omega)
        have hpb := h.pbound (i+1) (by omega) (by omega)
        exact Or.inl ⟨Or.inr ⟨j,hj,by omega,he⟩,by omega⟩
  · intro hn
    rcases hn with ⟨hs,hne⟩ | hq
    · rcases hs with ⟨hs,hz|hg⟩ | ⟨j,hj,hji,he⟩
      · exact Or.inl ⟨hs,Or.inl hz⟩
      · have hm := pmin h i hi n (by omega) (Or.inl ⟨hs,Or.inr hg⟩)
        exact Or.inl ⟨hs,Or.inr (by omega)⟩
      · exact Or.inr ⟨j,hj,by omega,he⟩
    · exact Or.inr ⟨i+1,by omega,by omega,hq⟩

theorem upperMember {S A p q r D} (h : Data S A p q r D)
    {i n : Nat} (hi : 0<i) (hir : i≤r) (hq : q i<n) (ha : ¬ A n) :
    Stage S p q i n := by
  have hD := h.qbound i hi hir
  have hp := h.pbound i hi hir
  rcases h.above i n hi hir hq ha with hs | ⟨j,hj,hji,he⟩
  · exact Or.inl ⟨hs,Or.inr (by omega)⟩
  · exact Or.inr ⟨j,hj,by omega,he⟩

theorem stageAvoid {S A p q r D} (h : Data S A p q r D)
    {i n : Nat} (hi : i≤r) (ha : A n) : ¬ Stage S p q i n := by
  intro hn
  rcases hn with ⟨hs,_⟩ | ⟨j,hj,hji,he⟩
  · exact h.Aoutside n ha hs
  · exact h.Aq n j ha hj (by omega) he.symm

theorem success {S A p q r D} (h : Data S A p q r D) :
    (∀ i, i≤r → AddMon (Stage S p q i)) ↔ Conditions S A p q r := by
  constructor
  · intro hall
    constructor
    · intro i j hip hir hjp hjr ha
      have hqi : Stage S p q r (q i) := Or.inr ⟨i,hip,hir,rfl⟩
      have hqj : Stage S p q r (q j) := Or.inr ⟨j,hjp,hjr,rfl⟩
      exact stageAvoid h (Nat.le_refl r) ha ((hall r (Nat.le_refl r)).2 hqi hqj)
    · intro i a hip hir ha hqa hs
      by_cases hp : a-q i≤p i
      · exact hp
      · have hqi : Stage S p q i (q i) := Or.inr ⟨i,hip,Nat.le_refl i,rfl⟩
        have hother : Stage S p q i (a-q i) := Or.inl ⟨hs,Or.inr (by omega)⟩
        have hsum := (hall i hir).2 hqi hother
        have he : q i+(a-q i)=a := by omega
        exact False.elim (stageAvoid h hir ha (he ▸ hsum))
  · intro hc
    intro i hi
    induction i with
    | zero =>
      have he : ∀ n, Stage S p q 0 n ↔ S n := by
        intro n
        constructor
        · rintro (⟨hs,_⟩ | ⟨j,hj,hj0,_⟩)
          · exact hs
          · omega
        · intro hs
          exact Or.inl ⟨hs,by rw [h.p0]; omega⟩
      exact ⟨(he 0).2 h.mon.1,fun ha hb=>(he _).2 (h.mon.2 ((he _).1 ha) ((he _).1 hb))⟩
    | succ i ih =>
      have hir : i<r := by omega
      have hprev := ih (by omega)
      have hp := h.pp i hir
      have hqpos := h.qbound (i+1) (by omega) hi
      have hpbound := h.pbound (i+1) (by omega) hi
      have hqadd : Stage S p q (i+1) (q (i+1)) := Or.inr ⟨i+1,by omega,by omega,rfl⟩
      have hnew : ∀ n, Stage S p q (i+1) n → Stage S p q (i+1) (q (i+1)+n) := by
        intro n hn
        by_cases hz : n=0
        · simpa [hz] using hqadd
        · apply upperMember h (by omega) hi (by omega)
          intro ha
          rcases hn with ⟨hs,hzero|hgt⟩ | ⟨j,hjp,hji,he⟩
          · exact hz hzero
          · have hh := hc.2 (i+1) (q (i+1)+n) (by omega) hi ha (by omega) (by
              rw [show q (i+1)+n-q (i+1)=n by omega]; exact hs)
            omega
          · have hh := hc.1 (i+1) j (by omega) hi hjp (by omega)
            exact hh (he.symm ▸ ha)
      constructor
      · exact (stageStep h i 0 hir).2 (Or.inl ⟨hprev.1,by omega⟩)
      · intro a b ha hb
        rcases (stageStep h i a hir).1 ha with ⟨ha,hane⟩|he
        · rcases (stageStep h i b hir).1 hb with ⟨hb,hbne⟩|he
          · apply (stageStep h i (a+b) hir).2
            refine Or.inl ⟨hprev.2 ha hb,?_⟩
            intro eq
            by_cases hz : a=0
            · exact hbne (by omega)
            · have hmin := pmin h i hir a (by omega) ha
              omega
          · subst b
            rw [Nat.add_comm a (q (i+1))]
            exact hnew _ ((stageStep h i a hir).2 (Or.inl ⟨ha,hane⟩))
        · subst a
          exact hnew _ hb

end SwapOrbit
