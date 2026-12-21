module

public import problems.prime_tournament_blowup_saturation.lean.core
public import Mathlib.Logic.Relation

/-! Prime quotient of a finite strong tournament via proper module contraction. -/

@[expose] public section

namespace OrientedBlowup

variable {V I J : Type*}

def Strong (Q : I → I → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen Q x y

def Partition.comp {A : V → V → Prop} {Q : I → I → Prop} {R : J → J → Prop}
    (P : Partition A Q) (S : Partition Q R) : Partition A R where
  label := S.label ∘ P.label
  onto := S.onto.comp P.onto
  cross x y h := by
    have h' : P.label x ≠ P.label y := fun e => h (congrArg S.label e)
    exact (P.cross x y h').trans (S.cross _ _ h)

theorem Partition.push_reach {A : V → V → Prop} {Q : I → I → Prop}
    (P : Partition A Q) {x y : V} (h : Relation.ReflTransGen A x y) :
    Relation.ReflTransGen Q (P.label x) (P.label y) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    by_cases h' : P.label a = P.label b
    · exact h' ▸ ih
    · exact ih.tail ((P.cross _ _ h').mp hab)

theorem Partition.strong {A : V → V → Prop} {Q : I → I → Prop}
    (P : Partition A Q) (h : Strong A) : Strong Q := by
  intro i j
  obtain ⟨x, rfl⟩ := P.onto i
  obtain ⟨y, rfl⟩ := P.onto j
  exact P.push_reach (h x y)

/-- A strong tournament with two distinct points has at least three. -/
theorem Tournament.strong_card_ge_three [Fintype I] {Q : I → I → Prop}
    (hQ : Tournament Q) (hS : Strong Q) {a b : I} (hne : a ≠ b) :
    3 ≤ Fintype.card I := by
  classical
  have third : ∀ {i j}, i ≠ j → Q i j → ∃ k, k ≠ i ∧ k ≠ j := by
    intro i j hij h
    rcases (hS j i).cases_head with e | ⟨k, hk, _⟩
    · exact (hij e.symm).elim
    · refine ⟨k, ?_, ?_⟩
      · rintro rfl
        exact hQ.1.2 _ _ h hk
      · rintro rfl
        exact hQ.1.1 _ hk
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    rcases hQ.2 a b hne with h | h
    · exact third hne h
    · obtain ⟨k, hkb, hka⟩ := third hne.symm h
      exact ⟨k, hka, hkb⟩
  have h₁ : a ∉ ({b} : Finset I) := by simpa
  have h₂ : c ∉ insert a ({b} : Finset I) := by simp [hca, hcb]
  simpa only [Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁,
    Finset.card_singleton] using Finset.card_le_univ (insert c (insert a ({b} : Finset I)))

abbrev ModuleIndex (M : Set I) := Option {i // i ∉ M}

noncomputable def moduleLabel (M : Set I) (i : I) : ModuleIndex M := by
  classical
  exact if h : i ∈ M then none else some ⟨i, h⟩

theorem moduleLabel_mem {M : Set I} {i : I} (h : i ∈ M) :
    moduleLabel M i = none := by
  classical
  simp [moduleLabel, h]

theorem moduleLabel_notMem {M : Set I} {i : I} (h : i ∉ M) :
    moduleLabel M i = some ⟨i, h⟩ := by
  classical
  simp [moduleLabel, h]

def moduleRep (M : Set I) (m : I) : ModuleIndex M → I
  | none => m
  | some i => i.1

def moduleQuot (Q : I → I → Prop) (M : Set I) (m : I) (i j : ModuleIndex M) : Prop :=
  i ≠ j ∧ Q (moduleRep M m i) (moduleRep M m j)

theorem moduleRep_rightInverse {M : Set I} {m : I} (hm : m ∈ M) :
    Function.RightInverse (moduleRep M m) (moduleLabel M) := by
  intro i
  cases i with
  | none => exact moduleLabel_mem hm
  | some i => exact moduleLabel_notMem i.2

theorem Tournament.moduleQuot {Q : I → I → Prop} (hQ : Tournament Q)
    {M : Set I} {m : I} (hm : m ∈ M) : Tournament (moduleQuot Q M m) := by
  refine ⟨⟨fun i h => h.1 rfl, fun i j h h' => hQ.1.2 _ _ h.2 h'.2⟩, ?_⟩
  intro i j hij
  have hh : moduleRep M m i ≠ moduleRep M m j :=
    fun e => hij ((moduleRep_rightInverse hm).injective e)
  rcases hQ.2 _ _ hh with h | h
  · exact Or.inl ⟨hij, h⟩
  · exact Or.inr ⟨hij.symm, h⟩

theorem module_cross {Q : I → I → Prop} (hQ : Tournament Q) {M : Set I}
    (hM : IsModule Q M) {m : I} (hm : m ∈ M) {x y : I}
    (h : moduleLabel M x ≠ moduleLabel M y) :
    Q x y ↔ moduleQuot Q M m (moduleLabel M x) (moduleLabel M y) := by
  classical
  have dual : ∀ x y, x ≠ y → (Q x y ↔ ¬ Q y x) := by
    intro i j e
    exact ⟨hQ.1.2 i j, fun k => (hQ.2 i j e).resolve_right k⟩
  have er : Q x y ↔ Q (moduleRep M m (moduleLabel M x))
      (moduleRep M m (moduleLabel M y)) := by
    by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
    · exact (h ((moduleLabel_mem hx).trans (moduleLabel_mem hy).symm)).elim
    · rw [moduleLabel_mem hx, moduleLabel_notMem hy]
      change Q x y ↔ Q m y
      rw [dual x y (fun e => hy (e ▸ hx)), dual m y (fun e => hy (e ▸ hm)),
        hM y hy x hx m hm]
    · rw [moduleLabel_notMem hx, moduleLabel_mem hy]
      exact hM x hx y hy m hm
    · rw [moduleLabel_notMem hx, moduleLabel_notMem hy]
      rfl
  exact er.trans ⟨fun h' => ⟨h, h'⟩, And.right⟩

noncomputable def contractModule {Q : I → I → Prop} (hQ : Tournament Q) {M : Set I}
    (hM : IsModule Q M) {m : I} (hm : m ∈ M) :
    Partition Q (moduleQuot Q M m) where
  label := moduleLabel M
  onto := (moduleRep_rightInverse hm).surjective
  cross _ _ := module_cross hQ hM hm

theorem contractModule_smaller [Fintype I] {M : Set I}
    [Fintype {i // i ∉ M}] {a b : I} (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    Fintype.card (ModuleIndex M) < Fintype.card I :=
  Fintype.card_lt_of_surjective_not_injective (moduleLabel M)
    (moduleRep_rightInverse ha).surjective
    (fun h => hne (h ((moduleLabel_mem ha).trans (moduleLabel_mem hb).symm)))

theorem contractModule_strong_card_ge_three {M : Set I} [Fintype {i // i ∉ M}]
    {Q : I → I → Prop} (hQ : Tournament Q) (hS : Strong Q)
    (hM : IsModule Q M) {m z : I} (hm : m ∈ M) (hz : z ∉ M) :
    3 ≤ Fintype.card (ModuleIndex M) :=
  (hQ.moduleQuot hm).strong_card_ge_three ((contractModule hQ hM hm).strong hS)
    (show (none : ModuleIndex M) ≠ some ⟨z, hz⟩ from by simp)

def equivPartition (Q : I → I → Prop) (e : I ≃ J) :
    Partition Q (fun i j => Q (e.symm i) (e.symm j)) where
  label := e
  onto := e.surjective
  cross _ _ _ := by simp

theorem Tournament.equiv {Q : I → I → Prop} (hQ : Tournament Q) (e : I ≃ J) :
    Tournament (fun i j => Q (e.symm i) (e.symm j)) :=
  ⟨⟨fun i => hQ.1.1 (e.symm i), fun i j => hQ.1.2 (e.symm i) (e.symm j)⟩,
    fun i j h => hQ.2 (e.symm i) (e.symm j) (fun h' => h (e.symm.injective h'))⟩

/-- Noncanonical prime quotient of a finite strong tournament. -/
theorem Tournament.exists_prime_strong_partition [Fintype V] {A : V → V → Prop}
    (hA : Tournament A) (hs : Strong A) (hV : 3 ≤ Fintype.card V) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ Q : Fin n → Fin n → Prop,
      Tournament Q ∧ Strong Q ∧ IsPrime Q ∧ Nonempty (Partition A Q) := by
  classical
  let Good (n : ℕ) := 3 ≤ n ∧ ∃ Q : Fin n → Fin n → Prop,
    Tournament Q ∧ Strong Q ∧ Nonempty (Partition A Q)
  have ex : ∃ n, Good n := by
    let e := Fintype.equivFin V
    exact ⟨Fintype.card V, hV, _, hA.equiv e, (equivPartition A e).strong hs,
      ⟨equivPartition A e⟩⟩
  obtain ⟨hmin, Q, hQ, hQS, ⟨P⟩⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hmin, Q, hQ, hQS, ?_, ⟨P⟩⟩
  intro M hM
  by_contra hn
  push Not at hn
  obtain ⟨a, ha, b, hb, hab⟩ := hn.1
  have hout : ∃ z, z ∉ M := by
    by_contra k
    push Not at k
    exact hn.2 (Set.eq_univ_of_forall k)
  obtain ⟨z, hz⟩ := hout
  let f := contractModule hQ hM ha
  have hsml := contractModule_smaller ha hb hab
  have hlrg := contractModule_strong_card_ge_three hQ hQS hM ha hz
  let e := Fintype.equivFin (ModuleIndex M)
  let g := equivPartition (OrientedBlowup.moduleQuot Q M a) e
  have hnew : Good (Fintype.card (ModuleIndex M)) :=
    ⟨hlrg, _, (hQ.moduleQuot ha).equiv e, (f.comp g).strong hQS, ⟨P.comp (f.comp g)⟩⟩
  exact (Nat.find_min ex (by simpa using hsml)) hnew


/-- Distinct fibres let the first and last vertices of a lifted path be fixed. -/
theorem Partition.lift_reach_of_ne {A : V → V → Prop} {Q : I → I → Prop}
    (P : Partition A Q) (hQ : ∀ i, ¬ Q i i) {i j : I}
    (h : Relation.ReflTransGen Q i j) :
    ∀ x y, P.label x = i → P.label y = j → i ≠ j →
      Relation.ReflTransGen A x y := by
  induction h with
  | refl => exact fun _ _ _ _ h' => (h' rfl).elim
  | @tail a b _ hab ih =>
    intro x y hx hy hij
    by_cases hia : i = a
    · have hxy : P.label x ≠ P.label y := fun he => hij (hx.symm.trans (he.trans hy))
      exact .single ((P.cross x y hxy).mpr (by rwa [hx, hy, hia]))
    · obtain ⟨z, hz⟩ := P.onto a
      have hzy : P.label z ≠ P.label y := by
        rw [hz, hy]
        rintro rfl
        exact hQ _ hab
      exact (ih x z hx hz hia).tail ((P.cross z y hzy).mpr (by rwa [hz, hy]))

/-- A nontrivial strongly connected quotient makes the whole relation strong,
  regardless of the arcs inside each fibre. -/
theorem Partition.strong_of_strong [Nontrivial I]
    {A : V → V → Prop} {Q : I → I → Prop} (P : Partition A Q)
    (hQ : ∀ i, ¬ Q i i) (h : Strong Q) : Strong A := by
  intro x y
  by_cases e : P.label x = P.label y
  · obtain ⟨j, hj⟩ := exists_ne (P.label x)
    obtain ⟨z, hz⟩ := P.onto j
    have h₁ := P.lift_reach_of_ne hQ (h (P.label x) j) x z rfl hz hj.symm
    have h₂ := P.lift_reach_of_ne hQ (h j (P.label y)) z y hz rfl (by rwa [← e])
    exact h₁.trans h₂
  · exact P.lift_reach_of_ne hQ (h _ _) x y rfl rfl e

theorem Tournament.mixed_of_strong [Nontrivial I] {Q : I → I → Prop}
    (hQ : Tournament Q) (h : Strong Q) : MixedIncidence Q := by
  intro i
  obtain ⟨a, ha⟩ := exists_ne i
  obtain ⟨j, hj, _⟩ := ((h i a).cases_head).resolve_left ha.symm
  obtain ⟨k, _, hk⟩ := ((h a i).cases_tail).resolve_left ha.symm
  refine ⟨j, k, ?_, ?_, hj, hQ.1.2 k i hk⟩
  · rintro rfl
    exact hQ.1.1 _ hj
  · rintro rfl
    exact hQ.1.1 _ hk


end OrientedBlowup
