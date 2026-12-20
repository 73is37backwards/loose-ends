module

public import problems.ddzs_transitive_saturation.lean.witness

/-! From one-vertex insertions to arbitrary proper extensions. -/

@[expose] public section

/-! Reduction from arbitrary proper order-preserving extensions to one new vertex. -/
namespace TransitiveSaturation

/-- An induced, order-preserving copy with at least one unused ambient vertex.
    Only values of `f` on the source vertex set matter. -/
structure ProperCopy (n m : Nat) (A B : Coloring) where
  f : Nat → Nat
  bounded : ∀ i, i < n → f i < m
  increasing : ∀ i j, i < j → j < n → f i < f j
  preserves : ∀ a b c, a < b → b < c → c < n → B (f a) (f b) (f c) = A a b c
  extra : Nat
  extra_lt : extra < m
  unused : ∀ i, i < n → f i ≠ extra

private theorem cut_exists (f : Nat → Nat) (x n : Nat)
    (inc : ∀ i j, i < j → j < n → f i < f j) (avoid : ∀ i, i < n → f i ≠ x) :
    ∃ g, g ≤ n ∧ (∀ i, i < g → f i < x) ∧ (∀ i, g ≤ i → i < n → x < f i) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega, by omega⟩
  | succ n ih =>
    by_cases h : f n < x
    · refine ⟨n+1, by omega, ?_, by omega⟩
      intro i hi
      by_cases eq : i = n
      · simpa [eq] using h
      · exact Nat.lt_trans (inc i n (by omega) (by omega)) h
    · obtain ⟨g,hg,l,r⟩ := ih (fun i j hl hj => inc i j hl (by omega)) (fun i hi => avoid i (by omega))
      refine ⟨g,by omega,l,?_⟩
      intro i hgi hi
      by_cases eq : i = n
      · subst i
        have hn := avoid n (by omega)
        omega
      · exact r i hgi (by omega)

def insertAt (g : Nat) (f : Nat → Nat) (x j : Nat) :=
  if j < g then f j else if j = g then x else f (j-1)

private theorem insert_skip (g : Nat) (f : Nat → Nat) (x j : Nat) :
    insertAt g f x (skip g j) = f j := by
  by_cases h : j < g
  · simp [insertAt,skip,h]
  · have h' : ¬ j+1 < g := by omega
    have ne : j+1 ≠ g := by omega
    simp [insertAt,skip,h,h',ne]

theorem ProperCopy.restrictOne {n m : Nat} {A B : Coloring} (F : ProperCopy n m A B) :
    ∃ (g : Nat) (D : Coloring) (e : Nat → Nat), g ≤ n ∧ EmbedsAt n g A D ∧
      (∀ i, i < n+1 → e i < m) ∧ (∀ i j, i < j → j < n+1 → e i < e j) ∧
      (∀ a b c, D a b c = B (e a) (e b) (e c)) := by
  obtain ⟨g,hg,l,r⟩ := cut_exists F.f F.extra n F.increasing F.unused
  let e := insertAt g F.f F.extra
  have bounded : ∀ i, i < n+1 → e i < m := by
    intro i hi
    by_cases il : i < g
    · simpa [e,insertAt,il] using F.bounded i (by omega)
    · by_cases eq : i = g
      · simpa [e,insertAt,il,eq] using F.extra_lt
      · simpa [e,insertAt,il,eq] using F.bounded (i-1) (by omega)
  have inc : ∀ i j, i < j → j < n+1 → e i < e j := by
    intro i j hij hj
    by_cases jl : j < g
    · have il : i < g := by omega
      simpa [e,insertAt,il,jl] using F.increasing i j hij (by omega)
    · by_cases je : j = g
      · have il : i < g := by omega
        simpa [e,insertAt,il,jl,je] using l i il
      · have rr := r (j-1) (by omega) (by omega)
        by_cases il : i < g
        · simpa [e,insertAt,il,jl,je] using Nat.lt_trans (l i il) rr
        · by_cases ie : i = g
          · simpa [e,insertAt,il,jl,je,ie] using rr
          · simpa [e,insertAt,il,jl,je,ie] using F.increasing (i-1) (j-1) (by omega) (by omega)
  let D : Coloring := fun a b c => B (e a) (e b) (e c)
  refine ⟨g,D,e,hg,?_,bounded,inc,fun _ _ _ => rfl⟩
  intro a b c hab hbc hc
  simpa [D,e,insert_skip] using F.preserves a b c hab hbc hc

theorem saturated_no_proper_copy {n m : Nat} {A B : Coloring} (hs : Saturated5 n A)
    (F : ProperCopy n m A B) (hT : Tr m B) (hP : Free5 m B) : False := by
  obtain ⟨g,D,e,hg,hE,bounded,inc,eq⟩ := F.restrictOne
  apply hs.2.2 g hg D hE
  · intro a b c d hab hbc hcd hd
    simpa only [eq] using hT _ _ _ _ (inc _ _ hab (by omega)) (inc _ _ hbc (by omega)) (inc _ _ hcd hd) (bounded _ hd)
  · intro a b c d e' hab hbc hcd hde he
    simpa only [eq] using hP _ _ _ _ _ (inc _ _ hab (by omega)) (inc _ _ hbc (by omega))
      (inc _ _ hcd (by omega)) (inc _ _ hde he) (bounded _ he)

/-- In particular, even an extension adding many ordered vertices at once fails. -/
theorem witness_maximal {m : Nat} {B : Coloring} (F : ProperCopy 19 m witness B)
    (hT : Tr m B) : ¬ Free5 m B := saturated_no_proper_copy witness_saturated F hT

end TransitiveSaturation
