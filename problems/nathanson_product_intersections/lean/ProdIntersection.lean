module


public import Lean

@[expose] public section
namespace ProductIntersection
variable {α : Type}

def prod (mul : α → α → α) : List α → Option α
  | [] => none
  | [a] => some a
  | a::b::t => (prod mul (b::t)).map (mul a)

def PairFinite (mul : α → α → α) (z : α) : Prop :=
  ∃ L : List (α × α), ∀ a b, mul a b = z → (a,b) ∈ L

def TupleFinite (mul : α → α → α) (h : Nat) (z : α) : Prop :=
  ∃ L : List (List α), ∀ l, l.length=h → prod mul l=some z → l∈L

theorem finite_tuples_of_pairs (mul : α → α → α)
    (hf : ∀ z, PairFinite mul z) (h : Nat) (z : α) :
    TupleFinite mul h z := by
  classical
  induction h generalizing z with
  | zero =>
    refine ⟨[],?_⟩
    intro l hl hp
    cases l with
    | nil => simp [prod] at hp
    | cons hd tl => simp at hl
  | succ h ih =>
    cases h with
    | zero =>
      refine ⟨[[z]],?_⟩
      intro l hl hp
      cases l with
      | nil => simp at hl
      | cons hd tl =>
        cases tl with
        | nil =>
          simp [prod] at hp
          simp [hp]
        | cons a t => simp at hl
    | succ h =>
      obtain ⟨P,hP⟩ := hf z
      let F : α → List (List α) := fun b => Classical.choose (ih b)
      have hF (b : α) := Classical.choose_spec (ih b)
      refine ⟨P.flatMap (fun p => (F p.2).map (List.cons p.1)),?_⟩
      intro l hl hp
      cases l with
      | nil => simp at hl
      | cons a l =>
        cases l with
        | nil => simp at hl
        | cons b tl =>
          have hl' : (b::tl).length = h+1 := by simp at hl ⊢; omega
          cases he : prod mul (b::tl) with
          | none => simp [prod,he] at hp
          | some v =>
            have hm : mul a v = z := by simpa [prod,he] using hp
            apply List.mem_flatMap.mpr
            refine ⟨(a,v),hP a v hm,?_⟩
            apply List.mem_map.mpr
            exact ⟨b::tl,hF v (b::tl) hl' he,rfl⟩

theorem infinite_pairs_of_infinite_tuples (mul : α → α → α)
    (h : Nat) (z : α) (hinf : ¬TupleFinite mul h z) :
    ∃ x, ¬PairFinite mul x := by
  classical
  apply Classical.byContradiction
  intro hn
  have hf : ∀ x, PairFinite mul x := by
    intro x
    apply Classical.byContradiction
    intro hh
    exact hn ⟨x,hh⟩
  exact hinf (finite_tuples_of_pairs mul hf h z)

variable (mul : α → α → α)
def LeftCancel : Prop := ∀ a b c, mul a b=mul a c → b=c
def RightCancel : Prop := ∀ a b c, mul b a=mul c a → b=c

theorem fresh_pair (hl : LeftCancel mul) (hr : RightCancel mul)
    (z : α) (hi : ¬PairFinite mul z) (F : List α) :
    ∃ a b, mul a b=z ∧ a∉F ∧ b∉F := by
  classical
  have H1 (a : α) : ∃ b, ∀ b', mul a b'=z → b'=b := by
    by_cases h : ∃ b, mul a b=z
    · obtain ⟨b,hb⟩ := h
      exact ⟨b,fun b' hb' => hl a b' b (hb'.trans hb.symm)⟩
    · exact ⟨z,fun b hb => (h ⟨b,hb⟩).elim⟩
  have H2 (b : α) : ∃ a, ∀ a', mul a' b=z → a'=a := by
    by_cases h : ∃ a, mul a b=z
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun a' ha' => hr b a' a (ha'.trans ha.symm)⟩
    · exact ⟨z,fun a ha => (h ⟨a,ha⟩).elim⟩
  let f : α → α := fun a => Classical.choose (H1 a)
  let g : α → α := fun b => Classical.choose (H2 b)
  apply Classical.byContradiction
  intro hn
  apply hi
  refine ⟨F.flatMap (fun a => [(a,f a),(g a,a)]),?_⟩
  intro a b hab
  by_cases ha : a ∈ F
  · have hb : b=f a := Classical.choose_spec (H1 a) b hab
    subst b
    exact List.mem_flatMap.mpr ⟨a,ha,by simp⟩
  · have hb : b∈F := by
      apply Classical.byContradiction
      intro hb
      exact hn ⟨a,b,hab,ha,hb⟩
    have hc : a=g b := Classical.choose_spec (H2 b) a hab
    subst a
    exact List.mem_flatMap.mpr ⟨b,hb,by simp⟩

noncomputable def pick (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (F : List α) : α×α :=
  let a := Classical.choose (fresh_pair mul hl hr z hi F)
  let b := Classical.choose (Classical.choose_spec (fresh_pair mul hl hr z hi F))
  (a,b)

theorem pick_spec (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (F : List α) :
    mul (pick mul z hl hr hi F).1 (pick mul z hl hr hi F).2=z ∧
    (pick mul z hl hr hi F).1∉F ∧ (pick mul z hl hr hi F).2∉F :=
  Classical.choose_spec (Classical.choose_spec (fresh_pair mul hl hr z hi F))

noncomputable def used (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) : Nat → List α
  | 0 => []
  | n+1 => let F := used z hl hr hi n
           let p := pick mul z hl hr hi F
           p.1::p.2::F

noncomputable def pair (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (n : Nat) : α×α :=
  pick mul z hl hr hi (used mul z hl hr hi n)

theorem used_mono (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (m n : Nat) (hmn : m≤n) :
    ∀ x∈used mul z hl hr hi m, x∈used mul z hl hr hi n := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m
    exact fun x hx => hx
  | succ n ih =>
    by_cases hm : m=n+1
    · subst m
      exact fun x hx => hx
    · intro x hx
      have hh := ih (by omega) x hx
      simp only [used,List.mem_cons]
      exact Or.inr (Or.inr hh)
      
theorem pair_old (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (m n : Nat) (hmn : m<n) (x : α)
    (hx : x=(pair mul z hl hr hi m).1 ∨ x=(pair mul z hl hr hi m).2) :
    x∈used mul z hl hr hi n := by
  apply used_mono mul z hl hr hi (m+1) n (by omega)
  simp only [used,List.mem_cons]
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem pair_fresh (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (n : Nat) (x : α)
    (hx : x=(pair mul z hl hr hi n).1 ∨ x=(pair mul z hl hr hi n).2) :
    x∉used mul z hl hr hi n := by
  have hh := pick_spec mul z hl hr hi (used mul z hl hr hi n)
  rcases hx with rfl | rfl
  · exact hh.2.1
  · exact hh.2.2

def Tail (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) (n : Nat) (x : α) : Prop :=
  ∃ m, n≤m ∧ (x=(pair mul z hl hr hi m).1 ∨ x=(pair mul z hl hr hi m).2)

theorem tail_result (z : α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hi : ¬PairFinite mul z) :
    (∀ n x, Tail mul z hl hr hi (n+1) x → Tail mul z hl hr hi n x) ∧
    (∀ n, ∃ x, Tail mul z hl hr hi n x ∧ ¬Tail mul z hl hr hi (n+1) x) ∧
    (∀ x, ¬∀ n, Tail mul z hl hr hi n x) ∧
    (∀ n, ∃ a b, Tail mul z hl hr hi n a ∧ Tail mul z hl hr hi n b ∧ mul a b = z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro n x ⟨m,hm,hx⟩
    exact ⟨m,by omega,hx⟩
  · intro n
    let x := (pair mul z hl hr hi n).1
    refine ⟨x,⟨n,by omega,Or.inl rfl⟩,?_⟩
    rintro ⟨m,hm,hx⟩
    exact pair_fresh mul z hl hr hi m x hx
      (pair_old mul z hl hr hi n m (by omega) x (Or.inl rfl))
  · intro x ha
    obtain ⟨n,_,hn⟩ := ha 0
    obtain ⟨m,hm,hx⟩ := ha (n+1)
    exact pair_fresh mul z hl hr hi m x hx
      (pair_old mul z hl hr hi n m (by omega) x hn)
  · intro n
    exact ⟨(pair mul z hl hr hi n).1,(pair mul z hl hr hi n).2,
      ⟨n,by omega,Or.inl rfl⟩,⟨n,by omega,Or.inr rfl⟩,
      (pick_spec mul z hl hr hi (used mul z hl hr hi n)).1⟩

end ProductIntersection


namespace ProductIntersection
variable {α : Type}
def Good (mul : α→α→α) (h : Nat) (z : α) (A : α→Prop) (l : List α) : Prop :=
  l.length=h ∧ prod mul l=some z ∧ ∀ x∈l, A x

def HasProduct (mul : α→α→α) (h : Nat) (z : α) (A : α→Prop) : Prop :=
  ∃ l, Good mul h z A l

def Descending (A : Nat→α→Prop) : Prop :=
  ∀ m n, m≤n → ∀ x, A n x → A m x

def AsymStrict (A : Nat→α→Prop) : Prop :=
  ∀ n, ∃ m, n<m ∧ ∃ x, A n x ∧ ¬A m x

def CommAt (mul : α→α→α) (h : Nat) : Prop :=
  ∀ A : Nat→α→Prop, Descending A → AsymStrict A → ∀ z,
    (∀ n, HasProduct mul h z (A n)) → HasProduct mul h z (fun x => ∀ n, A n x)

theorem good_mono {mul : α→α→α} {h z} {A : Nat→α→Prop}
    (hm : Descending A) {m n} (hmn : m≤n) {l} (hg : Good mul h z (A n) l) :
    Good mul h z (A m) l :=
  ⟨hg.1,hg.2.1,fun x hx => hm m n hmn x (hg.2.2 x hx)⟩

theorem finite_exclude (mul : α→α→α) (h : Nat) (z : α) (A : Nat→α→Prop)
    (hm : Descending A) (L : List (List α))
    (hf : ∀ l∈L, ∃ n, ¬Good mul h z (A n) l) :
    ∃ n, ∀ l∈L, ¬Good mul h z (A n) l := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons l L ih =>
    obtain ⟨i,hi⟩ := hf l (by simp)
    obtain ⟨j,hj⟩ := ih (fun t ht => hf t (by simp [ht]))
    refine ⟨max i j,?_⟩
    intro t ht hg
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hi (good_mono hm (Nat.le_max_left _ _) hg)
    · exact hj t ht (good_mono hm (Nat.le_max_right _ _) hg)

theorem finite_tuple_comm (mul : α→α→α) (h : Nat) (hf : ∀ z, TupleFinite mul h z) :
    CommAt mul h := by
  classical
  intro A hm hs z hz
  obtain ⟨L,hL⟩ := hf z
  apply Classical.byContradiction
  intro hn
  have he (l : List α) : ∃ n, ¬Good mul h z (A n) l := by
    apply Classical.byContradiction
    intro he
    have hg (n : Nat) : Good mul h z (A n) l := by
      apply Classical.byContradiction
      intro hx
      exact he ⟨n,hx⟩
    exact hn ⟨l,(hg 0).1,(hg 0).2.1,fun x hx n => (hg n).2.2 x hx⟩
  obtain ⟨n,hex⟩ := finite_exclude mul h z A hm L (fun l _ => he l)
  obtain ⟨l,hl⟩ := hz n
  exact hex l (hL l hl.1 hl.2.1) hl

theorem pairs_finite_of_comm2 (mul : α→α→α) (hl : LeftCancel mul) (hr : RightCancel mul)
    (hc : CommAt mul 2) : ∀ z, PairFinite mul z := by
  classical
  intro z
  apply Classical.byContradiction
  intro hi
  let A := Tail mul z hl hr hi
  have ht := tail_result mul z hl hr hi
  have hm : Descending A := by
    rintro m n hmn x ⟨j,hj,hx⟩
    exact ⟨j,by omega,hx⟩
  have hs : AsymStrict A := by
    intro n
    exact ⟨n+1,by omega,ht.2.1 n⟩
  have hz (n : Nat) : HasProduct mul 2 z (A n) := by
    obtain ⟨a,b,ha,hb,hab⟩ := ht.2.2.2 n
    refine ⟨[a,b],rfl,by simp [prod,hab],?_⟩
    intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact hb
  obtain ⟨l,hl'⟩ := hc A hm hs z hz
  have hn := hl'.1
  cases l with
  | nil => simp at hn
  | cons a t =>
    exact ht.2.2.1 a (hl'.2.2 a (by simp))

theorem cancellative_equivalence (mul : α→α→α) (hl : LeftCancel mul) (hr : RightCancel mul) :
    ((∀ h, CommAt mul h) ↔ CommAt mul 2) ∧
    (CommAt mul 2 ↔ ∀ z, PairFinite mul z) ∧
    ((∀ z, PairFinite mul z) ↔ ∀ h z, TupleFinite mul h z) := by
  have p2 := pairs_finite_of_comm2 mul hl hr
  have pf (hp : ∀ z, PairFinite mul z) : ∀ h, CommAt mul h :=
    fun h => finite_tuple_comm mul h (finite_tuples_of_pairs mul hp h)
  refine ⟨⟨fun h=>h 2,fun h=>pf (p2 h)⟩,
    ⟨p2,fun h=>pf h 2⟩,⟨finite_tuples_of_pairs mul,?_⟩⟩
  intro ht z
  obtain ⟨L,hL⟩ := ht 2 z
  let extract : List α → List (α×α) := fun l =>
    match l with
    | [a,b] => [(a,b)]
    | _ => []
  refine ⟨L.flatMap extract,?_⟩
  intro a b hab
  exact List.mem_flatMap.mpr ⟨[a,b],hL [a,b] rfl (by simp [prod,hab]),by simp [extract]⟩

end ProductIntersection
