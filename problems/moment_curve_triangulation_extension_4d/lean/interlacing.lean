module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

/-! The three-coordinate crossing tests and maximality of the greedy
completion, independent of geometry or the data structures. -/

@[expose] public section

namespace MomentCurve4

structure Tri where
  x : ℕ
  y : ℕ
  z : ℕ
  ordered : x < y ∧ y < z
  deriving DecidableEq

def Before (a b : Tri) : Prop :=
  a.x < b.x ∧ b.x < a.y ∧ a.y < b.y ∧ b.y < a.z ∧ a.z < b.z

def Clash (a b : Tri) : Prop := Before a b ∨ Before b a

theorem clash_comm (a b : Tri) : Clash a b ↔ Clash b a := or_comm

theorem no_clash_self (a : Tri) : ¬ Clash a a := by
  rintro (h | h) <;> exact (lt_irrefl _) h.1

theorem no_clash_same_row {a b : Tri} (h : a.x = b.x) : ¬ Clash a b := by
  rintro (hc | hc) <;> have := hc.1 <;> omega

/-- Only the lower-first-coordinate orientation can be contributed
by a previously processed distinct row. -/
theorem clash_for_past {a b : Tri} (h : a.x ≤ b.x) :
    Clash a b ↔ Before a b := by
  constructor
  · rintro (hp | hp)
    · exact hp
    · exact (not_lt_of_ge h hp.1).elim
  · exact Or.inl

def PastBlocks (S : Finset Tri) (b : Tri) : Prop :=
  ∃ a ∈ S, a.x < b.x ∧ b.x < a.y ∧ a.y < b.y ∧ b.y < a.z ∧ a.z < b.z

def FutureBlocks (M : Finset Tri) (b : Tri) : Prop :=
  ∃ a ∈ M, b.x < a.x ∧ a.x < b.y ∧ b.y < a.y ∧ a.y < b.z ∧ b.z < a.z

noncomputable def pastThreshold (S : Finset Tri) (x y : ℕ) : WithTop ℕ := by
  classical
  exact ((S.filter (fun a => a.x < x ∧ x < a.y ∧ a.y < y ∧ y < a.z)).image Tri.z).min

noncomputable def futureThreshold (M : Finset Tri) (y z : ℕ) : WithBot ℕ := by
  classical
  exact ((M.filter (fun a => a.x < y ∧ y < a.y ∧ a.y < z ∧ z < a.z)).image Tri.x).max

theorem past_threshold_iff (S : Finset Tri) (b : Tri) :
    (b.z : WithTop ℕ) ≤ pastThreshold S b.x b.y ↔ ¬ PastBlocks S b := by
  classical
  unfold pastThreshold
  rw [Finset.le_min_iff]
  constructor
  · intro h
    rintro ⟨a,ha,ha1,ha2,ha3,ha4,ha5⟩
    have le := h a.z (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨ha,ha1,ha2,ha3,ha4⟩,rfl⟩)
    exact (not_lt_of_ge (WithTop.coe_le_coe.mp le)) ha5
  · intro h z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,ha1,ha2,ha3,ha4⟩ := Finset.mem_filter.mp ha
    exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun e => h ⟨a,ha,ha1,ha2,ha3,ha4,e⟩))

theorem future_threshold_iff (M : Finset Tri) (b : Tri) :
    futureThreshold M b.y b.z ≤ (b.x : WithBot ℕ) ↔ ¬ FutureBlocks M b := by
  classical
  unfold futureThreshold
  rw [Finset.max_le_iff]
  constructor
  · intro h
    rintro ⟨a,ha,ha1,ha2,ha3,ha4,ha5⟩
    have le := h a.x (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨ha,ha2,ha3,ha4,ha5⟩,rfl⟩)
    exact (not_lt_of_ge (WithBot.coe_le_coe.mp le)) ha1
  · intro h x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,ha2,ha3,ha4,ha5⟩ := Finset.mem_filter.mp ha
    exact WithBot.coe_le_coe.mpr (le_of_not_gt (fun e => h ⟨a,ha,e,ha2,ha3,ha4,ha5⟩))

/-- The state maintained by one calendar, identified by its right endpoint. -/
noncomputable def activeMin (S : Finset Tri) (x c : ℕ) : WithTop ℕ := by
  classical
  exact ((S.filter (fun a => a.z = c ∧ a.x < x ∧ x < a.y)).image Tri.y).min

theorem active_min_lt (S : Finset Tri) (x c y : ℕ) :
    activeMin S x c < (y : WithTop ℕ) ↔
      ∃ a ∈ S, a.z = c ∧ a.x < x ∧ x < a.y ∧ a.y < y := by
  classical
  unfold activeMin
  constructor
  · intro h
    by_contra hn
    have le : (y : WithTop ℕ) ≤
        ((S.filter (fun a => a.z = c ∧ a.x < x ∧ x < a.y)).image Tri.y).min :=
      Finset.le_min_iff.mpr (by
        intro j hj
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨ha,hc,hax,hxy⟩ := Finset.mem_filter.mp ha
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun z => hn ⟨a,ha,hc,hax,hxy,z⟩)))
    exact (not_le_of_gt h) le
  · rintro ⟨a,ha,hc,hax,hxy,hyy⟩
    exact (Finset.min_le (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨ha,hc,hax,hxy⟩,rfl⟩)).trans_lt (WithTop.coe_lt_coe.mpr hyy)

theorem past_blocks_via_calendar (S : Finset Tri) (b : Tri) :
    PastBlocks S b ↔
      ∃ c, b.y < c ∧ c < b.z ∧ activeMin S b.x c < (b.y : WithTop ℕ) := by
  constructor
  · rintro ⟨a,ha,h1,h2,h3,h4,h5⟩
    exact ⟨a.z,h4,h5,(active_min_lt S b.x a.z b.y).mpr ⟨a,ha,rfl,h1,h2,h3⟩⟩
  · rintro ⟨c,h4,h5,h⟩
    obtain ⟨a,ha,hc,h1,h2,h3⟩ := (active_min_lt S b.x c b.y).mp h
    exact ⟨a,ha,h1,h2,h3,hc.symm ▸ h4,hc.symm ▸ h5⟩

/-- Precompute the largest middle vertex for each first vertex and
possible candidate endpoint. -/
noncomputable def middleMax (M : Finset Tri) (a z : ℕ) : WithBot ℕ := by
  classical
  exact ((M.filter (fun T => T.x = a ∧ T.y < z ∧ z < T.z)).image Tri.y).max

theorem middle_max_gt (M : Finset Tri) (a z y : ℕ) :
    (y : WithBot ℕ) < middleMax M a z ↔
      ∃ T ∈ M, T.x = a ∧ T.y < z ∧ z < T.z ∧ y < T.y := by
  classical
  unfold middleMax
  constructor
  · intro h
    by_contra hn
    have le :
        ((M.filter (fun T => T.x = a ∧ T.y < z ∧ z < T.z)).image Tri.y).max ≤ (y : WithBot ℕ) :=
      Finset.max_le_iff.mpr (by
        intro j hj
        obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hT,ha,hyz,hzz⟩ := Finset.mem_filter.mp hT
        exact WithBot.coe_le_coe.mpr (le_of_not_gt
          (fun v => hn ⟨T,hT,ha,hyz,hzz,v⟩)))
    exact (not_le_of_gt h) le
  · rintro ⟨T,hT,ha,hyz,hzz,hyt⟩
    exact (WithBot.coe_lt_coe.mpr hyt).trans_le (Finset.le_max
      (Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,ha,hyz,hzz⟩,rfl⟩))

theorem future_blocks_via_middle (M : Finset Tri) (b : Tri) :
    FutureBlocks M b ↔
      ∃ a, b.x < a ∧ a < b.y ∧ (b.y : WithBot ℕ) < middleMax M a b.z := by
  constructor
  · rintro ⟨T,hT,h1,h2,h3,h4,h5⟩
    exact ⟨T.x,h1,h2,(middle_max_gt M T.x b.z b.y).mpr ⟨T,hT,rfl,h4,h5,h3⟩⟩
  · rintro ⟨a,h1,h2,h⟩
    obtain ⟨T,hT,ha,h4,h5,h3⟩ := (middle_max_gt M a b.z b.y).mp h
    exact ⟨T,hT,ha.symm ▸ h1,ha.symm ▸ h2,h3,h4,h5⟩

/-- When all earlier mandatory triangles have been retained, the
two computed predicates test compatibility with both sets. -/
theorem split_test (S M : Finset Tri) (b : Tri)
    (earlier : ∀ a ∈ S, a.x ≤ b.x)
    (kept : ∀ a ∈ M, a.x < b.x → a ∈ S) :
    (∃ a ∈ S ∪ M, Clash a b) ↔ PastBlocks S b ∨ FutureBlocks M b := by
  constructor
  · rintro ⟨a,hs,hh⟩
    rcases Finset.mem_union.mp hs with hs | hm
    · exact Or.inl ⟨a,hs,(clash_for_past (earlier a hs)).mp hh⟩
    · rcases hh with hp | hf
      · exact Or.inl ⟨a,kept a hm hp.1,hp⟩
      · exact Or.inr ⟨a,hm,hf⟩
  · rintro (⟨a,h,ha⟩ | ⟨a,h,ha⟩)
    · exact ⟨a,Finset.mem_union_left M h,Or.inl ha⟩
    · exact ⟨a,Finset.mem_union_right S h,Or.inr ha⟩

theorem threshold_test (S M : Finset Tri) (b : Tri)
    (earlier : ∀ a ∈ S, a.x ≤ b.x)
    (kept : ∀ a ∈ M, a.x < b.x → a ∈ S) :
    ((b.z : WithTop ℕ) ≤ pastThreshold S b.x b.y ∧
      futureThreshold M b.y b.z ≤ (b.x : WithBot ℕ)) ↔
      ¬ (∃ a ∈ S ∪ M, Clash a b) := by
  rw [past_threshold_iff,future_threshold_iff,split_test S M b earlier kept,not_or]

def NonClashing (S : Finset Tri) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ Clash a b

noncomputable def add (S : Finset Tri) (a : Tri) : Finset Tri := by
  classical
  exact if ∃ b ∈ S, Clash b a then S else insert a S

theorem subset_add (S : Finset Tri) (a : Tri) : S ⊆ add S a := by
  classical
  unfold add
  split
  · exact fun _ h => h
  · exact Finset.subset_insert _ _

theorem compatible_add {S : Finset Tri} {a : Tri} (ok : NonClashing S) :
    NonClashing (add S a) := by
  classical
  unfold add
  split
  · exact ok
  · rename_i h
    intro b hb c hc hc'
    rcases Finset.mem_insert.mp hb with eb | hb
    · subst b
      rcases Finset.mem_insert.mp hc with ec | hc
      · subst c
        exact no_clash_self a hc'
      · exact h ⟨c,hc,(clash_comm _ _).mp hc'⟩
    · rcases Finset.mem_insert.mp hc with ec | hc
      · subst c
        exact h ⟨b,hb,hc'⟩
      · exact ok b hb c hc hc'

theorem missed_add {S : Finset Tri} {a : Tri} (omitted : a ∉ add S a) :
    ∃ b ∈ S, Clash b a := by
  classical
  unfold add at omitted
  split at omitted
  · assumption
  · exact (omitted (Finset.mem_insert_self _ _)).elim

noncomputable def sweep : List Tri → Finset Tri → Finset Tri
  | [], S => S
  | a :: more, S => sweep more (add S a)

theorem subset_sweep (L : List Tri) (S : Finset Tri) : S ⊆ sweep L S := by
  induction L generalizing S with
  | nil => exact fun _ h => h
  | cons a L ih => exact (subset_add S a).trans (ih (add S a))

theorem compatible_sweep (L : List Tri) {S : Finset Tri} (ok : NonClashing S) :
    NonClashing (sweep L S) := by
  induction L generalizing S with
  | nil => exact ok
  | cons a L ih => exact ih (compatible_add ok)

theorem omitted_sweep (L : List Tri) (S : Finset Tri) {a : Tri} (seen : a ∈ L)
    (miss : a ∉ sweep L S) : ∃ b ∈ sweep L S, Clash b a := by
  induction L generalizing S with
  | nil => simp at seen
  | cons t L ih =>
      rw [sweep] at miss ⊢
      rcases List.mem_cons.mp seen with rfl | seen
      · have na : a ∉ add S a := fun hm => miss (subset_sweep L (add S a) hm)
        obtain ⟨b,hm,hh⟩ := missed_add na
        exact ⟨b,subset_sweep L (add S a) (subset_add S a hm),hh⟩
      · exact ih (add S t) seen miss

/-- Greedy completion includes all mandatory triangles, preserves pairwise
noninterlacing, and certifies maximality among the enumerated candidates. -/
theorem greedy_maximal (L : List Tri) {M : Finset Tri} (ok : NonClashing M) :
    M ⊆ sweep L M ∧ NonClashing (sweep L M) ∧
    ∀ a ∈ L, a ∉ sweep L M → ∃ b ∈ sweep L M, Clash b a :=
  ⟨subset_sweep L M,compatible_sweep L ok,fun _ => omitted_sweep L M⟩

end MomentCurve4

