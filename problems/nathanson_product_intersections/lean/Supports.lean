module

public import Lean

@[expose] public section
namespace Supports
variable {S : Type}
def Sub (L U : List S) : Prop := ∀ a, a ∈ L → a ∈ U
def Inside (L : List S) (A : S → Prop) : Prop := ∀ a, a ∈ L → A a
def Witness (F : List S → Prop) (A : S → Prop) : Prop := ∃ L, F L ∧ Inside L A
def Comm (F : List S → Prop) : Prop :=
  ∀ A : Nat → S → Prop, (∀ n a, A (n+1) a → A n a) →
    (∀ n, Witness F (A n)) → Witness F (fun a => ∀ n, A n a)
def Covered (F : List S → Prop) : Prop :=
  ∃ ls : List (List S), (∀ L, L ∈ ls → F L) ∧ (∀ U, F U → ∃ L, L ∈ ls ∧ Sub L U)

theorem descending {A : Nat → S → Prop} (hd : ∀ n a, A (n+1) a → A n a)
    (n m : Nat) (hle : n ≤ m) (a : S) (hx : A m a) : A n a := by
  induction m with
  | zero =>
    have : n=0 := by omega
    subst n
    exact hx
  | succ m ih =>
    by_cases h : n=m+1
    · subst n
      exact hx
    · exact ih (by omega) (hd m a hx)

theorem covered_comm {F : List S → Prop} (hc : Covered F) : Comm F := by
  classical
  intro A hd hw
  obtain ⟨ls, hF, hs⟩ := hc
  by_cases target : Witness F (fun a => ∀ n, A n a)
  · exact target
  · have bad : ∀ L ∈ ls, ∃ n, ¬Inside L (A n) := by
      intro L hL
      by_cases hh : ∃ n, ¬Inside L (A n)
      · exact hh
      · exfalso
        apply target
        refine ⟨L, hF L hL, ?_⟩
        intro a ha n
        by_cases han : A n a
        · exact han
        · exact (hh ⟨n, fun hx => han (hx a ha)⟩).elim
    have common : ∀ (ls : List (List S)),
        (∀ L ∈ ls, ∃ n, ¬Inside L (A n)) → ∃ n, ∀ L ∈ ls, ¬Inside L (A n) := by
      intro ls
      induction ls with
      | nil => exact fun _ => ⟨0, by simp⟩
      | cons L ls ih =>
        intro h
        obtain ⟨n, hn⟩ := h L (by simp)
        obtain ⟨m, hm⟩ := ih (fun U hU => h U (by simp [hU]))
        refine ⟨max m n, ?_⟩
        intro U hU hx
        have hmem : U=L ∨ U ∈ ls := by simpa using hU
        rcases hmem with he | he
        · subst U
          exact hn (fun a ha => descending hd n (max m n) (by omega) a (hx a ha))
        · exact hm U he (fun a ha => descending hd m (max m n) (by omega) a (hx a ha))
    obtain ⟨n, hn⟩ := common ls bad
    obtain ⟨U, hU, hUA⟩ := hw n
    obtain ⟨L, hL, hLU⟩ := hs U hU
    exact (hn L hL (fun a ha => hUA a (hLU a ha))).elim

theorem sunflower_obstructs {F : List S → Prop} (core : List S) (P : Nat → List S)
    (hF : ∀ n, F (core ++ P n))
    (hbad : ¬Witness F (fun a => a ∈ core))
    (hd : ∀ i j, i ≠ j → ∀ a, a ∈ P i → a ∉ P j) : ¬Comm F := by
  intro hh
  let A : Nat → S → Prop := fun n a => a ∈ core ∨ ∃ i, n ≤ i ∧ a ∈ P i
  have H := hh A
    (by intro n a h; rcases h with h | ⟨i,hi,ha⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, ha⟩)
    (by intro n; refine ⟨core++P n,hF n,?_⟩
        intro a ha
        rcases List.mem_append.mp ha with hc | hp
        · exact Or.inl hc
        · exact Or.inr ⟨n, Nat.le_refl _, hp⟩)
  apply hbad
  obtain ⟨L,hL,hLA⟩ := H
  refine ⟨L,hL,?_⟩
  intro a ha
  rcases hLA a ha 0 with hc | ⟨i,_,hi⟩
  · exact hc
  · rcases hLA a ha (i+1) with hc | ⟨j,hj,haj⟩
    · exact hc
    · exact (hd i j (by omega) a hi haj).elim

def InfiniteFamily (F : List S → Prop) : Prop :=
  ∀ pool : List (List S), ∃ L, F L ∧ L ∉ pool

def Over (M : List S → Prop) (C : List S) : List S → Prop := fun L => M L ∧ Sub C L

theorem maximalCore {M : List S → Prop} (d : Nat)
    (bound : ∀ L, M L → L.length ≤ d)
    (inf : InfiniteFamily M) :
    ∃ C : List S, C.Nodup ∧ InfiniteFamily (Over M C) ∧
      ∀ a, a ∉ C → ¬InfiniteFamily (Over M (a::C)) := by
  classical
  have aux : ∀ fuel : Nat, ∀ C : List S, C.Nodup → C.length + fuel = d →
      InfiniteFamily (Over M C) →
      ∃ D : List S, D.Nodup ∧ InfiniteFamily (Over M D) ∧
        ∀ a, a ∉ D → ¬InfiniteFamily (Over M (a::D)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro C hn hlen hinf
      refine ⟨C,hn,hinf,?_⟩
      intro a ha he
      obtain ⟨L, ⟨hM,hCL⟩, _⟩ := he []
      have hn' : (a::C).Nodup := List.nodup_cons.mpr ⟨ha,hn⟩
      have hh := hn'.length_le_of_subset hCL
      have hu := bound L hM
      have hl : (a::C).length = C.length+1 := rfl
      omega
    | succ fuel ih =>
      intro C hn hlen hinf
      by_cases he : ∃ a, a ∉ C ∧ InfiniteFamily (Over M (a::C))
      · obtain ⟨a,ha,h₁⟩ := he
        exact ih (a::C) (List.nodup_cons.mpr ⟨ha,hn⟩) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen) h₁
      · exact ⟨C,hn,hinf,fun a ha hf => he ⟨a,ha,hf⟩⟩
  apply aux d [] (by simp) (by simp)
  intro pool
  obtain ⟨L,hL,hP⟩ := inf pool
  exact ⟨L,⟨hL,by intro a ha; simp at ha⟩,hP⟩

theorem finiteFiber_of_not_infinite {F : List S → Prop} (hn : ¬InfiniteFamily F) :
    ∃ pool : List (List S), ∀ L, F L → L ∈ pool := by
  classical
  by_cases h : ∃ pool : List (List S), ∀ L, F L → L ∈ pool
  · exact h
  · exfalso
    apply hn
    intro pool
    by_cases hit : ∃ L, F L ∧ L ∉ pool
    · exact hit
    · exfalso
      apply h
      refine ⟨pool,fun L hF => ?_⟩
      by_cases hm : L ∈ pool
      · exact hm
      · exact (hit ⟨L,hF,hm⟩).elim

theorem finiteBad {M : List S → Prop} {C : List S}
    (maxi : ∀ a, a ∉ C → ¬InfiniteFamily (Over M (a::C))) (ban : List S) :
    ∃ pool : List (List S), ∀ L, Over M C L →
      (∃ a, a ∈ ban ∧ a ∉ C ∧ a ∈ L) → L ∈ pool := by
  classical
  induction ban with
  | nil => exact ⟨[], by simp⟩
  | cons b ban ih =>
    obtain ⟨pool,hp⟩ := ih
    by_cases hb : b ∈ C
    · refine ⟨pool, fun L hL ⟨a,hab,hac,hal⟩ => ?_⟩
      rcases List.mem_cons.mp hab with h | h
      · subst a
        exact (hac hb).elim
      · exact hp L hL ⟨a,h,hac,hal⟩
    · obtain ⟨p,hpb⟩ := finiteFiber_of_not_infinite (maxi b hb)
      refine ⟨p++pool, fun L hL ⟨a,hab,hac,hal⟩ => ?_⟩
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hab with h | h
      · subst a
        exact Or.inl (hpb L ⟨hL.1,fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ hal) (hL.2 v)⟩)
      · exact Or.inr (hp L hL ⟨a,h,hac,hal⟩)

theorem chooseFresh {M : List S → Prop} {C : List S}
    (inf : InfiniteFamily (Over M C))
    (maxi : ∀ a, a ∉ C → ¬InfiniteFamily (Over M (a::C))) (ban : List S) :
    ∃ L, Over M C L ∧ ∀ a, a ∈ ban → a ∉ C → a ∉ L := by
  obtain ⟨pool,hp⟩ := finiteBad maxi ban
  obtain ⟨L,hL,hLP⟩ := inf pool
  exact ⟨L,hL,fun a hab hC hA => hLP (hp L hL ⟨a,hab,hC,hA⟩)⟩

def words (C : List S) : Nat → List (List S)
  | 0 => [[]]
  | n+1 => [] :: C.flatMap (fun a => (words C n).map (fun L => a::L))

theorem mem_words (C L : List S) (d : Nat) (hs : Sub L C) (hl : L.length ≤ d) :
    L ∈ words C d := by
  induction d generalizing L with
  | zero =>
    have hz : L.length=0 := by omega
    have := List.length_eq_zero_iff.mp hz
    subst L
    simp [words]
  | succ d ih =>
    cases L with
    | nil => simp [words]
    | cons a L =>
      have hh := ih L (fun x hx => hs x (by simp [hx])) (by simpa using hl)
      simp only [words, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨a,hs a (by simp),L,hh,rfl⟩

theorem no_core_witness {F M : List S → Prop} {C : List S} {d : Nat}
    (bound : ∀ L, M L → L.length ≤ d)
    (minimal : ∀ L W, M L → F W → Sub W L → Sub L W)
    (inf : InfiniteFamily (Over M C)) :
    ¬Witness F (fun a => a ∈ C) := by
  intro ⟨W,hW,hWC⟩
  obtain ⟨L, ⟨hM,hCL⟩, hL⟩ := inf (words C d)
  have hc : Sub W L := fun a ha => hCL a (hWC a ha)
  have hlw := minimal L W hM hW hc
  exact hL (mem_words C L d (fun a ha => hWC a (hlw a ha)) (bound L hM))


noncomputable def past {M : List S → Prop} {C : List S}
    (fresh : ∀ ban : List S, ∃ L, Over M C L ∧ ∀ a, a ∈ ban → a ∉ C → a ∉ L) :
    Nat → List S
  | 0 => []
  | n+1 => Classical.choose (fresh (past fresh n)) ++ past fresh n

noncomputable def selection {M : List S → Prop} {C : List S}
    (fresh : ∀ ban : List S, ∃ L, Over M C L ∧ ∀ a, a ∈ ban → a ∉ C → a ∉ L)
    (n : Nat) : List S := Classical.choose (fresh (past fresh n))

theorem mem_past {M : List S → Prop} {C : List S}
    (fresh : ∀ ban : List S, ∃ L, Over M C L ∧ ∀ a, a ∈ ban → a ∉ C → a ∉ L) :
    ∀ i j, i < j → Sub (selection fresh i) (past fresh j) := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hlt a ha
    change a ∈ (selection fresh j) ++ past fresh j
    apply List.mem_append.mpr
    by_cases he : i=j
    · subst i
      exact Or.inl ha
    · exact Or.inr (ih (by omega) a ha)

theorem infiniteMinimal_obstructs {F M : List S → Prop} (d : Nat)
    (bound : ∀ L, M L → L.length ≤ d)
    (contained : ∀ L, M L → F L)
    (minimal : ∀ L W, M L → F W → Sub W L → Sub L W)
    (same : ∀ L W, F L → Sub L W → Sub W L → F W)
    (inf : InfiniteFamily M) : ¬Comm F := by
  classical
  obtain ⟨C,_,hinf,hmax⟩ := maximalCore d bound inf
  let fresh := chooseFresh hinf hmax
  let P := fun i => (selection fresh i).filter (fun a => decide (a ∉ C))
  have hm : ∀ i, Over M C (selection fresh i) ∧
      ∀ a, a ∈ past fresh i → a ∉ C → a ∉ selection fresh i :=
    fun i => Classical.choose_spec (fresh (past fresh i))
  have forward : ∀ i a, a ∈ P i → a ∈ selection fresh i ∧ a ∉ C := by
    intro i a ha
    simpa [P, List.mem_filter] using ha
  have disj : ∀ i j, i<j → ∀ a, a ∈ P i → a ∉ P j := by
    intro i j hij a hi hj
    have haj := forward j a hj
    exact (hm j).2 a (mem_past fresh i j hij a (forward i a hi).1) haj.2 haj.1
  refine sunflower_obstructs C P ?_ (no_core_witness bound minimal hinf) ?_
  · intro i
    apply same (selection fresh i) _ (contained _ (hm i).1.1)
    · intro a ha
      apply List.mem_append.mpr
      by_cases hc : a ∈ C
      · exact Or.inl hc
      · exact Or.inr (by simp [P, List.mem_filter, ha, hc])
    · intro a ha
      exact (List.mem_append.mp ha).elim ((hm i).1.2 a) (fun h => (forward i a h).1)
  · intro i j hne a hi hj
    by_cases hij : i<j
    · exact disj i j hij a hi hj
    · exact disj j i (by omega) a hj hi

theorem minimal_iff {F M : List S → Prop} (d : Nat)
    (bound : ∀ L, M L → L.length ≤ d)
    (contained : ∀ L, M L → F L)
    (minimal : ∀ L W, M L → F W → Sub W L → Sub L W)
    (same : ∀ L W, F L → Sub L W → Sub W L → F W)
    (existsMin : ∀ W, F W → ∃ L, M L ∧ Sub L W) :
    Comm F ↔ ∃ pool : List (List S), ∀ L, M L → L ∈ pool := by
  classical
  constructor
  · intro h
    apply finiteFiber_of_not_infinite
    intro hf
    exact infiniteMinimal_obstructs d bound contained minimal same hf h
  · rintro ⟨pool,hp⟩
    apply covered_comm
    let clean := pool.filter (fun L => decide (M L))
    refine ⟨clean, ?_, ?_⟩
    · intro L hl
      have hh : L ∈ pool ∧ M L := by simpa [clean,List.mem_filter] using hl
      exact contained L hh.2
    · intro U hU
      obtain ⟨L,hL,hLU⟩ := existsMin U hU
      exact ⟨L,by simp [clean,List.mem_filter,hp L hL,hL],hLU⟩

end Supports
