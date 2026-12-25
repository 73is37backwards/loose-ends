module

public import problems.freiman_restricted_deficit.lean.PopularDiff

@[expose] public section


namespace FreimanRestricted.Popular
open Finset
open scoped BigOperators

lemma positive_reps_iff (A : Finset ℤ) (s : ℤ) :
    0<reps A s ↔ ∃ a∈A, ∃ b∈A, a+b=s := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨ha,hb⟩ := mem_fiber.mp ha
    exact ⟨a,ha,s-a,hb,by ring⟩
  · rintro ⟨a,ha,b,hb,hs⟩
    exact card_pos.mpr ⟨a, mem_fiber.mpr ⟨ha,show s-a∈A by rwa [show s-a=b by omega]⟩⟩

lemma pad_step (A : Finset ℤ) : ∃ x∉A,
    (∀ s, 0<reps A s → fiber (insert x A) s=fiber A s) ∧
    (∀ s, reps A s=0 → reps (insert x A) s≤2) := by
  let M : ℕ := A.sup Int.natAbs
  let x : ℤ := 3*(M:ℤ)+1
  have hb (a : ℤ) (ha : a∈A) : -(M:ℤ)≤a ∧ a≤(M:ℤ) := by
    have H : a.natAbs≤M := le_sup ha
    omega
  have hx : x∉A := by
    intro H
    have h := hb x H
    dsimp [x] at h
    omega
  refine ⟨x,hx,?_,?_⟩
  · intro s hs
    obtain ⟨c,hc,e,he,hce⟩ := (positive_reps_iff A s).mp hs
    have hcs := hb c hc
    have hes := hb e he
    have hsb : s≤2*(M:ℤ) := by omega
    have hno (a : ℤ) (ha : a∈insert x A) : x+a≠s := by
      intro h
      rcases mem_insert.mp ha with rfl | ha
      · dsimp [x] at h
        omega
      · have haw := hb a ha
        dsimp [x] at h
        omega
    ext a
    simp only [mem_fiber,mem_insert]
    constructor
    · rintro ⟨ha,hsa⟩
      rcases ha with rfl | ha'
      · exfalso
        exact hno (s-x) (mem_insert.mpr hsa) (by ring)
      · rcases hsa with h | h'
        · exfalso
          exact hno a (mem_insert_of_mem ha') (by omega)
        · exact ⟨ha',h'⟩
    · rintro ⟨ha,hsa⟩
      exact ⟨Or.inr ha,Or.inr hsa⟩
  · intro s hs
    have hf : fiber (insert x A) s⊆({x,s-x}:Finset ℤ) := by
      intro a ha
      obtain ⟨ha,hsa⟩ := mem_fiber.mp ha
      rcases mem_insert.mp ha with rfl | ha
      · simp
      · rcases mem_insert.mp hsa with h | h'
        · simp [show a=s-x by omega]
        · exfalso
          have hp : 0<reps A s := (positive_reps_iff A s).mpr ⟨a,ha,s-a,h',by ring⟩
          omega
    have h := card_le_card hf
    rcases card_pair_eq_one_or_two (a:=x) (b:=s-x) with h' | h' <;> unfold reps <;> omega

/-- Add exactly k unused integers, preserving every old nonempty sum fiber;
each previously absent sum then has at most two ordered representations. -/
theorem pad_exact (A : Finset ℤ) (k : ℕ) :
    ∃ B : Finset ℤ, A⊆B ∧ B.card=A.card+k ∧
      (∀ s, 0<reps A s → fiber B s=fiber A s) ∧
      (∀ s, reps A s=0 → reps B s≤2) := by
  induction k with
  | zero =>
    exact ⟨A,subset_rfl,by simp,fun _ _=>rfl,fun _ h=>by omega⟩
  | succ k ih =>
    obtain ⟨B,hAB,hBc,hBpos,hBzero⟩ := ih
    obtain ⟨x,hx,hxpos,hxzero⟩ := pad_step B
    refine ⟨insert x B,hAB.trans (subset_insert _ _),by rw [card_insert_of_notMem hx,hBc]; omega,?_,?_⟩
    · intro s hs
      have h := hBpos s hs
      have hs' : 0<reps B s := by unfold reps at *; rw [h]; exact hs
      exact (hxpos s hs').trans h
    · intro s hs
      by_cases h : 0<reps B s
      · have he := hxpos s h
        have hle := hBzero s hs
        unfold reps at *
        rw [he]
        exact hle
      · exact hxzero s (by omega)

lemma fiberDiff_image (A : Finset ℤ) (s : ℤ) :
    fiberDiff A s=(fiber A s).image (fun a=>2*a-s) := by
  change centerDiffs A s=_
  unfold centerDiffs
  congr 1
  ext a
  simp [reflectedDomain]

lemma pad_popular (A S : Finset ℤ) (hS : IsPopular A S)
    (htop : ∀ s∈S, 2≤reps A s) (n : ℕ) (hn : A.card≤n) :
    ∃ B : Finset ℤ, A⊆B ∧ B.card=n ∧ IsPopular B S ∧ fullDiff B S=fullDiff A S := by
  obtain ⟨B,hAB,hBc,hBpos,hBzero⟩ := pad_exact A (n-A.card)
  refine ⟨B,hAB,by omega,?_,?_⟩
  · intro s hs
    have hpos := (hS s hs).1
    have hrep : reps B s=reps A s := congrArg Finset.card (hBpos s hpos)
    rw [hrep]
    refine ⟨hpos,?_⟩
    intro t ht
    by_cases h : 0<reps A t
    · have hrep' : reps B t=reps A t := congrArg Finset.card (hBpos t h)
      rw [hrep']
      exact (hS s hs).2 t ht
    · exact (hBzero t (by omega)).trans (htop s hs)
  · unfold fullDiff
    apply biUnion_congr rfl
    intro s hs
    rw [fiberDiff_image B,fiberDiff_image A,hBpos s (hS s hs).1]

#print axioms pad_exact
#print axioms pad_popular
end FreimanRestricted.Popular
