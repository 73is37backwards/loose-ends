module

public import problems.eberhard_nonschurian_cameron.lean.Blocks

@[expose] public section

set_option warningAsError true

namespace Cameron.Blocks
open Cameron.Signed
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A coordinate permutation fixing every cell of the original orbit partition. -/
def OldStrong (p : Equiv.Perm (Fin 4 × α)) : Prop := ∀ w : Wrd α, Related w (w ∘ p)

/-- Two points in a two-letter word are marked with the second letter. -/
def twoMark (a b : α) (s t : Fin 4 × α) : Wrd α := fun z => if z=s ∨ z=t then b else a

omit [Fintype α] in
private theorem twoMark_iff (a b : α) (hab : a ≠ b) (s t z : Fin 4 × α) :
    twoMark a b s t z = b ↔ z=s ∨ z=t := by
  by_cases h : z=s ∨ z=t <;> simp [twoMark,h,hab]

/-- A strong automorphism recovers the physical four-block equivalence, using
only words with two marked positions. -/
theorem oldStrong_block_eq (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b : α) (hab : a ≠ b) (s t : Fin 4 × α) :
    (p s).1=(p t).1 ↔ s.1=t.1 := by
  by_cases hst : s=t
  · simp [hst]
  let w := twoMark a b (p s) (p t)
  obtain ⟨m, _, hm⟩ := hp w
  have hs : w (m.place s) = b := by
    have he := congrFun hm s
    change w (p s) = w (m.place s) at he
    rw [← he]
    simp [w,twoMark]
  have ht : w (m.place t) = b := by
    have he := congrFun hm t
    change w (p t) = w (m.place t) at he
    rw [← he]
    simp [w,twoMark]
  have hs' := (twoMark_iff a b hab (p s) (p t) (m.place s)).mp hs
  have ht' := (twoMark_iff a b hab (p s) (p t) (m.place t)).mp ht
  have hdistinct : m.place s ≠ m.place t := fun h => hst (m.place.injective h)
  have hmove : (m.place s).1=(m.place t).1 ↔ s.1=t.1 := by
    have hrot : ∀ i j k : Fin 4, i-k=j-k ↔ i=j := by decide
    exact hrot _ _ _
  rcases hs' with hs'|hs' <;> rcases ht' with ht'|ht'
  · exact False.elim (hdistinct (hs'.trans ht'.symm))
  · rwa [hs', ht'] at hmove
  · rw [hs', ht'] at hmove
    exact ⟨fun h => hmove.mp h.symm, fun h => (hmove.mpr h).symm⟩
  · exact False.elim (hdistinct (hs'.trans ht'.symm))

/-- Once block equivalence is recovered, the first coordinate is independent
of the chosen internal coordinate. -/
theorem oldStrong_first_independent (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b : α) (hab : a ≠ b) (k : Fin 4) (i j : α) :
    (p (k,i)).1 = (p (k,j)).1 :=
  (oldStrong_block_eq p hp a b hab _ _).mpr rfl

/-- Every input block is mapped ONTO its output block. -/
theorem oldStrong_range_block (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b : α) (hab : a ≠ b) (w : Wrd α) (k : Fin 4) :
    Set.range (fun i => w (p (k,i))) = Set.range (fun i => w ((p (k,a)).1,i)) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨(p (k,i)).2,?_⟩
    change w ((p (k,a)).1,(p (k,i)).2) = w (p (k,i))
    exact congrArg w (Prod.ext (oldStrong_first_independent p hp a b hab k a i) rfl)
  · rintro ⟨i,rfl⟩
    let t := p.symm ((p (k,a)).1,i)
    have ht : p t = ((p (k,a)).1,i) := p.apply_symm_apply _
    have hfst : t.1=k := (oldStrong_block_eq p hp a b hab t (k,a)).mp (by rw [ht])
    refine ⟨t.2,?_⟩
    have he : (k,t.2)=t := Prod.ext hfst.symm rfl
    change w (p (k,t.2)) = w ((p (k,a)).1,i)
    rw [he,ht]

/-- Decorate the four blocks by distinct sets of letters, using three constants
and a genuinely mixed block. This requires at least three letters. -/
def blockDeco (a b c : α) : Wrd α := fun z =>
  if z.1=0 then a else if z.1=1 then b else if z.1=2 then c else if z.2=a then b else a

omit [Fintype α] in
private theorem deco_contains_a (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (k : Fin 4) :
    a ∈ Set.range (fun i => blockDeco a b c (k,i)) ↔ k=0 ∨ k=3 := by
  have hnon : Nonempty α := ⟨a⟩
  fin_cases k
  · simp [blockDeco]
  · simp [blockDeco,hab]
  · simp [blockDeco,hac]
  · constructor
    · intro _; simp
    · intro _
      exact ⟨b,by simp [blockDeco,Ne.symm hab]⟩

omit [Fintype α] in
private theorem deco_contains_b (a b c : α) (hab : a ≠ b) (hbc : b ≠ c) (k : Fin 4) :
    b ∈ Set.range (fun i => blockDeco a b c (k,i)) ↔ k=1 ∨ k=3 := by
  have hnon : Nonempty α := ⟨a⟩
  fin_cases k
  · simp [blockDeco,Ne.symm hab]
  · simp [blockDeco]
  · simp [blockDeco,hbc]
  · constructor
    · intro _; simp
    · intro _
      exact ⟨a,by simp [blockDeco]⟩

omit [Fintype α] in
private theorem deco_range_injective (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (fun k : Fin 4 => Set.range (fun i => blockDeco a b c (k,i))) := by
  intro i j h
  change Set.range (fun u => blockDeco a b c (i,u)) = Set.range (fun u => blockDeco a b c (j,u)) at h
  have ha : (i=0 ∨ i=3) ↔ (j=0 ∨ j=3) := by
    rw [← deco_contains_a a b c hab hac, ← deco_contains_a a b c hab hac, h]
  have hb : (i=1 ∨ i=3) ↔ (j=1 ∨ j=3) := by
    rw [← deco_contains_b a b c hab hbc, ← deco_contains_b a b c hab hbc, h]
  have hf : ∀ i j : Fin 4, ((i=0 ∨ i=3) ↔ (j=0 ∨ j=3)) → ((i=1 ∨ i=3) ↔ (j=1 ∨ j=3)) → i=j := by decide
  exact hf i j ha hb

/-- The block action of every strong automorphism is a rotation; no reflection
or other permutation survives the four distinct block decorations. -/
theorem oldStrong_rotation (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ j : Fin 4, ∀ k i, (p (k,i)).1 = k-j := by
  let w := blockDeco a b c
  obtain ⟨m,hm,heq⟩ := hp w
  refine ⟨m.shift,?_⟩
  intro k i
  have hrange : Set.range (fun i => w (p (k,i))) = Set.range (fun i => w (m.place (k,i))) := by
    congr 1
    funext j
    exact congrFun heq (k,j)
  have hother : Set.range (fun i => w (m.place (k,i))) = Set.range (fun i => w (k-m.shift,i)) := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨m.reord k u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨(m.reord k).symm u, by simp [Move.place]⟩
  rw [oldStrong_range_block p hp a b hab, hother] at hrange
  have he : (p (k,a)).1=k-m.shift := deco_range_injective a b c hab hac hbc hrange
  exact (oldStrong_first_independent p hp a b hab k i a).trans he

/-- The internal permutation on source block k for a coordinate permutation
whose block action is a given rotation. -/
def innerPerm (p : Equiv.Perm (Fin 4 × α)) (j : Fin 4)
    (hr : ∀ k i, (p (k,i)).1 = k-j) (k : Fin 4) : Equiv.Perm α where
  toFun := fun i => (p (k,i)).2
  invFun := fun i => (p.symm (k-j,i)).2
  left_inv := by
    intro i
    have he : (k-j,(p (k,i)).2) = p (k,i) := Prod.ext (hr k i).symm rfl
    change (p.symm (k-j,(p (k,i)).2)).2 = i
    rw [he,p.symm_apply_apply]
  right_inv := by
    intro i
    let z := p.symm (k-j,i)
    have hpz : p z = (k-j,i) := p.apply_symm_apply _
    have hz : z.1=k := by
      have hh := hr z.1 z.2
      change (p z).1 = z.1-j at hh
      rw [hpz] at hh
      have hrot : ∀ a b c : Fin 4, a-c=b-c → a=b := by decide
      exact hrot _ _ _ hh.symm
    change (p (k,z.2)).2 = i
    rw [show (k,z.2)=z from Prod.ext hz.symm rfl, hpz]

/-- The permutation is recovered from its block rotation and four internal
permutations. -/
def recoveredMove (p : Equiv.Perm (Fin 4 × α)) (j : Fin 4)
    (hr : ∀ k i, (p (k,i)).1 = k-j) : Move α := ⟨j,innerPerm p j hr⟩

omit [Fintype α] [DecidableEq α] in
theorem recoveredMove_place (p : Equiv.Perm (Fin 4 × α)) (j : Fin 4)
    (hr : ∀ k i, (p (k,i)).1 = k-j) : (recoveredMove p j hr).place = p := by
  apply Equiv.ext
  rintro ⟨k,i⟩
  apply Prod.ext
  · exact (hr k i).symm
  · rfl

/-- Decorate the two target blocks corresponding to source blocks k,k+2 by
identity transversals; the other two by distinct constants. -/
def oppositeProbe (a b : α) (j k : Fin 4) : Wrd α := fun z =>
  if z.1+j=k ∨ z.1+j=k+2 then z.2 else if z.1+j=k+1 then a else b

/-- Preserving the orbit of this decorated word forces both opposite internal
signs to come from a single valid signed rotation. -/
theorem oppositeProbe_witness (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b : α) (hab : a ≠ b) (j : Fin 4) (hr : ∀ k i, (p (k,i)).1 = k-j)
    (k : Fin 4) : ∃ m : Move α, m.Valid ∧ m.shift=j ∧
      innerPerm p j hr k = m.reord k ∧ innerPerm p j hr (k+2) = m.reord (k+2) := by
  let w := oppositeProbe a b j k
  obtain ⟨m,hm,heq⟩ := hp w
  let u := (m.reord (k+1)).symm b
  have hw : w (p (k+1,u)) = a := by
    dsimp [w,oppositeProbe]
    rw [hr]
    simp
  have hmw : w (m.place (k+1,u)) = a := by
    have hh := congrFun heq (k+1,u)
    change w (p (k+1,u)) = w (m.place (k+1,u)) at hh
    exact hh.symm.trans hw
  have hshift : m.shift=j := by
    have hmval : w (m.place (k+1,u)) =
        if k+1-m.shift+j=k ∨ k+1-m.shift+j=k+2 then b else
        if k+1-m.shift+j=k+1 then a else b := by
      simp [w,oppositeProbe,Move.place,u]
    rw [hmval] at hmw
    have hsum : k+1-m.shift+j=k+1 := by
      by_contra hn
      simp only [hn, ite_false] at hmw
      split at hmw <;> exact hab hmw.symm
    have hfin : ∀ i j k : Fin 4, k+1-i+j=k+1 → i=j := by decide
    exact hfin _ _ _ hsum
  refine ⟨m,hm,hshift,?_,?_⟩
  · ext i
    have hh := congrFun heq (k,i)
    change w (p (k,i)) = w (m.place (k,i)) at hh
    simp [w,oppositeProbe,hr,Move.place,hshift] at hh
    exact hh
  · ext i
    have hh := congrFun heq (k+2,i)
    change w (p (k+2,i)) = w (m.place (k+2,i)) at hh
    simp [w,oppositeProbe,hr,Move.place,hshift] at hh
    exact hh

/-- Strong old-cell preservation forces the recovered rotation and all four
internal signs to lie in the signed group. -/
theorem recoveredMove_valid (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b : α) (hab : a ≠ b) (j : Fin 4) (hr : ∀ k i, (p (k,i)).1=k-j) :
    (recoveredMove p j hr).Valid := by
  obtain ⟨m,hm,hmj,h0,h2⟩ := oppositeProbe_witness p hp a b hab j hr 0
  obtain ⟨n,hn,hnj,h1,h3⟩ := oppositeProbe_witness p hp a b hab j hr 1
  change valid (recoveredMove p j hr).signed = true
  change valid m.signed = true at hm
  change valid n.signed = true at hn
  simp only [valid, Bool.and_eq_true, beq_iff_eq, firstCheck,secondCheck, Move.signed] at hm hn ⊢
  constructor
  · have h2' : innerPerm p j hr 2=m.reord 2 := h2
    simpa [recoveredMove,h0,h2',hmj] using hm.1
  · have h3' : innerPerm p j hr 3=n.reord 3 := h3
    simpa [recoveredMove,h1,h3',hnj] using hn.2

/-- The entire strong old-coordinate automorphism group is the group of
admissible lifted signed rotations. -/
theorem oldStrong_mem_goodPlaces (p : Equiv.Perm (Fin 4 × α)) (hp : OldStrong p)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : p ∈ goodPlaces α := by
  obtain ⟨j,hr⟩ := oldStrong_rotation p hp a b c hab hac hbc
  exact ⟨recoveredMove p j hr,recoveredMove_valid p hp a b hab j hr,(recoveredMove_place p j hr).symm⟩

end Cameron.Blocks
