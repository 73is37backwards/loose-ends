module

public import problems.dfpp_circular_reconfiguration.lean.frozen_prefix

/-! Compute blocked vertices in one pass through the edges. -/

@[expose] public section

namespace PiecewiseRamseyFinite
open Finset

/-- A mask uses the same reverse index as the prefix encoding. -/
def wordMask (q : Nat) : List Nat → Nat
  | [] => 0
  | i::is => (2^(q-1-i)) ||| wordMask q is

theorem wordMask_bits (q j : Nat) (L : List Nat) :
    (wordMask q L).testBit j = true ↔ ∃ i∈L, q-1-i=j := by
  induction L with
  | nil => simp [wordMask]
  | cons i L ih =>
    rw [wordMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,decide_eq_true_eq,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨k,hk,h⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨k,Or.inr hk,h⟩
    · rintro ⟨k,rfl|hk,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,hk,h⟩

def labels (q code A : Nat) (e : List Nat) : List Nat :=
  if e.all (fun i => (A.testBit (q-1-i))) then
    e.filter (fun i => decide (i < q) &&
      e.all (fun j => j == i || prefixBit q code j != prefixBit q code i))
  else []

theorem label_spec {q code A i : Nat} {e : List Nat} (h : i ∈ labels q code A e) :
    i∈e ∧ i<q ∧ (∀ j∈e, A.testBit (q-1-j) = true) ∧
      (∀ j∈e, j≠i → prefixBit q code j ≠ prefixBit q code i) := by
  unfold labels at h
  split at h
  · rename_i all
    obtain ⟨he,hc⟩ := List.mem_filter.mp h
    obtain ⟨hq,hall⟩ := Bool.and_eq_true_iff.mp hc
    refine ⟨he,of_decide_eq_true hq, List.all_eq_true.mp all,?_⟩
    intro j hj ne
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall j hj) with eq|opp
    · exact (ne (by simpa using eq)).elim
    · simpa using opp
  · simp at h

def frozenStep (q code A : Nat) (E : RawGraph) : Nat :=
  wordMask q (E.flatMap (labels q code A))

def peelBits (q code : Nat) (E : RawGraph) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,A =>
    let B := frozenStep q code A E
    if B=A then A else peelBits q code E k B

def fastLeaf (q code : Nat) (E : RawGraph) : Bool :=
  let A := peelBits q code E (q+1) (2^q-1)
  (A != 0) && (frozenStep q code A E == A)

theorem core_of_fastLeaf {q code : Nat} {E : RawGraph} {w : Fin q → Bool}
    (h : Agrees q code w) (ok : fastLeaf q code E = true) :
    ∃ B, FrozenCore (graph q E) w B := by
  let A := peelBits q code E (q+1) (2^q-1)
  let L := E.flatMap (labels q code A)
  let B : Finset (Fin q) := Finset.univ.filter (fun v => A.testBit (q-1-v.val))
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp ok
  have non : A≠0 := by simpa only [bne_iff_ne] using hn
  have fix : wordMask q L = A := by
    change (wordMask q L == A) = true at hs
    exact beq_iff_eq.mp hs
  have exist : ∃ j∈L, j<q := by
    cases C : L with
    | nil =>
      have F := fix
      rw [C] at F
      exact (non F.symm).elim
    | cons j js =>
      have inL : j∈L := by simp [C]
      obtain ⟨e,he,hj⟩ := List.mem_flatMap.mp inL
      exact ⟨j,by simpa only [C] using inL,(label_spec hj).2.1⟩
  have memB (v : Fin q) : v∈B ↔ A.testBit (q-1-v.val) = true := by simp [B]
  refine ⟨B,?_,?_⟩
  · obtain ⟨j,hj,hq⟩ := exist
    refine ⟨⟨j,hq⟩,(memB _).mpr ?_⟩
    rw [←fix,wordMask_bits]
    exact ⟨j,hj,rfl⟩
  · intro v hv
    have H := (memB v).mp hv
    rw [←fix,wordMask_bits] at H
    obtain ⟨j,hj,EJ⟩ := H
    obtain ⟨e,he,hje⟩ := List.mem_flatMap.mp hj
    obtain ⟨je,jq,food,opp⟩ := label_spec hje
    have eq : j=v.val := by have vq := v.isLt; omega
    refine ⟨edge q e,edge_mem_graph q he,mem_edge.mpr (eq ▸ je),?_,?_⟩
    · intro u hu
      exact (memB u).mpr (food _ (mem_edge.mp hu))
    · intro u hu
      obtain ⟨une,ue⟩ := Finset.mem_erase.mp hu
      have n : u.val≠j := fun e => une (Fin.ext (e.trans eq))
      have K := opp _ (mem_edge.mp ue) n
      rw [eq,h u u.isLt,h v v.isLt] at K
      exact K

def scanFast (q : Nat) (E : RawGraph) : List RawGraph → Nat → Nat → Bool
  | [], _, code => fastLeaf q code E
  | G::Gs, p, code =>
    (if stageOk (p+1) (pushBit code false) G then scanFast q E Gs (p+1) (pushBit code false) else true) &&
    (if stageOk (p+1) (pushBit code true) G then scanFast q E Gs (p+1) (pushBit code true) else true)

theorem scanFast_sound {q : Nat} {E : RawGraph} {w : Fin q → Bool}
    (H : Proper (graph q E) w) (Gs : List RawGraph) (p code : Nat)
    (sch : WellScheduled q E Gs p) (h : Agrees p code w) (ok : scanFast q E Gs p code = true) :
    ∃ S, FrozenCore (graph q E) w S := by
  induction Gs generalizing p code with
  | nil =>
    have eq : p=q := sch
    subst p
    exact core_of_fastLeaf h ok
  | cons G Gs ih =>
    obtain ⟨hp,hG,hGs⟩ := sch
    let B : Bool := w ⟨p,hp⟩
    have next : Agrees (p+1) (pushBit code B) w := agrees_next hp h
    let Branch (b : Bool) :=
      if stageOk (p+1) (pushBit code b) G then scanFast q E Gs (p+1) (pushBit code b) else true
    have both : Branch false = true ∧ Branch true = true := Bool.and_eq_true_iff.mp ok
    have b : Branch B = true := by
      cases hB : B with
      | false => exact both.1
      | true => exact both.2
    have stage := stageOk_of_proper hG H next
    exact ih (p+1) (pushBit code B) hGs next (by simpa [Branch,stage] using b)

def splitFast (q : Nat) (E : RawGraph) (p code : Nat) : Bool :=
  if stageOk p code (E.filter (fun e => e.all (fun i => decide (i < p)))) then
    scanFast q E (groups E (q-p) p) p code
  else true

def segmentFast (q : Nat) (E : RawGraph) (p start len : Nat) : Bool :=
  (List.range' start len).all (splitFast q E p)

theorem core_of_prefix_fast {q : Nat} {E : RawGraph} (hq : 0<q) (k : Nat) (hk : k+1≤q)
    (ok : ∀ code < 2^k, splitFast q E (k+1) code = true)
    (w : Fin q → Bool) (h : Proper (graph q E) w) :
    ∃ S, FrozenCore (graph q E) w S := by
  let z : Fin q := ⟨0,hq⟩
  have norm (u : Fin q → Bool) (hu : Proper (graph q E) u) (hz : u z=false) :
      ∃ S, FrozenCore (graph q E) u S := by
    obtain ⟨code,hcode,ag⟩ := agrees_prefix_exists hq u hz k hk
    have g : stageOk (k+1) code (E.filter (fun e => e.all (fun i => decide (i < k+1)))) = true :=
      stageOk_of_proper (by
        intro e he
        obtain ⟨e0,e1⟩ := List.mem_filter.mp he
        exact ⟨e0,fun j hj => of_decide_eq_true (List.all_eq_true.mp e1 _ hj)⟩) hu ag
    have ok' := ok code hcode
    simp only [splitFast,g,ite_true] at ok'
    exact scanFast_sound hu (groups E (q-(k+1)) (k+1)) (k+1) code
      (well_groups q E _ _ (by omega)) ag ok'
  cases hw : w z
  · exact norm w h hw
  · obtain ⟨S,hs⟩ := norm (fun i => !w i) (proper_not h) (by simp [hw])
    exact ⟨S,core_of_not hs⟩

theorem member_segment_fast {q : Nat} {E : RawGraph} {p start len code : Nat}
    (h : segmentFast q E p start len = true) (low : start≤code) (high : code<start+len) :
    splitFast q E p code = true := by
  exact List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨low,high⟩)

end PiecewiseRamseyFinite
