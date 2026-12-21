module

public import problems.dfpp_circular_reconfiguration.lean.frozen_fast
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max

/-! Choose a canonical rotational and complementary representative to shrink the finite search. -/

@[expose] public section

namespace PiecewiseRamseyFinite
open Finset

def turn {q : Nat} [NeZero q] (k : Fin q) : Fin q ≃ Fin q := Equiv.addRight k

def encode {q : Nat} (hq : 0<q) (w : Fin q → Bool) : Nat → Nat
  | 0 => 0
  | p+1 => pushBit (encode hq w p) (w ⟨p%q,Nat.mod_lt _ hq⟩)

theorem agree_encode {q : Nat} (hq : 0<q) (w : Fin q → Bool) (p : Nat) (hp : p≤q) :
    Agrees p (encode hq w p) w := by
  induction p with
  | zero => intro i hi; omega
  | succ p ih =>
    have hp' : p<q := by omega
    simpa only [encode,Nat.mod_eq_of_lt hp'] using agrees_next hp' (ih (by omega))

theorem encode_bound_first {q : Nat} (hq : 0<q) (w : Fin q → Bool)
    (hz : w ⟨0,hq⟩=false) (k : Nat) :
    encode hq w (k+1) < 2^k := by
  induction k with
  | zero => simp [encode,pushBit,hz]
  | succ k ih =>
    change pushBit (encode hq w (k+1)) (w _) < _
    rw [pow_succ]
    unfold pushBit
    split <;> omega

/-- Only use representative words with no smaller rotation having first bit zero. -/
def Canonical (q code : Nat) : Bool :=
  if hq : 0<q then
    letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    (List.finRange q).all (fun k : Fin q =>
      if prefixBit q code k.val then true else
        decide (code ≤ encode hq (fun i => prefixBit q code (turn k i).val) q))
  else false

theorem canonical_of_min {q : Nat} [NeZero q] (hq : 0<q) (w : Fin q → Bool)
    (min : ∀ k : Fin q, w k=false → encode hq w q ≤ encode hq (w ∘ turn k) q) :
    Canonical q (encode hq w q) = true := by
  unfold Canonical
  rw [dite_eq_left hq]
  apply List.all_eq_true.mpr
  intro k hk
  let code := encode hq w q
  have E (i : Fin q) : prefixBit q code i.val = w i := agree_encode hq w q le_rfl i i.isLt
  have EQ : (fun i => prefixBit q code (turn k i).val) = w ∘ turn k := funext (fun i => E (turn k i))
  change (if prefixBit q code k.val then true else
    decide (code ≤ encode hq (fun i => prefixBit q code (turn k i).val) q)) = true
  rw [E,EQ]
  cases h : w k
  · simpa only [Bool.false_eq_true,ite_false,decide_eq_true_eq] using min k h
  · rfl

theorem proper_relabel {q : Nat} [NeZero q] {H : Finset (Finset (Fin q))} {w : Fin q→Bool}
    (inv : ∀ k : Fin q, ∀ e∈H, e.map (turn k).toEmbedding ∈ H)
    (hw : Proper H w) (k : Fin q) : Proper H (w ∘ turn k) := by
  intro e he b
  obtain ⟨v,hv,hn⟩ := hw _ (inv k e he) b
  obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hv
  refine ⟨u,hu,?_⟩
  change w ((turn k).toEmbedding u) ≠ b
  rwa [eq]

theorem core_relabel {q : Nat} [NeZero q] {H : Finset (Finset (Fin q))} {w : Fin q→Bool}
    (inv : ∀ k : Fin q, ∀ e∈H, e.map (turn k).toEmbedding ∈ H)
    (k : Fin q) {B : Finset (Fin q)} (hc : FrozenCore H (w ∘ turn k) B) :
    FrozenCore H w (B.map (turn k).toEmbedding) := by
  refine ⟨hc.1.map,?_⟩
  intro v hv
  obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hv
  rw [←eq]
  obtain ⟨e,he,ev,sub,opp⟩ := hc.2 u hu
  refine ⟨e.map (turn k).toEmbedding,inv k e he,Finset.mem_map.mpr ⟨u,ev,rfl⟩,?_,?_⟩
  · exact Finset.map_subset_map.mpr sub
  · intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨x,hx,ex⟩ := Finset.mem_map.mp mem
    rw [←ex]
    exact opp x (Finset.mem_erase.mpr ⟨fun eq => ne (ex.symm.trans (congrArg (turn k) eq)),hx⟩)

theorem exists_canonical_rotate {q : Nat} [NeZero q] (hq : 0<q) (w : Fin q → Bool)
    (hz : w 0 = false) :
    ∃ k : Fin q, (w ∘ turn k) 0 = false ∧ Canonical q (encode hq (w ∘ turn k) q) = true := by
  classical
  let I := Finset.univ.filter (fun k => w k=false)
  let f (k : Fin q) := encode hq (w ∘ turn k) q
  have non : I.Nonempty := ⟨0,by simp [I,hz]⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image I f non
  have kth : w k=false := (Finset.mem_filter.mp hk).2
  have A : (w ∘ turn k) 0 = false := by change w (0+k)=false; simpa only [zero_add] using kth
  refine ⟨k,A,canonical_of_min hq _ ?_⟩
  intro j hj
  have jI : j+k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have eq : (w ∘ turn k) ∘ turn j = w ∘ turn (j+k) := by
    funext i
    change w ((i+j)+k) = w (i+(j+k))
    rw [add_assoc]
  rw [eq]
  exact hmin _ jI

def scanCanon (q : Nat) (E : RawGraph) : List RawGraph → Nat → Nat → Bool
  | [], _, code => if Canonical q code then fastLeaf q code E else true
  | G::Gs, p, code =>
    (if stageOk (p+1) (pushBit code false) G then scanCanon q E Gs (p+1) (pushBit code false) else true) &&
    (if stageOk (p+1) (pushBit code true) G then scanCanon q E Gs (p+1) (pushBit code true) else true)

theorem scanCanon_sound {q : Nat} (hq : 0<q) {E : RawGraph} {w : Fin q → Bool}
    (C : Canonical q (encode hq w q) = true)
    (H : Proper (graph q E) w) (Gs : List RawGraph) (p : Nat)
    (sch : WellScheduled q E Gs p) (ok : scanCanon q E Gs p (encode hq w p) = true) :
    ∃ S, FrozenCore (graph q E) w S := by
  induction Gs generalizing p with
  | nil =>
    have eq : p=q := sch
    subst p
    have L : fastLeaf q (encode hq w q) E = true := by simpa only [scanCanon,C,ite_true] using ok
    exact core_of_fastLeaf (agree_encode hq w q le_rfl) L
  | cons G Gs ih =>
    obtain ⟨hp,hG,hGs⟩ := sch
    let b : Bool := w ⟨p,hp⟩
    let Branch (a : Bool) :=
      if stageOk (p+1) (pushBit (encode hq w p) a) G then
        scanCanon q E Gs (p+1) (pushBit (encode hq w p) a) else true
    have both : Branch false = true ∧ Branch true = true := Bool.and_eq_true_iff.mp ok
    have on : Branch b = true := by
      cases hb : b with
      | false => exact both.1
      | true => exact both.2
    have code : pushBit (encode hq w p) b = encode hq w (p+1) := by
      simp only [encode,Nat.mod_eq_of_lt hp,b]
    have stage := stageOk_of_proper hG H (agree_encode hq w (p+1) (by omega))
    exact ih (p+1) hGs (by simpa only [Branch,code,stage,ite_true] using on)

def splitCanon (q : Nat) (E : RawGraph) (p code : Nat) : Bool :=
  if stageOk p code (E.filter (fun e => e.all (fun i => decide (i < p)))) then
    scanCanon q E (groups E (q-p) p) p code
  else true

def segmentCanon (q : Nat) (E : RawGraph) (p start len : Nat) : Bool :=
  (List.range' start len).all (splitCanon q E p)

theorem member_segment_canon {q : Nat} {E : RawGraph} {p start len code : Nat}
    (h : segmentCanon q E p start len = true) (low : start≤code) (high : code<start+len) :
    splitCanon q E p code = true := by
  exact List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨low,high⟩)

theorem core_of_prefix_canon {q : Nat} [NeZero q] {E : RawGraph}
    (hq : 0<q) (k : Nat) (hk : k+1≤q) (ok : ∀ code < 2^k, splitCanon q E (k+1) code = true)
    (inv : ∀ j : Fin q, ∀ e∈graph q E, e.map (turn j).toEmbedding ∈ graph q E)
    (w : Fin q → Bool) (h : Proper (graph q E) w) :
    ∃ S, FrozenCore (graph q E) w S := by
  have norm (u : Fin q → Bool) (hu : Proper (graph q E) u) (hz : u 0=false) :
      ∃ S, FrozenCore (graph q E) u S := by
    obtain ⟨j,jz,jcan⟩ := exists_canonical_rotate hq u hz
    let v := u ∘ turn j
    have pV := proper_relabel inv hu j
    have bz : v ⟨0,hq⟩=false := jz
    have hb := encode_bound_first hq v bz k
    have O := ok _ hb
    have g : stageOk (k+1) (encode hq v (k+1)) (E.filter (fun e => e.all (fun i => decide (i < k+1)))) = true :=
      stageOk_of_proper (by
        intro e he
        obtain ⟨e0,e1⟩ := List.mem_filter.mp he
        exact ⟨e0,fun j hj => of_decide_eq_true (List.all_eq_true.mp e1 _ hj)⟩) pV
        (agree_encode hq v (k+1) hk)
    simp only [splitCanon,g,ite_true] at O
    obtain ⟨S,hs⟩ := scanCanon_sound hq jcan pV _ _ (well_groups q E _ _ (by omega)) O
    exact ⟨S.map (turn j).toEmbedding,core_relabel inv j hs⟩
  cases hw : w 0
  · exact norm w h hw
  · obtain ⟨S,hs⟩ := norm (fun i => !w i) (proper_not h) (by simp [hw])
    exact ⟨S,core_of_not hs⟩

end PiecewiseRamseyFinite
