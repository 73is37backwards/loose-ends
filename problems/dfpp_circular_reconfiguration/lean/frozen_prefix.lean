module

public import problems.dfpp_circular_reconfiguration.lean.frozen_reflection

/-! Divide the certificate search into disjoint intervals of colour prefixes. -/

@[expose] public section

namespace PiecewiseRamseyFinite
/-- Start at a fixed prefix, skipping it immediately if it already contains a
monochromatic edge. The finite proofs split the prefixes into short intervals
so each kernel reduction has a bounded working set. -/
def splitCheck (q : Nat) (E : RawGraph) (p code : Nat) : Bool :=
  if stageOk p code (E.filter (fun e => e.all (fun i => decide (i < p)))) then
    scan q E (groups E (q-p) p) p code
  else true

def segment (q : Nat) (E : RawGraph) (p start len : Nat) : Bool :=
  (List.range' start len).all (splitCheck q E p)

theorem agrees_prefix_exists {q : Nat} (hq : 0<q) (w : Fin q → Bool)
    (hz : w ⟨0,hq⟩ = false) (k : Nat) (hk : k+1≤q) :
    ∃ code < 2^k, Agrees (k+1) code w := by
  induction k with
  | zero =>
    refine ⟨0,by norm_num,?_⟩
    intro i hi
    have eq : i = (⟨0,hq⟩ : Fin q) := Fin.ext (by change i.val=0; omega)
    rw [eq]
    simpa [prefixBit,Nat.testBit_zero] using hz.symm
  | succ k ih =>
    obtain ⟨code,hd,ag⟩ := ih (by omega)
    let hlt : k+1<q := by omega
    let b := w ⟨k+1,hlt⟩
    refine ⟨pushBit code b,?_,agrees_next hlt ag⟩
    rw [pow_succ]
    cases b <;> simp only [pushBit,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem core_of_prefix_checks {q : Nat} {E : RawGraph} (hq : 0<q) (k : Nat) (hk : k+1≤q)
    (ok : ∀ code < 2^k, splitCheck q E (k+1) code = true)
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
    simp only [splitCheck,g,ite_true] at ok'
    exact scan_sound hu (groups E (q-(k+1)) (k+1)) (k+1) code
      (well_groups q E _ _ (by omega)) ag ok'
  cases hw : w z
  · exact norm w h hw
  · obtain ⟨S,hs⟩ := norm (fun i => !w i) (proper_not h) (by simp [hw])
    exact ⟨S,core_of_not hs⟩

theorem member_segment {q : Nat} {E : RawGraph} {p start len code : Nat}
    (h : segment q E p start len = true) (low : start≤code) (high : code<start+len) :
    splitCheck q E p code = true := by
  exact List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨low,high⟩)



end PiecewiseRamseyFinite
