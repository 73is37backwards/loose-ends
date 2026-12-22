module

public import problems.pure_sparse_gapsets_growth.lean.Second

@[expose] public section


open Finset
namespace GapsetGrowth

def selectedEndpoint (v e i : ℕ) (b : Bool) : ℕ :=
  if b then secondRight v e i else i

theorem selectedEndpoint_bounds (v e : ℕ) (hev : e<v) (i : ℕ)
    (hi : i∈secondEdges v e) (b : Bool) :
    0<selectedEndpoint v e i b ∧ selectedEndpoint v e i b<v ∧
      2*selectedEndpoint v e i b≠v := by
  obtain ⟨h0,hij,hjv,hs,hm,hm'⟩ := mem_secondEdges hi hev
  cases b <;> simp only [selectedEndpoint, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Label each of the selected secondary endpoints by its first-matching block. -/
def selectedIndex (v e : ℕ) (t : Finset ℕ) (hev : e<v)
    (ht : t⊆secondEdges v e) (i : t × Bool) : Fin ((v-1)/2) := by
  let z := selectedEndpoint v e i.1.val i.2
  obtain ⟨hz0,hzv,hzm⟩ := selectedEndpoint_bounds v e hev i.1.val (ht i.1.property) i.2
  obtain ⟨hl,hu⟩ := block_bounds hz0 hzv hzm
  exact ⟨block v z-1, by dsimp [z]; omega⟩

theorem selectedIndex_val (v e : ℕ) (t : Finset ℕ) (hev : e<v)
    (ht : t⊆secondEdges v e) (i : t × Bool) :
    (selectedIndex v e t hev ht i).val+1 = block v (selectedEndpoint v e i.1.val i.2) := by
  obtain ⟨hz0,hzv,hzm⟩ := selectedEndpoint_bounds v e hev i.1.val (ht i.1.property) i.2
  obtain ⟨hl,hu⟩ := block_bounds hz0 hzv hzm
  unfold selectedIndex
  dsimp only
  omega

theorem selectedIndex_injective (v e : ℕ) (t : Finset ℕ) (he0 : 0<e) (hev : e<v)
    (ht : t⊆secondEdges v e)
    (hm : IsDisjointMatching t (block v) (fun i => block v (secondRight v e i))) :
    Function.Injective (selectedIndex v e t hev ht) := by
  intro i j h
  have hval : block v (selectedEndpoint v e i.1.val i.2) =
      block v (selectedEndpoint v e j.1.val j.2) := by
    rw [← selectedIndex_val v e t hev ht i, ← selectedIndex_val v e t hev ht j, h]
  have hi : i.1.val = j.1.val := by
    by_contra hn
    obtain ⟨h1,h2,h3,h4⟩ := hm i.1.val i.1.property j.1.val j.1.property hn
    cases i with | mk i b =>
      cases j with | mk j c =>
        cases b <;> cases c <;> simp [selectedEndpoint] at hval <;> contradiction
  have hij : i.1 = j.1 := Subtype.ext hi
  have hb : i.2=j.2 := by
    by_contra hne
    have hloop := second_no_loop v e he0 hev i.1.val (ht i.1.property)
    rw [←hi] at hval
    cases i with | mk i b =>
      cases j with | mk j c =>
        cases b <;> cases c <;> simp [selectedEndpoint] at hne hval <;>
          first | contradiction | exact hloop hval.symm
  exact Prod.ext hij hb

/-- State 0 means left endpoint only, state 1 right endpoint only, state 2 both.
The state below is the unique state omitting the designated endpoint. -/
def omitState (v i : ℕ) : Fin 3 := if 2*i<v then 1 else 0

def selectedBad (v e : ℕ) (t : Finset ℕ) (i : t) (b : Bool) : Fin 3 :=
  omitState v (selectedEndpoint v e i.val b)

theorem selectedBad_ne_two (v e : ℕ) (t : Finset ℕ) (i : t) (b : Bool) :
    selectedBad v e t i b ≠ 2 := by unfold selectedBad omitState; split <;> decide

#print axioms selectedIndex_injective
end GapsetGrowth
