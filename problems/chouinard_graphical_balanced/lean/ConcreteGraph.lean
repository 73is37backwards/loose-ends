module
public import problems.chouinard_graphical_balanced.lean.Invariant
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.EquivFin

public import Mathlib.Tactic
@[expose] public section
namespace Chouinard
open Finset

abbrev RawGraph := List (Fin 16 × Fin 16)
abbrev RawPerm := List (Fin 16)

/-- A pair of different vertices determines an unordered edge. Loops are
discarded, so every raw list denotes a genuine simple graph. -/
def rawEdge (e : Fin 16 × Fin 16) : Option (Edge 16) :=
  if h : e.1 = e.2 then none else
    some ⟨{e.1,e.2}, by simp [h]⟩

def rawGraph (g : RawGraph) : Graph 16 := (g.filterMap rawEdge).toFinset

def pAct (p : RawPerm) (i : Fin 16) : Fin 16 := p.getD i.val 0

def rawRelabel (p : RawPerm) (g : RawGraph) : RawGraph :=
  g.map (fun e => (pAct p e.1,pAct p e.2))

/-- The only computational obligations for a concrete isomorphism: the
candidate images are sixteen distinct vertices and map the edge set exactly. -/
def isoCheck (g h : RawGraph) (p : RawPerm) : Bool :=
  decide (List.ofFn (pAct p)).Nodup && decide (rawGraph (rawRelabel p g) = rawGraph h)

theorem rawEdge_map_perm (p : Equiv.Perm (Fin 16)) (e : Fin 16 × Fin 16) :
    rawEdge (p e.1,p e.2) = (rawEdge e).map (edgePerm p) := by
  rcases e with ⟨a,b⟩
  by_cases h : a=b
  · subst b
    simp [rawEdge]
  · have hp : p a ≠ p b := p.injective.ne h
    simp only [rawEdge,hp,h,dite_false,Option.map_some]
    congr 1
    apply Subtype.ext
    simp [edgePerm]

theorem rawGraph_relabel_perm (p : Equiv.Perm (Fin 16)) (g : RawGraph) :
    relabel p (rawGraph g) = rawGraph (g.map (fun e => (p e.1,p e.2))) := by
  rw [relabel_eq_map]
  ext f
  simp only [rawGraph,mem_map,List.mem_toFinset,List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨e,⟨a,ha,hae⟩,rfl⟩
    refine ⟨_,⟨a,ha,rfl⟩,?_⟩
    rw [rawEdge_map_perm,hae]
    rfl
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    rw [rawEdge_map_perm] at h
    cases he : rawEdge a with
    | none => simp [he] at h
    | some e =>
      refine ⟨e,⟨a,ha,he⟩,?_⟩
      simpa [he] using h

/-- Kernel-checkable witnesses imply literal vertex permutation equivalence. -/
theorem isoCheck_sound (g h : RawGraph) (p : RawPerm) (hp : isoCheck g h p = true) :
    ∃ σ : Equiv.Perm (Fin 16), relabel σ (rawGraph g) = rawGraph h := by
  simp only [isoCheck,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hinj := List.nodup_ofFn.mp hp.1
  have hbij : Function.Bijective (pAct p) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩
  let σ : Equiv.Perm (Fin 16) := Equiv.ofBijective _ hbij
  refine ⟨σ,?_⟩
  rw [rawGraph_relabel_perm]
  exact hp.2

end Chouinard
