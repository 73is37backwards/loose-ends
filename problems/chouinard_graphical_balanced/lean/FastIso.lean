module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck

@[expose] public section
open Finset
namespace Chouinard

def canonicalPair (e : Fin 16 × Fin 16) : Fin 16 × Fin 16 :=
  if e.1 ≤ e.2 then e else (e.2,e.1)

theorem rawEdge_reverse (a b : Fin 16) : rawEdge (b,a) = rawEdge (a,b) := by
  by_cases h : a=b
  · subst b
    rfl
  · have h' : b≠a := Ne.symm h
    simp only [rawEdge, h, h', dite_false]
    congr 1
    exact Subtype.ext (pair_comm b a)

theorem rawEdge_canonicalPair (e : Fin 16 × Fin 16) : rawEdge (canonicalPair e) = rawEdge e := by
  rcases e with ⟨a,b⟩
  unfold canonicalPair
  split
  · rfl
  · exact rawEdge_reverse a b

def pairSet (g : RawGraph) : Finset (Fin 16 × Fin 16) := (g.map canonicalPair).toFinset

theorem rawGraph_eq_of_pairSet_eq {g h : RawGraph} (heq : pairSet g = pairSet h) : rawGraph g = rawGraph h := by
  have aux (g h : RawGraph) (hh : pairSet g = pairSet h) : rawGraph g ⊆ rawGraph h := by
    intro E hE
    simp only [rawGraph,List.mem_toFinset,List.mem_filterMap] at hE ⊢
    obtain ⟨e,he,hre⟩ := hE
    have hm : canonicalPair e ∈ pairSet g := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
    rw [hh] at hm
    obtain ⟨f,hf,hef⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    refine ⟨f,hf,?_⟩
    rw [← rawEdge_canonicalPair f, hef, rawEdge_canonicalPair e, hre]
  exact Subset.antisymm (aux g h heq) (aux h g heq.symm)

/-- The computational comparison uses ordinary unordered vertex pairs instead of
nested edge subtypes. Its soundness is proved against the original isoCheck. -/
theorem ofFn_pAct_eq (p : RawPerm) (hp : p.length=16) : List.ofFn (pAct p)=p := by
  apply List.ext_getElem (by simp [hp])
  intro i hi hj
  rw [List.getElem_ofFn]
  change p.getD i 0 = p[i]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

def isoCheckFast (g h : RawGraph) (p : RawPerm) : Bool :=
  decide (p.length=16) && decide p.Nodup && decide (pairSet (rawRelabel p g) = pairSet h)

theorem isoCheckFast_sound (g h : RawGraph) (p : RawPerm) (hc : isoCheckFast g h p = true) :
    isoCheck g h p = true := by
  simp only [isoCheckFast,Bool.and_eq_true,decide_eq_true_eq] at hc
  simp only [isoCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by rw [ofFn_pAct_eq p hc.1.1]; exact hc.1.2,rawGraph_eq_of_pairSet_eq hc.2⟩

def rowEntryFastCheck (g : RawGraph) (entry : RowEntry) : Bool :=
  decide (entry.2.1 < (levelAt (entryRank g entry)).size) &&
  isoCheckFast (rawSubset g entry.1) (levelRaw (entryRank g entry) entry.2.1) entry.2.2

theorem rowEntryFast_sound (g : RawGraph) (entry : RowEntry) (h : rowEntryFastCheck g entry = true) :
    rowEntryCheck g entry = true := by
  simp only [rowEntryFastCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [rowEntryCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h.1,isoCheckFast_sound _ _ _ h.2⟩

theorem rowEntriesFast_sound (g : RawGraph) (entries : List RowEntry)
    (h : entries.all (rowEntryFastCheck g) = true) :
    entries.all (rowEntryCheck g) = true := by
  apply List.all_eq_true.mpr
  intro e he
  exact rowEntryFast_sound g e (List.all_eq_true.mp h e he)

end Chouinard
