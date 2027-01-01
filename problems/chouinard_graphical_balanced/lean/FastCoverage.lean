module
public import problems.chouinard_graphical_balanced.lean.RowIdentity
@[expose] public section
open Finset
namespace Chouinard

theorem rawSubset_sub (g : RawGraph) (m : Nat) :
    rawGraph (rawSubset g m) ⊆ rawGraph g := by
  intro E hE
  simp only [rawGraph,List.mem_toFinset,List.mem_filterMap,rawSubset,List.mem_map,
    List.mem_filter] at hE ⊢
  obtain ⟨_,⟨z,⟨hz,_⟩,rfl⟩,he⟩ := hE
  exact ⟨z.1,List.fst_mem_of_mem_zipIdx hz,he⟩

theorem rawSubset_bit (g : RawGraph) (m i : Nat) (hi : i<g.length)
    (hnd : (g.map rawEdge).Nodup) (E : Edge 16)
    (he : rawEdge g[i] = some E) :
    E ∈ rawGraph (rawSubset g m) ↔ m.testBit i = true := by
  simp only [rawGraph,List.mem_toFinset,List.mem_filterMap,rawSubset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,⟨⟨z,j⟩,⟨hz,hb⟩,rfl⟩,hzE⟩
    obtain ⟨hj,hz'⟩ := List.mem_zipIdx' hz
    change rawEdge z = some E at hzE
    rw [hz'] at hzE
    have hij := hnd.eq_of_getElem_eq (i:=j) (j:=i) (by simpa using hj) (by simpa using hi)
      (by simp only [List.getElem_map]; exact hzE.trans he.symm)
    simpa [hij] using hb
  · intro hm
    refine ⟨g[i],⟨(g[i],i),⟨?_,hm⟩,rfl⟩,he⟩
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)

theorem rawSubset_inj (g : RawGraph) (hnd : (g.map rawEdge).Nodup)
    (hgood : ∀ a ∈ g, a.1≠a.2)
    (m n : Nat) (hm : m < 2^g.length) (hn : n < 2^g.length)
    (h : rawGraph (rawSubset g m) = rawGraph (rawSubset g n)) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<g.length
  · have hh : g[i].1≠g[i].2 := hgood _ (List.getElem_mem hi)
    let E : Edge 16 := ⟨{g[i].1,g[i].2},by simp [hh]⟩
    have he : rawEdge g[i]=some E := by simp [rawEdge,hh,E]
    have hb := rawSubset_bit g m i hi hnd E he
    have hb' := rawSubset_bit g n i hi hnd E he
    rw [h] at hb
    cases hm' : m.testBit i <;> cases hn' : n.testBit i <;> simp_all
  · have hpow : 2^g.length ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hpow),Nat.testBit_lt_two_pow (hn.trans_le hpow)]

/-- Cheap completeness check: masks distinguish edge subsets by the theorem
above, so we need only count the eligible subsets rather than compare graphs. -/
def rowCoverageFast (q : Nat) (row : SparseRowData) : Bool :=
  let g := row.graph
  let ms := row.subsets.toList.map Prod.fst
  decide ((rawGraph g).card=q-1) &&
  decide (g.map rawEdge).Nodup &&
  g.all (fun a=>decide (a.1≠a.2)) &&
  decide ms.Nodup &&
  ms.all (fun m=>decide (m<2^g.length ∧ 2≤(rawGraph (rawSubset g m)).card ∧
    (rawGraph (rawSubset g m)).card+2≤q)) &&
  decide (ms.length=(Chouinard.Sharp.lower q (rawGraph g)).card)

theorem rowCoverageFast_sound (q : Nat) (row : SparseRowData)
    (hc : rowCoverageFast q row = true) : rowCoverageCheck q row = true := by
  simp only [rowCoverageFast,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hcard,hnd⟩,hgood⟩,hmnd⟩,hm⟩,hlen⟩ := hc
  have hgood' : ∀ a ∈ row.graph, a.1≠a.2 := by
    intro a ha
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hgood a ha)
  have hm' : ∀ m ∈ row.subsets.toList.map Prod.fst, m < 2^row.graph.length ∧
      2≤(rawGraph (rawSubset row.graph m)).card ∧
      (rawGraph (rawSubset row.graph m)).card+2≤q := by
    intro m hm0
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hm m hm0)
  have ht : rowTargets row = (row.subsets.toList.map Prod.fst).map
      (fun m => rawGraph (rawSubset row.graph m)) := by simp [rowTargets,List.map_map,Function.comp_def]
  have hnodup : (rowTargets row).Nodup := by
    rw [ht]
    apply List.Nodup.map_on _ hmnd
    intro m hm0 n hn0 h
    exact rawSubset_inj row.graph hnd hgood' m n (hm' m hm0).1 (hm' n hn0).1 h
  have hsub : (rowTargets row).toFinset ⊆ Chouinard.Sharp.lower q (rawGraph row.graph) := by
    intro E hE
    rw [ht] at hE
    obtain ⟨m,hm0,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact mem_filter.mpr ⟨mem_powerset.mpr (rawSubset_sub _ _),(hm' m hm0).2⟩
  have hEq : (rowTargets row).toFinset = Chouinard.Sharp.lower q (rawGraph row.graph) := by
    apply eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hnodup,ht,List.length_map,hlen]
  simp [rowCoverageCheck,hcard,hnodup,hEq]

end Chouinard
