module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallBlockSucc
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallBoundaryCounts
@[expose] public section
namespace LSZTightCycles.GeneralCycle

theorem fsBlockBoundary_pred_last {B : List (List ℕ)} {t : ℕ}
    (ht : 0<t) (h : fsBlockBoundary B t) :
    ∃ A∈B, A.getLast?=some (fsCutPred B.flatten t) := by
  obtain ⟨q,_,rfl⟩ := h
  let L := B.take q
  have E : B.flatten=L.flatten++(B.drop q).flatten := by
    rw [←List.flatten_append]
    simp [L]
  have hi : L.flatten.length-1<L.flatten.length := by dsimp [L]; omega
  have H : L.flatten.getLast?=some (fsCutPred B.flatten L.flatten.length) := by
    rw [List.getLast?_eq_getElem?,fsCutPred,E,List.getElem?_append_left hi]
    rw [List.getElem?_eq_getElem hi]
    rfl
  rw [List.getLast?_flatten] at H
  obtain ⟨A,hA,hA'⟩ := List.exists_of_findSome?_eq_some H
  exact ⟨A,List.mem_of_mem_take (List.mem_reverse.mp hA),hA'⟩

end LSZTightCycles.GeneralCycle
