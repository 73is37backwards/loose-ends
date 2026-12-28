module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCSpecial
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

noncomputable def ccSpecialDiag (k r i : ℕ) : ℕ :=
  (((tape (ccN k r) k (ccSpecialP k r))[i]?).getD (1,1)).1

noncomputable def ccSpecialU (k r : ℕ) : List ℕ :=
  (List.range (r-1)).map (fun i=>ccSpecialDiag k r (i+1))
noncomputable def ccSpecialV (k r : ℕ) : List ℕ :=
  (List.range (r-1)).map (fun i=>ccSpecialDiag k r (r+i+1))
noncomputable def ccSpecialW (k r : ℕ) : List ℕ :=
  (List.range (ccN k r-2*r-1)).map (fun i=>ccSpecialDiag k r (2*r+i+1))

noncomputable def ccSpecialTape (k r : ℕ) : List (ℕ×ℕ) :=
  [(k,2)] ++ (ccSpecialU k r).map (fun j=>(j,j)) ++
    [(1,k)] ++ (ccSpecialV k r).map (fun j=>(j,j)) ++
    [(k-1,1)] ++ (ccSpecialW k r).map (fun j=>(j,j))

theorem ccSpecial_diag_pair (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) (i : ℕ) (hi : i<ccN k r)
    (h0 : i≠0) (h1 : i≠r) (h2 : i≠2*r) :
    rankPair k (ccSpecialP k r) ⟨i,hi⟩=(ccSpecialDiag k r i,ccSpecialDiag k r i) := by
  have H := ccSpecial_pair_other k r hk hr hrk hc ⟨i,hi⟩ h0 h1 h2
  have he : ccSpecialDiag k r i=(rankPair k (ccSpecialP k r) ⟨i,hi⟩).1 := by
    unfold ccSpecialDiag
    rw [List.getElem?_eq_getElem (by rw [tape_length];exact hi)]
    simp only [Option.getD_some]
    rw [tape_get _ _ _ ⟨i,hi⟩]
  rw [he]
  exact Prod.ext rfl H.symm

theorem ccSpecialTape_realized (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) :
    LSZTightCycles.GeneralCycle.WordRealized (ccN k r) k (ccSpecialTape k r) := by
  refine ⟨ccSpecialP k r,ccSpecial_order k r hr hc,?_⟩
  apply List.ext_getElem
  · simp [tape_length,ccSpecialTape,ccSpecialU,ccSpecialV,ccSpecialW]
    unfold ccN
    omega
  · intro j hj hj'
    have hJ : j<ccN k r := by simpa [tape_length] using hj
    rw [tape_get _ _ _ ⟨j,hJ⟩]
    simp only [ccSpecialTape,ccSpecialU,ccSpecialV,ccSpecialW,List.getElem_append,
      List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range,
      List.getElem_map,List.getElem_range]
    split_ifs <;> try omega
    all_goals
      first
      | have E : j=0 := by omega
        subst j
        exact ccSpecial_pair_zero k r hk hr hrk hc
      | have E : j=r := by omega
        subst j
        rw [List.getElem_singleton]
        exact ccSpecial_pair_last k r hk hr hc
      | have E : j=2*r := by omega
        subst j
        rw [List.getElem_singleton]
        exact ccSpecial_pair_penult k r hk hr hrk hc
      | have h0 : j≠0 := by omega
        have h1 : j≠r := by omega
        have h2 : j≠2*r := by omega
        rw [ccSpecial_diag_pair k r hk hr hrk hc j hJ h0 h1 h2]
        congr 2 <;> omega
end LSZTightCycles.ShortCycle
