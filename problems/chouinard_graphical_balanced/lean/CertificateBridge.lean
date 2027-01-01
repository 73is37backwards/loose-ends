module
public import problems.chouinard_graphical_balanced.lean.ArithmeticTrace
public import problems.chouinard_graphical_balanced.lean.RowIdentity
public import problems.chouinard_graphical_balanced.lean.MatchingIso
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- Turn the binary real-valued graph function into Boolean representative values. -/
noncomputable def certBool (x : Graph 16 → ℝ) (k : Key) : Bool :=
  if x (repGraph k.1 k.2)=1 then true else false

theorem certBool_false (x : Graph 16→ℝ) (hx : ∀ F, x F=0 ∨ x F=1)
    (k : Key) : certBool x k=false ↔ x (repGraph k.1 k.2)=0 := by
  classical
  rcases hx (repGraph k.1 k.2) with h|h <;> simp [certBool,h]

theorem row_entry_rank_bounds (q : ℕ) (row : SparseRowData)
    (hcov : rowCoverageCheck q row = true) (e : RowEntry) (he : e ∈ row.subsets.toList) :
    2≤entryRank row.graph e ∧ entryRank row.graph e+2≤q := by
  obtain ⟨_,_,heq⟩ := rowCoverage_sound q row hcov
  have hm : rawGraph (rawSubset row.graph e.1) ∈ (rowTargets row).toFinset := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  rw [heq] at hm
  exact (mem_filter.mp hm).2

/-- Integer-scaled sparse row evaluation is exactly the original real weighted sum. -/
theorem row_scaled_identity (q L : ℕ) (row : SparseRowData)
    (x : Graph 16 → ℝ) (hx : ∀ F, x F=0 ∨ x F=1)
    (hinv : ∀ p F, x (relabel p F)=x F)
    (hcov : rowCoverageCheck q row = true)
    (hiso : row.subsets.toList.all (rowEntryCheck row.graph) = true)
    (hdiv : ∀ r : ℕ, 2≤r → r+2≤q → q-r ∣ L) :
    (rowValue q L row (certBool x) : ℝ) = (L : ℝ) * lowerWeight q x (rawGraph row.graph) := by
  classical
  let F (G : Graph 16) : ℝ := (L : ℝ) * (x G / ((q-G.card : ℕ) : ℝ))
  have hF : ∀ p G, F (relabel p G) = F G := by
    intro p G
    have hc : (relabel p G).card = G.card := by rw [relabel_eq_map,card_map]
    simp [F,hinv,hc]
  rw [rowValue_eq_list,Nat.cast_list_sum,List.map_map,lowerWeight,Finset.mul_sum]
  change ((row.subsets.toList.map fun e => ((if certBool x (rowKey row e) then
    L / (q-(rowKey row e).1) else 0 : ℕ) : ℝ)).sum) =
      ∑ T ∈ lower q (rawGraph row.graph), F T
  rw [row_sum q row F hF hcov hiso]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  let r := entryRank row.graph e
  have hr := row_entry_rank_bounds q row hcov e he
  have hrank := row_rank row e (List.all_eq_true.mp hiso e he)
  change ((if certBool x (r,e.2.1) then L / (q-r) else 0 : ℕ) : ℝ) =
    (L : ℝ) * (x (repGraph r e.2.1) / ((q-(repGraph r e.2.1).card : ℕ) : ℝ))
  rw [show (repGraph r e.2.1).card=r from hrank]
  rcases hx (repGraph r e.2.1) with hb|hb
  · simp [certBool,hb]
  · have hd : (q-r) ∣ L := hdiv r hr.1 hr.2
    have hne : ((q-r : ℕ) : ℝ)≠0 := by
      exact_mod_cast (show q-r≠0 by dsimp [r]; omega)
    simp only [certBool, hb, ite_true]
    rw [← mul_div_assoc, mul_one]
    apply (eq_div_iff hne).2
    exact_mod_cast (Nat.div_mul_cancel hd)

theorem row_scaled_binary (q L : ℕ) (row : SparseRowData)
    (x : Graph 16→ℝ) (hx : ∀ F, x F=0 ∨ x F=1)
    (hinv : ∀ p F, x (relabel p F)=x F)
    (hcov : rowCoverageCheck q row = true)
    (hiso : row.subsets.toList.all (rowEntryCheck row.graph) = true)
    (hdiv : ∀ r : ℕ, 2≤r → r+2≤q → q-r ∣ L)
    (hw : ∀ H, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1) :
    rowValue q L row (certBool x)=0 ∨ rowValue q L row (certBool x)=L := by
  have he := row_scaled_identity q L row x hx hinv hcov hiso hdiv
  rcases hw (rawGraph row.graph) (rowCoverage_sound q row hcov).1 with h|h
  · rw [h,mul_zero] at he
    exact Or.inl (by exact_mod_cast he)
  · rw [h,mul_one] at he
    exact Or.inr (by exact_mod_cast he)

theorem cert_scale_Dvd (q r : ℕ) (hq3 : 3≤q) (hq8 : q≤8) (hr : 2≤r) (hq : r+2≤q) :
    q-r ∣ (if q=4 then 2 else if q=5 then 6 else if q=6 then 12 else 60) := by
  have hR : r≤6 := by omega
  interval_cases q <;> interval_cases r <;> first | omega | decide

theorem rep_matching_2 : IsMatching (repGraph 2 0) ∧ (repGraph 2 0).card=2 := by
  change IsMatching (rawGraph [(0,1), (2,3)]) ∧ (rawGraph [(0,1), (2,3)]).card=2
  have heq : rawGraph [(0,1), (2,3)] = ({⟨{0,1},by decide⟩, ⟨{2,3},by decide⟩} : Graph 16) := by decide
  rw [heq]
  constructor
  · intro e he f hf hne
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · decide

theorem rep_matching_3 : IsMatching (repGraph 3 1) ∧ (repGraph 3 1).card=3 := by
  change IsMatching (rawGraph [(0,1), (2,3), (4,5)]) ∧ (rawGraph [(0,1), (2,3), (4,5)]).card=3
  have heq : rawGraph [(0,1), (2,3), (4,5)] = ({⟨{0,1},by decide⟩, ⟨{2,3},by decide⟩, ⟨{4,5},by decide⟩} : Graph 16) := by decide
  rw [heq]
  constructor
  · intro e he f hf hne
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · decide

theorem rep_matching_4 : IsMatching (repGraph 4 2) ∧ (repGraph 4 2).card=4 := by
  change IsMatching (rawGraph [(0,1), (2,3), (4,5), (6,7)]) ∧ (rawGraph [(0,1), (2,3), (4,5), (6,7)]).card=4
  have heq : rawGraph [(0,1), (2,3), (4,5), (6,7)] = ({⟨{0,1},by decide⟩, ⟨{2,3},by decide⟩, ⟨{4,5},by decide⟩, ⟨{6,7},by decide⟩} : Graph 16) := by decide
  rw [heq]
  constructor
  · intro e he f hf hne
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · decide

theorem rep_matching_5 : IsMatching (repGraph 5 5) ∧ (repGraph 5 5).card=5 := by
  change IsMatching (rawGraph [(0,1), (2,3), (4,5), (6,7), (8,9)]) ∧ (rawGraph [(0,1), (2,3), (4,5), (6,7), (8,9)]).card=5
  have heq : rawGraph [(0,1), (2,3), (4,5), (6,7), (8,9)] = ({⟨{0,1},by decide⟩, ⟨{2,3},by decide⟩, ⟨{4,5},by decide⟩, ⟨{6,7},by decide⟩, ⟨{8,9},by decide⟩} : Graph 16) := by decide
  rw [heq]
  constructor
  · intro e he f hf hne
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · decide

theorem rep_matching_6 : IsMatching (repGraph 6 14) ∧ (repGraph 6 14).card=6 := by
  change IsMatching (rawGraph [(0,1), (2,3), (4,5), (6,7), (8,9), (10,11)]) ∧ (rawGraph [(0,1), (2,3), (4,5), (6,7), (8,9), (10,11)]).card=6
  have heq : rawGraph [(0,1), (2,3), (4,5), (6,7), (8,9), (10,11)] = ({⟨{0,1},by decide⟩, ⟨{2,3},by decide⟩, ⟨{4,5},by decide⟩, ⟨{6,7},by decide⟩, ⟨{8,9},by decide⟩, ⟨{10,11},by decide⟩} : Graph 16) := by decide
  rw [heq]
  constructor
  · intro e he f hf hne
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · decide

/-- Generic implication of a checked representative trace, with all conditions
referring to the genuine graph and original real-weight model. -/
theorem certificate_of_trace (q L : ℕ) (Z : Finset Key) (rows : Array SparseRowData)
    (hq8 : q≤8)
    (hdiv : ∀ r : ℕ, 2≤r → r+2≤q → q-r ∣ L)
    (hseed : ∀ k∈Z, IsMatching (repGraph k.1 k.2) ∧
        2≤(repGraph k.1 k.2).card ∧ (repGraph k.1 k.2).card+2≤q)
    (hcov : ∀ row∈rows.toList, rowCoverageCheck q row = true)
    (hiso : ∀ row∈rows.toList, row.subsets.toList.all (rowEntryCheck row.graph) = true)
    (hprop : ∀ z : Key→Bool, (∀ k∈Z, z k=false) →
        (∀ i : Fin rows.size, rowValue q L rows[i] z=0 ∨ rowValue q L rows[i] z=L) →
        ∀ r i, 2≤r → r+2≤q → i < (levelAt r).size → z (r,i)=false)
    (hcomplete : ∀ r≤6, ∀ G : Graph 16, G.card=r →
        ∃ i<(levelAt r).size, ∃ p, relabel p G=repGraph r i)
    (x : Graph 16→ℝ) (hx : ∀ F, x F=0 ∨ x F=1)
    (hinv : ∀ p F, x (relabel p F)=x F)
    (hm : ∀ F, IsMatching F → 2≤F.card → F.card+2≤q → x F=0)
    (hw : ∀ H, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1)
    (G : Graph 16) (hG2 : 2≤G.card) (hGq : G.card+2≤q) : x G=0 := by
  have hs : ∀ k∈Z, certBool x k=false := by
    intro k hk
    obtain ⟨hm',h2,hq'⟩ := hseed k hk
    exact (certBool_false x hx k).mpr (hm _ hm' h2 hq')
  have hr : ∀ i : Fin rows.size, rowValue q L rows[i] (certBool x)=0 ∨
      rowValue q L rows[i] (certBool x)=L := by
    intro i
    have hi : rows[i] ∈ rows.toList := by
      exact Array.getElem_mem_toList _
    exact row_scaled_binary q L rows[i] x hx hinv (hcov _ hi) (hiso _ hi) hdiv hw
  obtain ⟨i,hi,p,hp⟩ := hcomplete G.card (by omega) G rfl
  have hzero := hprop (certBool x) hs hr G.card i hG2 hGq hi
  have hzero' := (certBool_false x hx (G.card,i)).mp hzero
  change x (repGraph G.card i)=0 at hzero'
  rw [←hp,hinv] at hzero'
  exact hzero'

end Chouinard
