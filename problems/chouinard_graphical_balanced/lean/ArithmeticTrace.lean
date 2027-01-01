module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.Cutoff
@[expose] public section

open Finset
namespace Chouinard
abbrev Key := Nat × Nat

def rowKey (row : SparseRowData) (e : RowEntry) : Key := (entryRank row.graph e, e.2.1)
def rowKeys (row : SparseRowData) : Finset Key := (row.subsets.toList.map (rowKey row)).toFinset

def groupWeight {α β : Type*} [DecidableEq β] (l : List α) (key : α → β) (w : α → ℕ) (b : β) : ℕ :=
  (l.map fun a ↦ if key a = b then w a else 0).sum

theorem group_sum_on {α β : Type*} [DecidableEq β] (l : List α) (key : α → β)
    (w : α → ℕ) (x : β → Bool) (U : Finset β)
    (hU : ∀ a ∈ l, key a ∈ U) :
    ∑ b ∈ U, (if x b then groupWeight l key w b else 0) =
      (l.map fun a ↦ if x (key a) then w a else 0).sum := by
  induction l with
  | nil => simp [groupWeight]
  | cons a l ih =>
    have hka : key a ∈ U := hU a (by simp)
    have hl : ∀ y ∈ l, key y ∈ U := fun y hy ↦ hU y (by simp [hy])
    have he (b : β) : (if x b then groupWeight (a::l) key w b else 0) =
        (if b = key a then (if x (key a) then w a else 0) else 0) +
          (if x b then groupWeight l key w b else 0) := by
      by_cases h : b = key a
      · subst b
        cases x (key a) <;> simp [groupWeight]
      · have h' : key a ≠ b := Ne.symm h
        cases x b <;> simp [groupWeight,h,h']
    simp only [he,sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih hl, sum_eq_single (key a)]
    · simp
    · intro b hb hne
      simp [hne]
    · simp [hka]

def rowWeight (q L : ℕ) (row : SparseRowData) (h : Key) : ℕ :=
  groupWeight row.subsets.toList (rowKey row) (fun e ↦ L / (q - (rowKey row e).1)) h

def rowValue (q L : ℕ) (row : SparseRowData) (x : Key → Bool) : ℕ :=
  ∑ h ∈ rowKeys row, if x h then rowWeight q L row h else 0

theorem rowValue_eq_list (q L : ℕ) (row : SparseRowData) (x : Key → Bool) :
    rowValue q L row x = (row.subsets.toList.map fun e ↦
      if x (rowKey row e) then L / (q - (rowKey row e).1) else 0).sum := by
  unfold rowValue rowWeight
  apply group_sum_on
  intro a ha
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)

def killCheck (q L : ℕ) (row : SparseRowData) (Z : Finset Key) (h : Key) : Bool :=
  let U := rowKeys row
  let w := rowWeight q L row
  decide (h ∈ U ∧ 0 < w h ∧ (L < w h ∨
    (∑ i ∈ (U.erase h).filter (fun i ↦ i ∉ Z ∧ w i ≤ L-w h), w i) < L-w h))

def advance (row : SparseRowData) (Z : Finset Key) : Finset Key := Z ∪ row.kill.toList.toFinset

def stepCheck (q L : ℕ) (row : SparseRowData) (Z : Finset Key) : Bool :=
  row.kill.toList.all (killCheck q L row Z)

theorem step_zero (q L : ℕ) (row : SparseRowData) (Z : Finset Key) (x : Key → Bool)
    (hZ : ∀ h ∈ Z, x h = false)
    (hrow : rowValue q L row x = 0 ∨ rowValue q L row x = L)
    (hcheck : stepCheck q L row Z = true) : ∀ h ∈ advance row Z, x h = false := by
  intro h hm
  rcases mem_union.mp hm with hm|hm
  · exact hZ h hm
  · have hh : killCheck q L row Z h = true := List.all_eq_true.mp hcheck h (List.mem_toFinset.mp hm)
    have chk : h ∈ rowKeys row ∧ 0 < rowWeight q L row h ∧
        (L < rowWeight q L row h ∨
          (∑ i ∈ ((rowKeys row).erase h).filter
            (fun i ↦ i ∉ Z ∧ rowWeight q L row i ≤ L-rowWeight q L row h), rowWeight q L row i)
            < L-rowWeight q L row h) := by simpa [killCheck] using hh
    exact Chouinard.Sharp.cutoff_zero _ _ _ _ _ hZ hrow h chk.1 chk.2.1 chk.2.2

end Chouinard
