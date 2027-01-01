module
public import problems.chouinard_graphical_balanced.lean.ArithmeticTrace
@[expose] public section

open Finset
namespace Chouinard

def certKeys (row : SparseRowData) : List Key := row.subsets.toList.map (rowKey row)
def certKeySet (ks : List Key) : Finset Key := ks.toFinset

def certWeight (q L : ℕ) (ks : List Key) (h : Key) : ℕ :=
  groupWeight ks id (fun k ↦ L / (q-k.1)) h

def certValue (q L : ℕ) (ks : List Key) (x : Key → Bool) : ℕ :=
  ∑ h ∈ certKeySet ks, if x h then certWeight q L ks h else 0

theorem certValue_row (q L : ℕ) (row : SparseRowData) (ks : List Key)
    (hks : certKeys row = ks) (x : Key → Bool) : certValue q L ks x = rowValue q L row x := by
  have hh : certValue q L ks x = (ks.map (fun k ↦ if x k then L/(q-k.1) else 0)).sum := by
    unfold certValue certWeight certKeySet
    have H := group_sum_on ks id (fun k ↦ L/(q-k.1)) x ks.toFinset
      (fun a ha ↦ List.mem_toFinset.mpr ha)
    simpa [id] using H
  rw [hh, ← hks, certKeys, List.map_map, rowValue_eq_list]
  rfl

def certKillCheck (q L : ℕ) (ks : List Key) (Z : Finset Key) (h : Key) : Bool :=
  let U := certKeySet ks
  let w := certWeight q L ks
  decide (h ∈ U ∧ 0 < w h ∧ (L < w h ∨
    (∑ i ∈ (U.erase h).filter (fun i ↦ i ∉ Z ∧ w i ≤ L-w h), w i) < L-w h))

def certStepCheck (q L : ℕ) (ks : List Key) (kills : List Key) (Z : Finset Key) : Bool :=
  kills.all (certKillCheck q L ks Z)

theorem certStep_zero (q L : ℕ) (row : SparseRowData) (ks : List Key)
    (hks : certKeys row = ks) (Z : Finset Key) (x : Key → Bool)
    (hZ : ∀ h ∈ Z, x h = false)
    (hrow : rowValue q L row x = 0 ∨ rowValue q L row x = L)
    (hcheck : certStepCheck q L ks row.kill.toList Z = true) :
    ∀ h ∈ advance row Z, x h = false := by
  have hh : certValue q L ks x = 0 ∨ certValue q L ks x = L := by rwa [certValue_row q L row ks hks]
  intro h hm
  rcases mem_union.mp hm with hm|hm
  · exact hZ h hm
  · have hc : certKillCheck q L ks Z h = true := List.all_eq_true.mp hcheck h (List.mem_toFinset.mp hm)
    have chk : h ∈ certKeySet ks ∧ 0 < certWeight q L ks h ∧
        (L < certWeight q L ks h ∨
          (∑ i ∈ ((certKeySet ks).erase h).filter
            (fun i ↦ i ∉ Z ∧ certWeight q L ks i ≤ L-certWeight q L ks h), certWeight q L ks i)
            < L-certWeight q L ks h) := by simpa [certKillCheck] using hc
    exact Chouinard.Sharp.cutoff_zero _ _ _ _ _ hZ hh h chk.1 chk.2.1 chk.2.2

end Chouinard
