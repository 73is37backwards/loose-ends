module
public import problems.erdos_sarkozy_nonbasis_dimension.lean.DifferenceGraph
public import problems.erdos_sarkozy_nonbasis_dimension.lean.Fingerprint

@[expose] public section

namespace NonbasisDimension
open Finset
open scoped Classical

/-- The actual finite finitePrefix of a set. -/
noncomputable def finitePrefix (A : Set ℕ) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun x => x ∈ A)

theorem mem_prefix {A : Set ℕ} {l x : ℕ} : x ∈ finitePrefix A l ↔ x < l ∧ x ∈ A := by
  simp [finitePrefix]

def sparseFamily (t m : ℕ) : Finset (Finset ℕ) :=
  (range (t+1)).powerset.filter (fun B => B.card ≤ m)

theorem sparseFamily_card (t m : ℕ) : (sparseFamily t m).card ≤ (t+2)^m := by
  simpa [sparseFamily] using card_powerset_card_le_pow (range (t+1)) m

def containerBudget (n t m d : ℕ) : ℕ :=
  (n+1+t)/2 + (d+1)*(n+1)/(2*m) + (n+1)/(d+1) + 2

/-- The family for a fixed pair of fingerprints contains only certified small carriers. -/
noncomputable def carrierFamily (n t m d : ℕ) (S F : Finset ℕ) : Finset (Finset ℕ) :=
  let C := fingerprintContainer (sumGraph n S) d (n+1) (range (n+1)) F
  if (F∪C).card ≤ containerBudget n t m d then (F∪C).powerset else ∅

noncomputable def denseFamily (n t m d : ℕ) : Finset (Finset ℕ) :=
  ((range (t+1)).powersetCard m).biUnion (fun S =>
    ((range (n+1)).powerset.filter (fun F => F.card ≤ (n+1)/(d+1))).biUnion
      (fun F => carrierFamily n t m d S F))

theorem carrierFamily_card (n t m d : ℕ) (S F : Finset ℕ) :
    (carrierFamily n t m d S F).card ≤ 2^(containerBudget n t m d) := by
  unfold carrierFamily
  dsimp only
  split
  · rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ‹_›
  · simp

theorem denseFamily_card {n t m d : ℕ} (ht : t≤n) :
    (denseFamily n t m d).card ≤ (n+2)^(m+(n+1)/(d+1)) * 2^(containerBudget n t m d) := by
  let E := (range (t+1)).powersetCard m
  let FF := (range (n+1)).powerset.filter (fun F => F.card ≤ (n+1)/(d+1))
  let P := 2^(containerBudget n t m d)
  have he : E.card ≤ (n+2)^m := by
    change ((range (t+1)).powersetCard m).card ≤ _
    rw [card_powersetCard,card_range]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hff : FF.card ≤ (n+2)^((n+1)/(d+1)) := by
    simpa [FF] using card_powerset_card_le_pow (range (n+1)) ((n+1)/(d+1))
  have hU (S : Finset ℕ) :
      (FF.biUnion (fun F => carrierFamily n t m d S F)).card ≤ FF.card*P := by
    exact card_biUnion_le_card_mul FF _ P (fun F _ => carrierFamily_card n t m d S F)
  calc
    (denseFamily n t m d).card ≤ E.card*(FF.card*P) :=
      card_biUnion_le_card_mul E _ _ (fun S _ => hU S)
    _ ≤ (n+2)^m*((n+2)^((n+1)/(d+1))*P) := by gcongr
    _ = _ := by rw [← mul_assoc,← pow_add]

private theorem residual_div_bound {m a b c : ℕ} (hm : 0<m)
    (h : 2*m*c ≤ m*a+b) : c ≤ a/2+b/(2*m)+2 := by
  have ha : a < (a/2+1)*2 := (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
  have hb : b < (b/(2*m)+1)*(2*m) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hma := Nat.mul_lt_mul_of_pos_left ha hm
  have hc : 2*m*c < 2*m*(a/2+b/(2*m)+2) := by nlinarith
  exact Nat.le_of_lt ((Nat.mul_lt_mul_left (by positivity)).mp hc)

theorem carrierBudget_bound {n t m d : ℕ} {S F C : Finset ℕ}
    (ht : t≤n) (hm0 : 1≤m) (hS : S ⊆ range (t+1)) (hm : S.card=m)
    (hF : F.card*(d+1)≤n+1) (hC : C ⊆ range (n+1))
    (hd : ∀ v∈C,(C.filter (sumGraph n S v)).card < d) :
    (F∪C).card ≤ containerBudget n t m d := by
  have hres := residual_size ht hS hm hm0 hC hd
  have hc := residual_div_bound (by omega : 0<m) hres
  have hf : F.card ≤ (n+1)/(d+1) := (Nat.le_div_iff_mul_le (by omega)).2 hF
  have hUF := card_union_le F C
  unfold containerBudget
  omega

theorem prefix_cover {A : Set ℕ} {n t m d : ℕ} (ht : t≤n) (hm0 : 1≤m)
    (_hd0 : 0<d) (hn : ¬ kSum A 3 n) :
    finitePrefix A (t+1) ∈ sparseFamily t m ∨ finitePrefix A (n+1) ∈ denseFamily n t m d := by
  classical
  let I := finitePrefix A (n+1)
  let J := finitePrefix A (t+1)
  have hI : I ⊆ range (n+1) := filter_subset _ _
  have hJ : J ⊆ range (t+1) := filter_subset _ _
  by_cases h : J.card ≤ m
  · exact Or.inl (mem_filter.mpr ⟨mem_powerset.mpr hJ,h⟩)
  · obtain ⟨S,hSJ,hScard⟩ := exists_subset_card_eq (show m≤J.card by omega)
    have hS : S ⊆ range (t+1) := hSJ.trans hJ
    have hInd := sumGraph_independent (S:=S) (I:=I) hn
      (fun x hx => (mem_prefix.mp (hSJ hx)).2) (fun y hy => (mem_prefix.mp hy).2)
    obtain ⟨F,hF,hFcard,hcov,hC,hdeg⟩ := fingerprint_find (sumGraph n S)
      (sumGraph_irrefl n S) d (n+1) (range (n+1)) I (by simp) hI hInd
    let C := fingerprintContainer (sumGraph n S) d (n+1) (range (n+1)) F
    have hFcard' : F.card*(d+1) ≤ n+1 := by simpa using hFcard
    have hU := carrierBudget_bound ht hm0 hS hScard hFcard' hC hdeg
    have hFsmall : F.card ≤ (n+1)/(d+1) := (Nat.le_div_iff_mul_le (by omega)).2 hFcard'
    apply Or.inr
    unfold denseFamily
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS,hScard⟩,?_⟩
    refine mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hF,hFsmall⟩,?_⟩
    simpa only [carrierFamily, hU, ite_true, mem_powerset] using hcov

end NonbasisDimension
