module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace NonbasisDimension

open Finset
open scoped Classical

/-- An eligible vertex has at least the prescribed number of neighbours
inside the current active set. -/
def Eligible (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (d : ℕ) (V : Finset ℕ) : Prop :=
  ∃ v ∈ V, d ≤ (V.filter (adj v)).card

noncomputable def eligibleVertex (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (d : ℕ) (V : Finset ℕ) (h : Eligible adj d V) : ℕ :=
  Classical.choose h

theorem eligibleVertex_mem (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (d : ℕ) (V : Finset ℕ) (h : Eligible adj d V) :
    eligibleVertex adj d V h ∈ V :=
  (Classical.choose_spec h).1

theorem eligibleVertex_degree (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (d : ℕ) (V : Finset ℕ) (h : Eligible adj d V) :
    d ≤ (V.filter (adj (eligibleVertex adj d V h))).card :=
  (Classical.choose_spec h).2

def closedNeighbours (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (V : Finset ℕ) (v : ℕ) : Finset ℕ :=
  insert v (V.filter (adj v))

theorem closedNeighbours_subset (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) :
    closedNeighbours adj V v ⊆ V := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hv
  · exact (mem_filter.mp hx).1

theorem closedNeighbours_card (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hirr : ∀ x, ¬ adj x x) (V : Finset ℕ) (v : ℕ) :
    (closedNeighbours adj V v).card = (V.filter (adj v)).card + 1 := by
  unfold closedNeighbours
  apply card_insert_of_notMem
  intro hm
  exact hirr v (mem_filter.mp hm).2

/-- Replay the deterministic deletion procedure from its fingerprint alone.
The fuel is a bound on the number of active vertices. -/
noncomputable def fingerprintContainer (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (d : ℕ) : ℕ → Finset ℕ → Finset ℕ → Finset ℕ
  | 0, V, _ => V
  | fuel+1, V, F =>
    if h : Eligible adj d V then
      let v := eligibleVertex adj d V h
      if v ∈ F then
        fingerprintContainer adj d fuel (V \ closedNeighbours adj V v) F
      else
        fingerprintContainer adj d fuel (V.erase v) F
    else V

/-- The deletion replay does not see changes to a fingerprint outside the
active set. -/
theorem fingerprintContainer_congr (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (d fuel : ℕ) (V F G : Finset ℕ)
    (hFG : ∀ x ∈ V, x ∈ F ↔ x ∈ G) :
    fingerprintContainer adj d fuel V F = fingerprintContainer adj d fuel V G := by
  induction fuel generalizing V F G with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : Eligible adj d V
    · simp only [fingerprintContainer, dite_eq_left h]
      let v := eligibleVertex adj d V h
      change (if v ∈ F then fingerprintContainer adj d fuel (V \ closedNeighbours adj V v) F
        else fingerprintContainer adj d fuel (V.erase v) F) =
        (if v ∈ G then fingerprintContainer adj d fuel (V \ closedNeighbours adj V v) G
        else fingerprintContainer adj d fuel (V.erase v) G)
      have hv : v ∈ V := eligibleVertex_mem adj d V h
      have he : v ∈ F ↔ v ∈ G := hFG v hv
      by_cases hF : v ∈ F
      · have hG := he.mp hF
        simp only [hF, hG, ite_true]
        apply ih
        intro x hx
        exact hFG x (mem_sdiff.mp hx).1
      · have hG : v ∉ G := fun hG => hF (he.mpr hG)
        simp only [hF, hG, ite_false]
        apply ih
        intro x hx
        exact hFG x (mem_erase.mp hx).2
    · simp only [fingerprintContainer, dite_eq_right h]

theorem fingerprint_find (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hirr : ∀ x, ¬ adj x x) (d fuel : ℕ) (V I : Finset ℕ)
    (hfuel : V.card ≤ fuel) (hIV : I ⊆ V)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) :
    ∃ F ⊆ V, F.card * (d+1) ≤ V.card ∧
      I ⊆ F ∪ fingerprintContainer adj d fuel V F ∧
      fingerprintContainer adj d fuel V F ⊆ V ∧
      ∀ v ∈ fingerprintContainer adj d fuel V F,
        ((fingerprintContainer adj d fuel V F).filter (adj v)).card < d := by
  induction fuel generalizing V I with
  | zero =>
    have hv : V = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have hi : I = ∅ := subset_empty.mp (hv ▸ hIV)
    subst V; subst I
    exact ⟨∅, by simp, by simp, by simp [fingerprintContainer],
      by simp [fingerprintContainer], by simp [fingerprintContainer]⟩
  | succ fuel ih =>
    by_cases h : Eligible adj d V
    · let v := eligibleVertex adj d V h
      have hv : v ∈ V := eligibleVertex_mem adj d V h
      have hdeg : d ≤ (V.filter (adj v)).card := eligibleVertex_degree adj d V h
      by_cases hvi : v ∈ I
      · let W := V \ closedNeighbours adj V v
        have hWV : W ⊆ V := sdiff_subset
        have hnv : v ∉ W := by simp [W, closedNeighbours]
        have hWcard : W.card + (d+1) ≤ V.card := by
          have he := card_sdiff_add_card_eq_card (closedNeighbours_subset adj hv)
          have hc := closedNeighbours_card adj hirr V v
          change W.card + (closedNeighbours adj V v).card = V.card at he
          omega
        have hWfuel : W.card ≤ fuel := by omega
        have hIW : I.erase v ⊆ W := by
          intro x hx
          rcases mem_erase.mp hx with ⟨hne,hxI⟩
          apply mem_sdiff.mpr
          refine ⟨hIV hxI, ?_⟩
          intro hx
          rcases mem_insert.mp hx with he | he
          · exact hne he
          · exact hind v hvi x hxI (mem_filter.mp he).2
        have hind' : ∀ x ∈ I.erase v, ∀ y ∈ I.erase v, ¬ adj x y := by
          intro x hx y hy
          exact hind x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
        obtain ⟨F, hFW, hcard, hcover, hCont, hsmall⟩ :=
          ih W (I.erase v) hWfuel hIW hind'
        let F' := insert v F
        have hF'V : F' ⊆ V := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hv
          · exact hWV (hFW hx)
        have hnotF : v ∉ F := fun hm => hnv (hFW hm)
        have hF'card : F'.card * (d+1) ≤ V.card := by
          have he : F'.card = F.card+1 := card_insert_of_notMem hnotF
          rw [he, Nat.add_mul, Nat.one_mul]
          omega
        have hreplay :
            fingerprintContainer adj d (fuel+1) V F' =
            fingerprintContainer adj d fuel W F := by
          have hvF' : v ∈ F' := mem_insert_self _ _
          have he :
              fingerprintContainer adj d fuel W F' =
              fingerprintContainer adj d fuel W F := by
            apply fingerprintContainer_congr
            intro x hx
            have heq : x ≠ v := fun heq => hnv (heq ▸ hx)
            simp [F', heq]
          simp only [fingerprintContainer, dite_eq_left h]
          change (if v ∈ F' then fingerprintContainer adj d fuel W F'
            else fingerprintContainer adj d fuel (V.erase v) F') = _
          simpa only [hvF', ite_true] using he
        refine ⟨F', hF'V, hF'card, ?_, ?_, ?_⟩
        · rw [hreplay]
          intro x hx
          by_cases he : x = v
          · exact mem_union_left _ (he ▸ mem_insert_self v F)
          · have hh := hcover (mem_erase.mpr ⟨he,hx⟩)
            rcases mem_union.mp hh with hm | hm
            · exact mem_union_left _ (mem_insert_of_mem hm)
            · exact mem_union_right _ hm
        · rw [hreplay]
          exact hCont.trans hWV
        · rw [hreplay]
          exact hsmall
      · let W := V.erase v
        have hWV : W ⊆ V := erase_subset _ _
        have hnv : v ∉ W := notMem_erase _ _
        have hWcard : W.card + 1 = V.card := by
          change (V.erase v).card + 1 = V.card
          rw [card_erase_of_mem hv]
          have hp : 0 < V.card := card_pos.mpr ⟨v,hv⟩
          omega
        have hWfuel : W.card ≤ fuel := by omega
        have hIW : I ⊆ W := by
          intro x hx
          apply mem_erase.mpr
          refine ⟨?_, hIV hx⟩
          intro he
          exact hvi (he ▸ hx)
        obtain ⟨F,hFW,hcard,hcover,hCont,hsmall⟩ :=
          ih W I hWfuel hIW hind
        have hnotF : v ∉ F := fun hm => hnv (hFW hm)
        have hreplay : fingerprintContainer adj d (fuel+1) V F =
            fingerprintContainer adj d fuel W F := by
          simp only [fingerprintContainer, dite_eq_left h]
          change (if v ∈ F then fingerprintContainer adj d fuel
              (V \ closedNeighbours adj V v) F
            else fingerprintContainer adj d fuel W F) = _
          simp only [hnotF, ite_false]
        refine ⟨F,hFW.trans hWV,by omega,?_,?_,?_⟩
        · rw [hreplay]; exact hcover
        · rw [hreplay]; exact hCont.trans hWV
        · rw [hreplay]; exact hsmall
    · have hsmall : ∀ v ∈ V, (V.filter (adj v)).card < d := by
        intro v hv
        exact Nat.lt_of_not_ge (fun hdeg => h ⟨v,hv,hdeg⟩)
      refine ⟨∅, empty_subset _, by simp, ?_, ?_, ?_⟩
      · simpa only [fingerprintContainer, dite_eq_right h, empty_union] using hIV
      · simp only [fingerprintContainer, dite_eq_right h, Subset.rfl]
      · simpa only [fingerprintContainer, dite_eq_right h] using hsmall

/-- The same decoder works for every independent subset of the ground set.
Every selected fingerprint vertex removes at least `d+1` active vertices,
and the remaining container has all internal degrees strictly below `d`. -/
theorem fingerprint_cover (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (_hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (d : ℕ) (_hd : 0 < d) (U : Finset ℕ) :
    ∃ C : Finset ℕ → Finset ℕ, ∀ I ⊆ U,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) →
      ∃ F ⊆ U, F.card * (d+1) ≤ U.card ∧
        I ⊆ F ∪ C F ∧ C F ⊆ U ∧
        ∀ v ∈ C F, ((C F).filter (adj v)).card < d := by
  refine ⟨fingerprintContainer adj d U.card U, ?_⟩
  intro I hIU hind
  exact fingerprint_find adj hirr d U.card U I le_rfl hIU hind

/-- A geometric sum, including the zeroth term, is bounded by the
binomial expansion with all coefficients at least one. -/
theorem sum_range_powers_le (a m : ℕ) :
    (∑ i ∈ range (m+1), a^i) ≤ (a+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ (a+1), pow_succ a]
    have hpow : a^m ≤ (a+1)^m := Nat.pow_le_pow_left (by omega) _
    have hmul := Nat.mul_le_mul_right a hpow
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Count all subsets of the ground set of size at most `m`.
The bound works also at `m=0` and for the empty ground set. -/
theorem card_powerset_card_le_pow (U : Finset ℕ) (m : ℕ) :
    (U.powerset.filter (fun F => F.card ≤ m)).card ≤ (U.card+1)^m := by
  classical
  have he : U.powerset.filter (fun F => F.card ≤ m) =
      (range (m+1)).biUnion (fun i => U.powersetCard i) := by
    ext F
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro h
      exact ⟨F.card, by omega, h.1, rfl⟩
    · rintro ⟨i, hi, hFU, hcard⟩
      exact ⟨hFU, by omega⟩
  rw [he]
  calc
    _ ≤ ∑ i ∈ range (m+1), (U.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (m+1), U.card^i := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard]
      exact Nat.choose_le_pow _ _
    _ ≤ _ := sum_range_powers_le _ _

end NonbasisDimension
