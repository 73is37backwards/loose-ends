module
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sups
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic
@[expose] public section

namespace SignedDaisies
open Finset
open scoped BigOperators Topology
noncomputable section

abbrev EdgeFamily (n : ℕ) := Finset (Finset (Fin n))
abbrev ForbiddenFamily := ∀ n : ℕ, ℕ → EdgeFamily n → Prop

/-- The deletion and the link of one vertex, indexed by the remaining n vertices. -/
def deleteVertex {n : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1)) : EdgeFamily n := by
  classical
  exact univ.filter (fun S => S.map v.succAboveEmb ∈ E)

def linkVertex {n : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1)) : EdgeFamily n := by
  classical
  exact univ.filter (fun S => insert v (S.map v.succAboveEmb) ∈ E)

@[simp] theorem mem_deleteVertex {n : ℕ} {v : Fin (n+1)} {E : EdgeFamily (n+1)}
    {S : Finset (Fin n)} : S ∈ deleteVertex v E ↔ S.map v.succAboveEmb ∈ E := by
  classical simp [deleteVertex]

@[simp] theorem mem_linkVertex {n : ℕ} {v : Fin (n+1)} {E : EdgeFamily (n+1)}
    {S : Finset (Fin n)} : S ∈ linkVertex v E ↔ insert v (S.map v.succAboveEmb) ∈ E := by
  classical simp [linkVertex]

@[simp] theorem deletedVertex_not_mem {n : ℕ} (v : Fin (n+1)) (S : Finset (Fin n)) :
    v ∉ S.map v.succAboveEmb := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  exact Fin.succAbove_ne _ _ hi

private theorem exists_preimage_of_not_mem {n : ℕ} (v : Fin (n+1))
    (S : Finset (Fin (n+1))) (hv : v ∉ S) : ∃ T : Finset (Fin n), T.map v.succAboveEmb = S := by
  classical
  refine ⟨univ.filter (fun i => v.succAbove i ∈ S), ?_⟩
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.coe_succAboveEmb]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  · intro hx
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (show x ≠ v from fun h => hv (h ▸ hx))
    exact ⟨i,hi.symm ▸ hx,hi⟩

private def mapSetEmbedding {n : ℕ} (v : Fin (n+1)) : Finset (Fin n) ↪ Finset (Fin (n+1)) :=
  ⟨Finset.map v.succAboveEmb, Finset.map_injective _⟩

private def insertSetEmbedding {n : ℕ} (v : Fin (n+1)) :
    Finset (Fin n) ↪ Finset (Fin (n+1)) :=
  ⟨fun S => insert v (S.map v.succAboveEmb), by
    intro S T he
    apply (Finset.map_injective v.succAboveEmb)
    have he' := congrArg (fun U : Finset (Fin (n+1)) => U.erase v) he
    change (insert v (S.map v.succAboveEmb)).erase v =
      (insert v (T.map v.succAboveEmb)).erase v at he'
    rw [erase_insert (deletedVertex_not_mem v S), erase_insert (deletedVertex_not_mem v T)] at he'
    exact he'⟩

private theorem delete_card_eq {n : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1)) :
    (deleteVertex v E).card = (E.filter (fun S => v ∉ S)).card := by
  classical
  have he : (deleteVertex v E).map (mapSetEmbedding v) = E.filter (fun S => v ∉ S) := by
    ext S
    simp only [mem_map, mem_deleteVertex, mem_filter, mapSetEmbedding, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨T,hT,rfl⟩
      exact ⟨hT,deletedVertex_not_mem v T⟩
    · rintro ⟨hS,hv⟩
      obtain ⟨T,hT⟩ := exists_preimage_of_not_mem v S hv
      exact ⟨T,hT.symm ▸ hS,hT⟩
  rw [← he,card_map]

private theorem link_card_eq {n : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1)) :
    (linkVertex v E).card = (E.filter (fun S => v ∈ S)).card := by
  classical
  have he : (linkVertex v E).map (insertSetEmbedding v) = E.filter (fun S => v ∈ S) := by
    ext S
    simp only [mem_map, mem_linkVertex, mem_filter, insertSetEmbedding]
    constructor
    · rintro ⟨T,hT,rfl⟩
      exact ⟨hT,mem_insert_self _ _⟩
    · rintro ⟨hS,hv⟩
      obtain ⟨T,hT⟩ := exists_preimage_of_not_mem v (S.erase v) (notMem_erase _ _)
      have hh : insert v (T.map v.succAboveEmb) = S := by rw [hT,insert_erase hv]
      exact ⟨T,hh.symm ▸ hS,hh⟩
  rw [← he,card_map]

/-- Exact counting of surviving edges over all vertex deletions. -/
theorem sum_delete_card {n r : ℕ} (E : EdgeFamily (n+1))
    (hE : E ⊆ (univ : Finset (Fin (n+1))).powersetCard r) :
    ∑ v : Fin (n+1), (deleteVertex v E).card = (n+1-r)*E.card := by
  classical
  calc
    _ = ∑ v : Fin (n+1), ∑ S ∈ E, if v ∉ S then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      rw [delete_card_eq]
      simpa only [Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun S : Finset (Fin (n+1)) => v ∉ S) E).symm
    _ = ∑ S ∈ E, ∑ v : Fin (n+1), if v ∉ S then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ E, (n+1-r) := by
      apply sum_congr rfl
      intro S hS
      have hc : S.card = r := (mem_powersetCard.mp (hE hS)).2
      have he : (univ : Finset (Fin (n+1))).filter (fun v => v ∉ S) = univ \ S := by ext v; simp
      calc
        _ = ((univ : Finset (Fin (n+1))).filter (fun v => v ∉ S)).card := by
          simpa only [Nat.cast_id] using
            (Finset.sum_boole (R := ℕ) (fun v => v ∉ S) univ)
        _ = _ := by
          rw [he,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hc]
    _ = _ := by simp [Nat.mul_comm]

/-- Exact counting of surviving edges over all vertex links. -/
theorem sum_link_card {n r : ℕ} (E : EdgeFamily (n+1))
    (hE : E ⊆ (univ : Finset (Fin (n+1))).powersetCard r) :
    ∑ v : Fin (n+1), (linkVertex v E).card = r*E.card := by
  classical
  calc
    _ = ∑ v : Fin (n+1), ∑ S ∈ E, if v ∈ S then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      rw [link_card_eq]
      simpa only [Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun S : Finset (Fin (n+1)) => v ∈ S) E).symm
    _ = ∑ S ∈ E, ∑ v : Fin (n+1), if v ∈ S then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ E, r := by
      apply sum_congr rfl
      intro S hS
      have hc : S.card = r := (mem_powersetCard.mp (hE hS)).2
      have he : (univ : Finset (Fin (n+1))).filter (fun v => v ∈ S) = S := by ext v; simp
      calc
        _ = ((univ : Finset (Fin (n+1))).filter (fun v => v ∈ S)).card := by
          simpa only [Nat.cast_id] using
            (Finset.sum_boole (R := ℕ) (fun v => v ∈ S) univ)
        _ = _ := by rw [he,hc]
    _ = _ := by simp [Nat.mul_comm]

theorem delete_uniform {n r : ℕ} {E : EdgeFamily (n+1)} (v : Fin (n+1))
    (hE : E ⊆ (univ : Finset (Fin (n+1))).powersetCard r) :
    deleteVertex v E ⊆ (univ : Finset (Fin n)).powersetCard r := by
  intro S hS
  have hc := (mem_powersetCard.mp (hE (mem_deleteVertex.mp hS))).2
  exact mem_powersetCard.mpr ⟨subset_univ _, by simpa using hc⟩

theorem link_uniform {n r : ℕ} {E : EdgeFamily (n+1)} (v : Fin (n+1))
    (hE : E ⊆ (univ : Finset (Fin (n+1))).powersetCard (r+1)) :
    linkVertex v E ⊆ (univ : Finset (Fin n)).powersetCard r := by
  intro S hS
  have hc := (mem_powersetCard.mp (hE (mem_linkVertex.mp hS))).2
  rw [card_insert_of_notMem (deletedVertex_not_mem v S),card_map] at hc
  exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩

/-- The actual maximal edge count and density for a family of forbidden copies. -/
def admissibleFamilies (P : ForbiddenFamily) (n r : ℕ) : Finset (EdgeFamily n) := by
  classical
  exact univ.powerset.filter (fun E => E ⊆ (univ : Finset (Fin n)).powersetCard r ∧ ¬ P n r E)

def maxEdges (P : ForbiddenFamily) (n r : ℕ) : ℕ :=
  (admissibleFamilies P n r).sup (fun E => E.card)

def turanFinite (P : ForbiddenFamily) (n r : ℕ) : ℝ :=
  (maxEdges P n r : ℝ) / (n.choose r : ℝ)

@[simp] theorem mem_admissibleFamilies {P : ForbiddenFamily} {n r : ℕ} {E : EdgeFamily n} :
    E ∈ admissibleFamilies P n r ↔ E ⊆ (univ : Finset (Fin n)).powersetCard r ∧ ¬ P n r E := by
  classical simp [admissibleFamilies]

theorem card_le_maxEdges {P : ForbiddenFamily} {n r : ℕ} {E : EdgeFamily n}
    (hE : E ∈ admissibleFamilies P n r) : E.card ≤ maxEdges P n r :=
  le_sup hE

theorem turanFinite_nonneg (P : ForbiddenFamily) (n r : ℕ) : 0 ≤ turanFinite P n r := by
  unfold turanFinite
  positivity

/-- Heredity under deletion of one vertex implies decrease of the finite
normalized extremal edge count on its nontrivial range. -/
theorem turanFinite_delete {P : ForbiddenFamily} {n r : ℕ} (hr : r ≤ n)
    (hP : ∀ (v : Fin (n+1)) (E : EdgeFamily (n+1)),
      ¬ P (n+1) r E → ¬ P n r (deleteVertex v E)) :
    turanFinite P (n+1) r ≤ turanFinite P n r := by
  classical
  by_cases hf : (admissibleFamilies P (n+1) r).Nonempty
  · obtain ⟨E,hE,hmax⟩ := Finset.exists_mem_eq_sup _ hf (fun E : EdgeFamily (n+1) => E.card)
    have hbound : ∑ v : Fin (n+1), (deleteVertex v E).card ≤ (n+1)*maxEdges P n r := by
      calc
        _ ≤ ∑ _v : Fin (n+1), maxEdges P n r := by
          apply sum_le_sum
          intro v hv
          obtain ⟨hu,hf⟩ := mem_admissibleFamilies.mp hE
          exact card_le_maxEdges (mem_admissibleFamilies.mpr ⟨delete_uniform v hu,hP v E hf⟩)
        _ = _ := by simp
    rw [sum_delete_card E (mem_admissibleFamilies.mp hE).1] at hbound
    have hb : (n+1-r)*maxEdges P (n+1) r ≤ (n+1)*maxEdges P n r := by
      rw [show maxEdges P (n+1) r = E.card from hmax]
      exact hbound
    have h1 : (0:ℝ) < ((n+1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r≤n+1)
    have h2 : (0:ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    unfold turanFinite
    apply (div_le_div_iff₀ h1 h2).2
    have heq : (n.choose r:ℝ)*(n+1:ℕ) = ((n+1).choose r:ℝ)*(n+1-r:ℕ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n r
    have hbR : ((n+1-r:ℕ):ℝ)*(maxEdges P (n+1) r:ℝ) ≤ ((n+1:ℕ):ℝ)*(maxEdges P n r:ℝ) := by
      exact_mod_cast hb
    apply (mul_le_mul_iff_right₀ (by exact_mod_cast (show 0<n+1-r by omega) : (0:ℝ)<(n+1-r:ℕ))).mp
    calc
      _ = ((n+1-r:ℕ):ℝ)*(maxEdges P (n+1) r:ℝ)*(n.choose r:ℝ) := by ring
      _ ≤ ((n+1:ℕ):ℝ)*(maxEdges P n r:ℝ)*(n.choose r:ℝ) :=
        mul_le_mul_of_nonneg_right hbR h2.le
      _ = (maxEdges P n r:ℝ)*((n.choose r:ℝ)*(n+1:ℕ)) := by ring
      _ = _ := by rw [heq]; ring
  · have hzero : maxEdges P (n+1) r = 0 := by
      simp [maxEdges,not_nonempty_iff_eq_empty.mp hf]
    simpa [turanFinite,hzero] using turanFinite_nonneg P n r

/-- A forbidden configuration in a link would extend to the next augmentation.
The normalized extremal density therefore cannot increase under augmentation. -/
theorem turanFinite_link {P : ForbiddenFamily} {n r : ℕ} (hr : r ≤ n)
    (hP : ∀ (v : Fin (n+1)) (E : EdgeFamily (n+1)),
      ¬ P (n+1) (r+1) E → ¬ P n r (linkVertex v E)) :
    turanFinite P (n+1) (r+1) ≤ turanFinite P n r := by
  classical
  by_cases hf : (admissibleFamilies P (n+1) (r+1)).Nonempty
  · obtain ⟨E,hE,hmax⟩ := Finset.exists_mem_eq_sup _ hf (fun E : EdgeFamily (n+1) => E.card)
    have hbound : ∑ v : Fin (n+1), (linkVertex v E).card ≤ (n+1)*maxEdges P n r := by
      calc
        _ ≤ ∑ _v : Fin (n+1), maxEdges P n r := by
          apply sum_le_sum
          intro v hv
          obtain ⟨hu,hf⟩ := mem_admissibleFamilies.mp hE
          exact card_le_maxEdges (mem_admissibleFamilies.mpr ⟨link_uniform v hu,hP v E hf⟩)
        _ = _ := by simp
    rw [sum_link_card E (mem_admissibleFamilies.mp hE).1] at hbound
    have hb : (r+1)*maxEdges P (n+1) (r+1) ≤ (n+1)*maxEdges P n r := by
      rw [show maxEdges P (n+1) (r+1) = E.card from hmax]
      exact hbound
    have h1 : (0:ℝ) < ((n+1).choose (r+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r+1≤n+1)
    have h2 : (0:ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    unfold turanFinite
    apply (div_le_div_iff₀ h1 h2).2
    have heq : (n.choose r:ℝ)*(n+1:ℕ) = ((n+1).choose (r+1):ℝ)*(r+1:ℕ) := by
      exact_mod_cast (show n.choose r * (n+1) = (n+1).choose (r+1) * (r+1) by
        rw [Nat.mul_comm (n.choose r) (n+1),Nat.add_one_mul_choose_eq])
    have hbR : ((r+1:ℕ):ℝ)*(maxEdges P (n+1) (r+1):ℝ) ≤ ((n+1:ℕ):ℝ)*(maxEdges P n r:ℝ) := by
      exact_mod_cast hb
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<(r+1:ℕ))).mp
    calc
      _ = ((r+1:ℕ):ℝ)*(maxEdges P (n+1) (r+1):ℝ)*(n.choose r:ℝ) := by ring
      _ ≤ ((n+1:ℕ):ℝ)*(maxEdges P n r:ℝ)*(n.choose r:ℝ) :=
        mul_le_mul_of_nonneg_right hbR h2.le
      _ = (maxEdges P n r:ℝ)*((n.choose r:ℝ)*(n+1:ℕ)) := by ring
      _ = _ := by rw [heq]; ring
  · have hzero : maxEdges P (n+1) (r+1) = 0 := by
      simp [maxEdges,not_nonempty_iff_eq_empty.mp hf]
    simpa [turanFinite,hzero] using turanFinite_nonneg P n r

end
end SignedDaisies
