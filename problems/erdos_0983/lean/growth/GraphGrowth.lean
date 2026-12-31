module
public import Mathlib.Tactic
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq β]

def edgeInside (C : Finset α) (g h : α→β) (V : Finset β) : Finset α :=
  C.filter (fun e => g e∈V ∧ h e∈V)

def edgeIncident (C : Finset α) (g h : α→β) (V : Finset β) : Finset α :=
  C.filter (fun e => g e∈V ∨ h e∈V)

def edgeDegree (C : Finset α) (g h : α→β) (v : β) : ℕ :=
  (C.filter (fun e => g e=v ∨ h e=v)).card

def edgeVertices (C : Finset α) (g h : α→β) : Finset β :=
  C.image g ∪ C.image h

theorem edgeInside_subset (C : Finset α) (g h : α→β) (V : Finset β) :
    edgeInside C g h V⊆C := filter_subset _ _

theorem edgeVertices_subset_inside (C : Finset α) (g h : α→β) (V : Finset β) :
    edgeVertices (edgeInside C g h V) g h⊆V := by
  intro v hv
  rcases mem_union.mp hv with H|H
  · obtain ⟨e,he,rfl⟩ := mem_image.mp H
    exact (mem_filter.mp he).2.1
  · obtain ⟨e,he,rfl⟩ := mem_image.mp H
    exact (mem_filter.mp he).2.2

theorem edgeVertices_mono {C D : Finset α} (g h : α→β) (hle:C⊆D) :
    edgeVertices C g h⊆edgeVertices D g h :=
  union_subset_union (image_subset_image hle) (image_subset_image hle)

theorem edgeVertices_union [DecidableEq α] (C D : Finset α) (g h : α→β) :
    edgeVertices (C∪D) g h=edgeVertices C g h∪edgeVertices D g h := by
  simp only [edgeVertices,image_union]
  ext v
  simp only [mem_union]
  tauto

theorem edgeInside_erase_count (C : Finset α) (g h : α→β) (V : Finset β) (v : β) :
    (edgeInside C g h (V.erase v)).card+edgeDegree (edgeInside C g h V) g h v =
      (edgeInside C g h V).card := by
  have H := card_filter_add_card_filter_not
    (s:=edgeInside C g h V) (p:=fun e => g e=v ∨ h e=v)
  have he : (edgeInside C g h V).filter (fun e=>¬(g e=v∨h e=v)) =
      edgeInside C g h (V.erase v) := by
    ext e
    simp only [edgeInside,mem_filter,mem_erase]
    tauto
  rw [he] at H
  change edgeDegree (edgeInside C g h V) g h v + _ = _ at H
  omega

theorem graph_prune (C : Finset α) (g h : α→β) (V : Finset β) (d : ℕ)
    (hV : edgeVertices C g h⊆V) (hE : d*V.card<C.card) :
    ∃ W⊆V, W.Nonempty ∧ d*W.card<(edgeInside C g h W).card ∧
      ∀ v∈W,d≤edgeDegree (edgeInside C g h W) g h v := by
  classical
  let good := V.powerset.filter (fun W => d*W.card<(edgeInside C g h W).card)
  have hself : edgeInside C g h V=C := by
    apply filter_eq_self.mpr
    intro e he
    exact ⟨hV (mem_union_left _ (mem_image.mpr ⟨e,he,rfl⟩)),
      hV (mem_union_right _ (mem_image.mpr ⟨e,he,rfl⟩))⟩
  have hgood : good.Nonempty := ⟨V,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by simpa [hself] using hE⟩⟩
  obtain ⟨W,hW,hmin⟩ := exists_min_image good Finset.card hgood
  have hW' := mem_filter.mp hW
  have hWsub := mem_powerset.mp hW'.1
  have hWne : W.Nonempty := by
    by_contra! h
    rw [h] at hW'
    simp [edgeInside] at hW'
  refine ⟨W,hWsub,hWne,hW'.2,?_⟩
  intro v hv
  by_contra! H
  have hc := edgeInside_erase_count C g h W v
  have hwc := card_erase_of_mem hv
  have he : W.erase v∈good := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ((erase_subset _ _).trans hWsub),?_⟩
    rw [hwc]
    have hWc : 0<W.card := card_pos.mpr hWne
    have H' : d*(W.card-1)+d=d*W.card := by
      rw [←Nat.mul_succ]
      congr
      omega
    omega
  have J := hmin _ he
  rw [card_erase_of_mem hv] at J
  have := card_pos.mpr hWne
  omega


def ball (C : Finset α) (g h : α→β) (v : β) : ℕ→Finset β
  | 0 => {v}
  | i+1 => ball C g h v i ∪ edgeVertices (edgeIncident C g h (ball C g h v i)) g h

theorem ball_mono (C : Finset α) (g h : α→β) (v : β) :
    Monotone (ball C g h v) :=
  monotone_nat_of_le_succ (fun _i => subset_union_left)

theorem ball_root (C : Finset α) (g h : α→β) (v : β) (i : ℕ) :
    v∈ball C g h v i :=
  ball_mono C g h v (Nat.zero_le i) (mem_singleton_self _)

theorem ball_subset {C : Finset α} {g h : α→β} {W : Finset β} {v : β}
    (hW : edgeVertices C g h⊆W) (hv : v∈W) :
    ∀ i,ball C g h v i⊆W := by
  intro i
  induction i with
  | zero => exact singleton_subset_iff.mpr hv
  | succ i ih =>
    exact union_subset ih ((edgeVertices_mono g h (filter_subset _ _)).trans hW)

theorem edgeIncident_inside_ball (C : Finset α) (g h : α→β) (v : β) (i : ℕ) :
    edgeIncident C g h (ball C g h v i)⊆edgeInside C g h (ball C g h v (i+1)) := by
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,
    mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨e,he,rfl⟩)),
    mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨e,he,rfl⟩))⟩

theorem degree_sum_incident_le (C : Finset α) (g h : α→β) (W : Finset β) :
    ∑ v∈W,edgeDegree C g h v≤2*(edgeIncident C g h W).card := by
  classical
  calc
    _ = ∑ v∈W, ∑ e∈C, if g e=v∨h e=v then 1 else 0 := by
      apply sum_congr rfl
      intro v hv
      simp only [edgeDegree,card_eq_sum_ones,sum_filter]
    _ = ∑ e∈C, ∑ v∈W, if g e=v∨h e=v then 1 else 0 := sum_comm
    _ ≤ ∑ e∈C, if g e∈W∨h e∈W then 2 else 0 := by
      apply sum_le_sum
      intro e he
      rw [←sum_filter]
      by_cases H : g e∈W∨h e∈W
      · rw [ite_eq_left H,←card_eq_sum_ones]
        calc
          _ ≤ ({g e,h e}:Finset β).card := card_le_card (by
            intro v hv
            have := (mem_filter.mp hv).2
            simp only [mem_insert,mem_singleton]
            rcases this with H|H <;> simp [H])
          _ ≤ 2 := card_insert_le _ _ |>.trans (by simp)
      · rw [ite_eq_right H]
        apply le_of_eq
        apply sum_eq_zero
        intro v hv
        have J := mem_filter.mp hv
        exact (H (J.2.elim (fun h => Or.inl (h.symm ▸ J.1))
          (fun h => Or.inr (h.symm ▸ J.1)))).elim
    _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem exists_excess_ball {C : Finset α} {g h : α→β} {W : Finset β} {v : β} {d l : ℕ}
    (hW : edgeVertices C g h⊆W) (hv : v∈W)
    (hdeg : ∀ a∈W,d≤edgeDegree C g h a)
    (hpaths : W.card<(d/2)^l) :
    ∃ i≤l,(ball C g h v i).card<(edgeInside C g h (ball C g h v i)).card := by
  classical
  by_contra! hno
  have H : ∀ i≤l,(d/2)^i≤(ball C g h v i).card := by
    intro i hi
    induction i with
    | zero => simp [ball]
    | succ i ih =>
      have hB := ball_subset hW hv i
      have hdeg_sum : d*(ball C g h v i).card≤∑ a∈ball C g h v i,edgeDegree C g h a := by
        calc
          _ = ∑ a∈ball C g h v i,d := by simp [Nat.mul_comm]
          _ ≤ _ := sum_le_sum (fun a ha=>hdeg a (hB ha))
      have hE := degree_sum_incident_le C g h (ball C g h v i)
      have hI := card_le_card (edgeIncident_inside_ball C g h v i)
      have hball : d*(ball C g h v i).card≤2*(ball C g h v (i+1)).card :=
        hdeg_sum.trans (hE.trans (Nat.mul_le_mul_left 2 (hI.trans (hno _ hi))))
      have hhalf : (d/2)*(ball C g h v i).card≤(ball C g h v (i+1)).card := by
        have H' : 2*(d/2)≤d := by omega
        have HH := (Nat.mul_le_mul_right (ball C g h v i).card H').trans hball
        rw [mul_assoc] at HH
        omega
      rw [pow_succ,mul_comm]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans hhalf
  exact (not_lt_of_ge ((H l le_rfl).trans (card_le_card (ball_subset hW hv l)))) hpaths

end Erdos983Intermediate.Growth
