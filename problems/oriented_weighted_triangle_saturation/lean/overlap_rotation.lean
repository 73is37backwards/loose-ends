module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_copy

@[expose] public section

namespace OrientedBlowup

theorem triangleArc_prime : IsPrime triangleArc := by
  classical
  intro M hm
  by_contra hn
  push Not at hn
  obtain ⟨i, hi, j, hj, hij⟩ := hn.1
  have E : ∃ k, k ∉ M := by
    by_contra h
    push Not at h
    exact hn.2 (Set.eq_univ_of_forall h)
  obtain ⟨k, hk⟩ := E
  have k1 : k ≠ i := fun e => hk (e.symm ▸ hi)
  have k2 : k ≠ j := fun e => hk (e.symm ▸ hj)
  have third : ∀ a b c, a ≠ b → c ≠ a → c ≠ b →
      ¬ (triangleArc c a ↔ triangleArc c b) := by decide +kernel
  exact third i j k hij k1 k2 (hm k hk i hi j hj)

theorem triangleArc_mixed : MixedIncidence triangleArc := by
  unfold MixedIncidence
  decide

def triangleRotate (d i : Fin 3) : Fin 3 := ⟨(i.val + d.val) % 3, Nat.mod_lt _ (by decide +kernel)⟩

theorem triangleRotate_injective (d : Fin 3) : Function.Injective (triangleRotate d) :=
  (by decide +kernel : ∀ d i j, triangleRotate d i = triangleRotate d j → i = j) d

theorem triangleRotate_at_zero : ∀ d, triangleRotate d 0 = d := by decide +kernel

theorem triangleRotate_from_origin :
    ∀ i j d : Fin 3, i ≠ 0 → j ≠ d →
      (triangleArc 0 i ↔ triangleArc d j) →
      (triangleArc i 0 ↔ triangleArc j d) → j = triangleRotate d i := by decide +kernel

theorem triangleRotate_nonzero_ne_self :
    ∀ d i : Fin 3, d ≠ 0 → triangleRotate d i ≠ i := by decide +kernel

namespace WeightedCopy

variable {V I : Type*} [DecidableEq V] [Fintype I] {A : V → V → Prop}
variable {Q : I → I → Prop} {w : I → ℕ} {w3 : Fin 3 → ℕ}

noncomputable def indexOn (C : WeightedCopy A Q w) (S : Finset V)
    (hS : S ⊆ C.carrier) (x : ↥S) : I :=
  Classical.choose (C.mem_carrier.mp (hS x.2))

theorem indexOn_mem (C : WeightedCopy A Q w) (S : Finset V)
    (hS : S ⊆ C.carrier) (x : ↥S) : x.1 ∈ C.part (C.indexOn S hS x) :=
  Classical.choose_spec (C.mem_carrier.mp (hS x.2))

noncomputable def partitionOn (C : WeightedCopy A Q w) (S : Finset V)
    (hS : S ⊆ C.carrier) (hs : ∀ i, C.Survives S i) :
    Partition (fun x y : ↥S => A x.1 y.1) Q where
  label := C.indexOn S hS
  onto i := by
    obtain ⟨x, hx, hi⟩ := hs i
    exact ⟨⟨x, hx⟩, C.unique_part (C.indexOn_mem S hS ⟨x, hx⟩) hi⟩
  cross x y h :=
    C.cross _ _ h _ (C.indexOn_mem S hS x) _ (C.indexOn_mem S hS y)

theorem overlap_index_eq_iff (C D : WeightedCopy A Q w) {S : Finset V}
    (hC : S ⊆ C.carrier) (hD : S ⊆ D.carrier)
    (sC : ∀ i, C.Survives S i) (sD : ∀ i, D.Survives S i)
    (hp : IsPrime Q) (hm : MixedIncidence Q) (x y : ↥S) :
    C.indexOn S hC x = C.indexOn S hC y ↔ D.indexOn S hD x = D.indexOn S hD y :=
  partition_rigid (C.partitionOn S hC sC) (D.partitionOn S hD sD) hp hm

/-- On an overlap retaining all classes on both sides, the two class labels
agree up to a single cyclic rotation, independently of class sizes. -/
theorem overlap_rotation (C D : WeightedCopy A triangleArc w3)
    {S : Finset V} (hC : S ⊆ C.carrier) (hD : S ⊆ D.carrier)
    (sC : ∀ i, C.Survives S i) (sD : ∀ i, D.Survives S i) :
    ∃ d : Fin 3, ∀ i x, x ∈ S →
      (x ∈ C.part i ↔ x ∈ D.part (triangleRotate d i)) := by
  classical
  obtain ⟨x, hx, x0⟩ := sC 0
  let x' : ↥S := ⟨x, hx⟩
  let d := D.indexOn S hD x'
  have dx : x ∈ D.part d := D.indexOn_mem S hD x'
  have cx : C.indexOn S hC x' = 0 := C.unique_part (C.indexOn_mem S hC x') x0
  have oneWay (i : Fin 3) (y : V) (hy : y ∈ S) (hi : y ∈ C.part i) :
      y ∈ D.part (triangleRotate d i) := by
    let y' : ↥S := ⟨y, hy⟩
    let j := D.indexOn S hD y'
    have dy : y ∈ D.part j := D.indexOn_mem S hD y'
    have cy : C.indexOn S hC y' = i := C.unique_part (C.indexOn_mem S hC y') hi
    have ag := C.overlap_index_eq_iff D hC hD sC sD triangleArc_prime triangleArc_mixed x' y'
    change C.indexOn S hC x' = C.indexOn S hC y' ↔ d = j at ag
    rw [cx, cy] at ag
    by_cases h : i = 0
    · have h' := ag.mp h.symm
      simpa only [h, triangleRotate_at_zero] using h'.symm ▸ dy
    · have nj : j ≠ d := fun e => h (ag.mpr e.symm).symm
      have fwd := (C.cross 0 i (Ne.symm h) x x0 y hi).symm.trans (D.cross d j nj.symm x dx y dy)
      have bwd := (C.cross i 0 h y hi x x0).symm.trans (D.cross j d nj y dy x dx)
      have e := triangleRotate_from_origin i j d h nj fwd bwd
      exact e ▸ dy
  refine ⟨d, fun i y hy => ⟨oneWay i y hy, ?_⟩⟩
  intro h
  obtain ⟨j, hj⟩ := C.mem_carrier.mp (hC hy)
  have e := D.unique_part (oneWay j y hy hj) h
  exact (triangleRotate_injective d e) ▸ hj

theorem overlap_rotation_inter (C D : WeightedCopy A triangleArc w3)
    (sC : ∀ i, C.Survives (C.carrier ∩ D.carrier) i)
    (sD : ∀ i, D.Survives (C.carrier ∩ D.carrier) i) :
    ∃ d : Fin 3, ∀ i, C.part i ∩ D.carrier =
      D.part (triangleRotate d i) ∩ C.carrier := by
  obtain ⟨d, h⟩ := C.overlap_rotation D Finset.inter_subset_left Finset.inter_subset_right sC sD
  refine ⟨d, fun i => ?_⟩
  ext x
  simp only [Finset.mem_inter]
  exact ⟨fun ⟨hi, hd⟩ => ⟨(h i x (Finset.mem_inter.mpr ⟨C.part_subset i hi, hd⟩)).mp hi,
    C.part_subset i hi⟩,
    fun ⟨hj, hc⟩ => ⟨(h i x (Finset.mem_inter.mpr ⟨hc, D.part_subset _ hj⟩)).mpr hj,
    D.part_subset _ hj⟩⟩

theorem part_difference_card [DecidableEq I] (C D : WeightedCopy A Q w) {i : I}
    (h : C.carrier \ D.carrier ⊆ C.part i) (k : I) :
    (C.part k \ D.carrier).card =
      if k = i then (C.carrier \ D.carrier).card else 0 := by
  classical
  by_cases e : k = i
  · subst k
    simp only [ite_true]
    congr 1
    exact Finset.Subset.antisymm
      (fun x hx => let ⟨hp, hd⟩ := Finset.mem_sdiff.mp hx
                   Finset.mem_sdiff.mpr ⟨C.part_subset i hp, hd⟩)
      (fun x hx => Finset.mem_sdiff.mpr ⟨h hx, (Finset.mem_sdiff.mp hx).2⟩)
  · simp only [e, ite_false]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hp, hd⟩ := Finset.mem_sdiff.mp hx
    exact e (C.unique_part hp (h (Finset.mem_sdiff.mpr ⟨C.part_subset k hp, hd⟩)))

/-- Rotating a class label changes its weight only at the class losing
vertices or the class gaining vertices. The exact balance counts the total
number of replaced vertices with its appropriate sign. -/
theorem overlap_rotation_weight_balance (C D : WeightedCopy A triangleArc w3)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (sC : ∀ i, C.Survives (C.carrier ∩ D.carrier) i)
    (sD : ∀ i, D.Survives (C.carrier ∩ D.carrier) i) :
    ∃ d i j : Fin 3,
      (C.carrier \ D.carrier ⊆ C.part i) ∧ (D.carrier \ C.carrier ⊆ D.part j) ∧
      ∀ k, C.part k ∩ D.carrier = D.part (triangleRotate d k) ∩ C.carrier ∧
        w3 k + (if triangleRotate d k = j then (C.carrier \ D.carrier).card else 0) =
        w3 (triangleRotate d k) + (if k = i then (C.carrier \ D.carrier).card else 0) := by
  obtain ⟨d, hd⟩ := C.overlap_rotation_inter D sC sD
  obtain ⟨i, j, hi, hj, cards⟩ := C.differences_one_part D hC hD triangleArc_complete
  refine ⟨d, i, j, hi, hj, fun k => ⟨hd k, ?_⟩⟩
  have left := Finset.card_sdiff_add_card_inter (C.part k) D.carrier
  have right := Finset.card_sdiff_add_card_inter (D.part (triangleRotate d k)) C.carrier
  rw [C.part_difference_card D hi, C.size, hd k] at left
  rw [D.part_difference_card C hj, D.size, ← cards] at right
  omega

end WeightedCopy

end OrientedBlowup


