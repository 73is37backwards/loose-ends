module

public import problems.oriented_weighted_triangle_saturation.lean.two_high_balanced_cover

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}
variable {s u : ℕ} {lo : Fin 3}

theorem two_high_sum (hw : ∀ k, w k = if k = lo then u else s) :
    (∑ k, w k) = 2*s+u := by
  rw [Fin.sum_univ_three]
  fin_cases lo <;> simp [hw] <;> omega

namespace WeightedCopy

/-- An internal arc cannot occur when there are room for two outside vertices
in the single shrunken class. Rotate that class to the proposed arc's part. -/
theorem balanced_cover_no_internal_arc (B : WeightedCopy A triangleArc (fun _ => s))
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w)
    (hu : u+2 ≤ s) (hw : ∀ k, w k = if k = lo then u else s) :
    ∀ k x y, x ∈ B.part k → y ∈ B.part k → ¬ A x y := by
  classical
  intro k x y hx hy arc
  have ne : x ≠ y := fun e => hA.1 y (e ▸ arc)
  have hy' : y ∈ (B.part k).erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have bound : u ≤ (((B.part k).erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, B.size]
    omega
  obtain ⟨L, hL, hsize⟩ := Finset.exists_subset_card_eq bound
  have hsub : L ⊆ B.part k := hL.trans (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _))
  obtain ⟨d, hd⟩ := triangleRotate_can_match lo k
  let p (i : Fin 3) := if i=lo then L else B.part (triangleRotate d i)
  have pin (i : Fin 3) : p i ⊆ B.part (triangleRotate d i) := by
    by_cases h : i = lo
    · subst i
      simpa [p,hd] using hsub
    · simp [p,h]
  let C : WeightedCopy A triangleArc w := by
    refine ⟨p,?_,?_,?_⟩
    · intro i
      by_cases h : i=lo
      · subst i
        simp [p, hsize, hw]
      · simp [p,h,B.size,hw]
    · intro i j h
      rw [Finset.disjoint_left]
      intro z hz hj
      exact h (triangleRotate_injective d (B.unique_part (pin i hz) (pin j hj)))
    · intro i j h a ha b hb
      exact (B.cross _ _ (fun e => h (triangleRotate_injective d e)) a (pin i ha) b (pin j hb)).trans
        (triangleRotate_preserves d i j)
  have hxC : x ∉ C.carrier := by
    intro h
    obtain ⟨i,hi⟩ := C.mem_carrier.mp h
    have e : triangleRotate d i = k := B.unique_part (pin i hi) hx
    have eq := triangleRotate_injective d (e.trans hd.symm)
    subst i
    have h' : x ∈ L := by simpa [C,p] using hi
    exact (Finset.mem_erase.mp ((Finset.mem_erase.mp (hL h')).2)).1 rfl
  have hyC : y ∉ C.carrier := by
    intro h
    obtain ⟨i,hi⟩ := C.mem_carrier.mp h
    have e : triangleRotate d i = k := B.unique_part (pin i hi) hy
    have eq := triangleRotate_injective d (e.trans hd.symm)
    subst i
    have h' : y ∈ L := by simpa [C,p] using hi
    exact (Finset.mem_erase.mp (hL h')).1 rfl
  exact rules.outside C x hxC y hyC (Or.inl arc)

theorem balanced_cover_internal_free_count [Fintype V]
    (B : WeightedCopy A triangleArc (fun _ => s)) (hc : B.carrier = Finset.univ)
    (no : ∀ k x y, x ∈ B.part k → y ∈ B.part k → ¬ A x y) :
    (arcs A).card = 3*(s*s) := by
  classical
  have member (x : V) : x ∈ B.carrier := by rw [hc]; exact Finset.mem_univ _
  let f (x : V) := Classical.choose (B.mem_carrier.mp (member x))
  have fm (x : V) : x ∈ B.part (f x) := Classical.choose_spec (B.mem_carrier.mp (member x))
  have eq (x y : V) : A x y ↔ triangleArc (f x) (f y) := by
    by_cases h : f x = f y
    · exact iff_of_false (no (f x) x y (fm x) (h.symm ▸ fm y))
        (fun e => triangleArc_irrefl (f x) (h.symm ▸ e))
    · exact B.cross (f x) (f y) h x (fm x) y (fm y)
  have fib (k : Fin 3) : (Finset.univ.filter (fun x => f x = k)).card = s := by
    have e : (Finset.univ.filter (fun x => f x = k)) = B.part k := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h ▸ fm x, fun h => B.unique_part (fm x) h⟩
    rw [e, B.size]
  rw [quotient_count f eq fib, tournament_arcs triangleArc_tournament]
  norm_num

end WeightedCopy

variable [Fintype V]

theorem weighted_plus_active_card_lower (hA : Oriented A) (hw : ∀ i, 2 ≤ w i)
    (h : WeightedTrianglePlusCopy A w) :
    (∑ i, w i)+2 ≤ Fintype.card (Active A) := by
  classical
  obtain ⟨C,x,y,arc,hx,hy⟩ := h
  let D := C.restrictActive hw
  let a : Active A := ⟨x,y,Or.inl arc⟩
  let b : Active A := ⟨y,x,Or.inr arc⟩
  have ne : a ≠ b := by
    intro e
    have e' : x = y := congrArg (fun z : Active A => z.1) e
    exact hA.1 y (e' ▸ arc)
  have ha : a ∉ D.carrier := fun h => hx ((C.mem_restrictActive_carrier hw).mp h)
  have hb : b ∉ D.carrier := fun h => hy ((C.mem_restrictActive_carrier hw).mp h)
  have hab : a ∉ insert b D.carrier := by simp [ne,ha]
  have hcard := Finset.card_le_univ (insert a (insert b D.carrier))
  rw [Finset.card_insert_of_notMem hab, Finset.card_insert_of_notMem hb, D.carrier_size] at hcard
  omega

def weighted_active_insert_eq (x y : Active A) :
    Active (Insert A x.1 y.1) ≃ Active A := by
  have iff (v : V) : (∃ w, Adj (Insert A x.1 y.1) v w) ↔ (∃ w, Adj A v w) := by
    constructor
    · rintro ⟨a,(h|⟨h,_⟩)|(h|⟨_,h⟩)⟩
      · exact ⟨a,Or.inl h⟩
      · exact h.symm ▸ x.2
      · exact ⟨a,Or.inr h⟩
      · exact h.symm ▸ y.2
    · rintro ⟨a,h|h⟩
      · exact ⟨a,Or.inl (Or.inl h)⟩
      · exact ⟨a,Or.inr (Or.inl h)⟩
  exact ⟨fun z => ⟨z.1,(iff z.1).mp z.2⟩, fun z => ⟨z.1,(iff z.1).mpr z.2⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem weighted_literal_active_tournament_of_order (hA : Oriented A) (hw : ∀ i, 2 ≤ w i)
    (sat : WeightedTriangleLiteralSat A w)
    (hn : Fintype.card (Active A) = (∑ k, w k)+1) : Tournament (activeArc A) := by
  refine ⟨⟨fun x => hA.1 x.1, fun x y => hA.2 x.1 y.1⟩, ?_⟩
  intro x y he
  by_contra hn'
  have e : x.1 ≠ y.1 := fun h => he (Subtype.ext h)
  have h := weighted_plus_active_card_lower (insert_oriented hA e hn') hw
    (sat.2 x.1 y.1 e hn')
  rw [Fintype.card_congr (weighted_active_insert_eq x y),hn] at h
  omega

theorem two_high_literal_costs_of_small_residue (hA : Oriented A) (hw : ∀ i, 2 ≤ w i)
    (hu : u < s) (shape : ∀ k, w k = if k = lo then u else s)
    (sat : WeightedTriangleLiteralSat A w) {a b : V} (hab : a ≠ b)
    (ha : Isolated A a) (hb : Isolated A b)
    (hs : Fintype.card (Active A) - (2*s+u) < s) :
    (u+2 ≤ s → (arcs A).card = 3*(s*s)) ∧
      (s = u+1 → (arcs A).card = (3*s).choose 2) := by
  classical
  obtain ⟨⟨C⟩, rules⟩ := weighted_sat_core_rules hw sat hab ha hb
  have orA : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  have hpos : ∀ i, 0 < w i := fun i => by have := hw i; omega
  have res : C.carrierᶜ.card < s := by
    rw [Finset.card_compl, C.carrier_size, two_high_sum shape]
    exact hs
  obtain ⟨B,hB,_,_⟩ := C.two_high_balanced_cover orA rules hpos hu shape res
  have m : Fintype.card (Active A) = 3*s := by
    have e := B.carrier_size
    simpa [hB,Finset.card_univ] using e
  constructor
  · intro hn
    rw [← arc_count_active A]
    exact B.balanced_cover_internal_free_count hB (B.balanced_cover_no_internal_arc orA rules hn shape)
  · intro e
    have ord : Fintype.card (Active A) = (∑ k, w k)+1 := by rw [m,two_high_sum shape]; omega
    rw [← arc_count_active A, tournament_arcs (weighted_literal_active_tournament_of_order hA hw sat ord), m]

end OrientedBlowup


