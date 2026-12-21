module

public import problems.oriented_weighted_triangle_saturation.lean.two_low_gap_upper

@[expose] public section

namespace OrientedBlowup

theorem triangleArc_target_separates : ∀ i j k : Fin 3, j ≠ i → k ≠ i →
    (triangleArc j i ↔ triangleArc k i) → j = k := by decide +kernel

namespace WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}
variable {s u : ℕ} {hi : Fin 3}

/-- If a partial high-card sends its entrants to the old low index k, and
E is a full card omitting the other low index j, its high part contains the
union of all old k vertices and the surviving old high vertices. The
direction towards any shared entrant identifies the part. -/
theorem two_low_high_card_meets_low_card
    (C D E : WeightedCopy A triangleArc w) (rules : WeightedTriangleCoreRules A w)
    (hpos : ∀ k, 0 < w k) (hu : u < s) (hw : ∀ k, w k = if k = hi then s else u)
    {d k j : Fin 3} (khi : k ≠ hi) (jhi : j ≠ hi) (jk : j ≠ k)
    (kr : triangleRotate d k = hi)
    (ht : (C.carrier \ D.carrier).card = s-u)
    (lost : C.carrier \ D.carrier ⊆ C.part hi)
    (gained : D.carrier \ C.carrier ⊆ D.part hi)
    (align : ∀ m, C.part m ∩ D.carrier = D.part (triangleRotate d m) ∩ C.carrier)
    (Efull : C.carrier \ E.carrier = C.part j) :
    (D.carrier \ C.carrier ⊆ E.carrier \ C.carrier) ∧
      (C.part hi ∩ D.carrier).card = u ∧
      (C.part hi ∩ D.carrier) ∪ C.part k ⊆ E.part hi := by
  classical
  have Ckept (m : Fin 3) (hm : m ≠ hi) (x : V) (hx : x ∈ C.part m) : x ∈ D.carrier := by
    by_contra hn
    exact hm (C.unique_part hx (lost (Finset.mem_sdiff.mpr ⟨C.part_subset m hx,hn⟩)))
  have Ekept (m : Fin 3) (hm : m ≠ j) (x : V) (hx : x ∈ C.part m) : x ∈ E.carrier := by
    by_contra hn
    exact hm (C.unique_part hx (Efull ▸ Finset.mem_sdiff.mpr ⟨C.part_subset m hx,hn⟩))
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos j : 0 < (C.part j).card)
  have hbD := Ckept j jhi b hb
  have bD := (Finset.mem_inter.mp (align j ▸ Finset.mem_inter.mpr ⟨hb,hbD⟩)).1
  have hbE : b ∉ E.carrier := fun h => (Finset.mem_sdiff.mp (Efull.symm ▸ hb)).2 h
  have entrants : D.carrier \ C.carrier ⊆ E.carrier \ C.carrier := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨?_,(Finset.mem_sdiff.mp hv).2⟩
    by_contra hn
    have ne : triangleRotate d j ≠ hi := fun e => jk (triangleRotate_injective d (e.trans kr.symm))
    have av := gained hv
    have e : Adj A v b := by
      rcases triangleArc_complete hi (triangleRotate d j) ne.symm with f | f
      · exact Or.inl (D.arc_of_triangle_parts av bD f)
      · exact Or.inr (D.arc_of_triangle_parts bD av f)
    exact rules.outside E v hn b hbE e
  let T := C.part hi ∩ D.carrier
  have tcard : T.card = u := by
    have h := Finset.card_sdiff_add_card_inter (C.part hi) D.carrier
    rw [C.part_difference_card D lost, C.size, two_low_weight_high hw] at h
    simp only [eq_self, ite_true, ht] at h
    change (s-u) + T.card = s at h
    omega
  have hnot : ¬ C.Survives (C.carrier ∩ E.carrier) j := by
    rintro ⟨x,hx,hx'⟩
    exact (Finset.mem_sdiff.mp (Efull.symm ▸ hx')).2 (Finset.mem_inter.mp hx).2
  obtain ⟨c,_,_,Ec,_⟩ := C.whole_loss_both E (rules.outside C) (rules.outside E) hpos hnot
  have step : 0 < (D.carrier \ C.carrier).card := by rw [← C.difference_card_eq D,ht]; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp step
  have vE : v ∈ E.part c := Ec ▸ entrants hv
  have vD := gained hv
  have u_pos : 0 < u := by
    rw [← two_low_weight_low hw khi]
    exact hpos k
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [tcard]; exact u_pos)
  obtain ⟨xh,xD⟩ := Finset.mem_inter.mp hx
  obtain ⟨p,xp⟩ := E.mem_carrier.mp (Ekept hi jhi.symm x xh)
  have pc : p ≠ c :=
    fun e => (Finset.mem_sdiff.mp (Ec.symm ▸ (e ▸ xp))).2 (C.part_subset hi xh)
  have flow (y : V) (yh : y ∈ T) : A y v ↔ triangleArc hi k := by
    have yh' : y ∈ C.part hi ∩ D.carrier := yh
    have yD := (Finset.mem_inter.mp (align hi ▸ yh')).1
    have ne : triangleRotate d hi ≠ hi := fun e => khi (triangleRotate_injective d (kr.trans e.symm))
    exact (D.cross _ _ ne y yD v vD).trans (kr ▸ triangleRotate_preserves d hi k)
  have t_sub : T ⊆ E.part p := by
    intro y hy
    have hyh := (Finset.mem_inter.mp hy).1
    obtain ⟨q,yq⟩ := E.mem_carrier.mp (Ekept hi jhi.symm y hyh)
    have qc : q ≠ c :=
      fun e => (Finset.mem_sdiff.mp (Ec.symm ▸ (e ▸ yq))).2 (C.part_subset hi hyh)
    have sign : triangleArc q c ↔ triangleArc p c :=
      (E.cross q c qc y yq v vE).symm.trans
      ((flow y hy).trans ((flow x hx).symm.trans (E.cross p c pc x xp v vE)))
    exact triangleArc_target_separates c q p qc pc sign ▸ yq
  have k_sub : C.part k ⊆ E.part p := by
    intro y hy
    obtain ⟨q,yq⟩ := E.mem_carrier.mp (Ekept k jk.symm y hy)
    have qc : q ≠ c :=
      fun e => (Finset.mem_sdiff.mp (Ec.symm ▸ (e ▸ yq))).2 (C.part_subset k hy)
    by_contra hn
    have qp : q ≠ p := fun e => hn (e ▸ yq)
    have sign : triangleArc p q ↔ triangleArc p c :=
      (E.cross p q qp.symm x xp y yq).symm.trans
      ((C.cross hi k khi.symm x xh y hy).trans ((flow x hx).symm.trans (E.cross p c pc x xp v vE)))
    exact qc (triangleArc_source_separates p q c qp pc.symm sign)
  have sub : T ∪ C.part k ⊆ E.part p := Finset.union_subset t_sub k_sub
  have dis : Disjoint T (C.part k) := Finset.disjoint_left.mpr
    (fun x hx hk => khi (C.unique_part hk (Finset.mem_inter.mp hx).1))
  have card := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,tcard,C.size,E.size,two_low_weight_low hw khi] at card
  have eq : p = hi := by
    by_contra ne
    rw [two_low_weight_low hw ne] at card
    omega
  subst p
  exact ⟨entrants,tcard,sub⟩

theorem two_low_large_ge_two_small (C : WeightedCopy A triangleArc w) (hA : Oriented A)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    (hu : u < s) (hw : ∀ k, w k = if k = hi then s else u) : 2*u ≤ s := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos hi : 0 < (C.part hi).card)
  obtain ⟨D,hbD⟩ := rules.avoid b
  obtain ⟨ht,d,hd,hl,hg,align⟩ := C.two_low_high_card D hA rules hpos hu hw hb hbD
  obtain ⟨k,kr⟩ := triangleRotate_surjective d hi
  have khi : k ≠ hi := fun e => triangleRotate_nonzero_ne_self d hi hd (e ▸ kr)
  obtain ⟨j,jk,jhi⟩ := triangleArc_third_index k hi khi
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos j : 0 < (C.part j).card)
  obtain ⟨E,hxE⟩ := rules.avoid x
  have full := C.two_low_small_card_whole E rules hpos hu hw jhi hx hxE
  obtain ⟨_,tc,sub⟩ := C.two_low_high_card_meets_low_card D E rules hpos hu hw khi jhi jk kr ht hl hg align full
  have dis : Disjoint (C.part hi ∩ D.carrier) (C.part k) := Finset.disjoint_left.mpr
    (fun z hz hz' => khi (C.unique_part hz' (Finset.mem_inter.mp hz).1))
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,tc,C.size,E.size,two_low_weight_low hw khi,two_low_weight_high hw] at h
  omega

theorem two_low_forced_ratio (C : WeightedCopy A triangleArc w) (hA : Oriented A)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    (hu : u < s) (hw : ∀ k, w k = if k = hi then s else u) : s = 2*u := by
  have h₁ := C.two_low_gap_le_small hA rules hpos hu hw
  have h₂ := C.two_low_large_ge_two_small hA rules hpos hu hw
  omega

end OrientedBlowup.WeightedCopy


