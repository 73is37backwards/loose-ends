module

public import problems.oriented_transitive_weight_saturation.lean.literal_avoidance

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q : ℕ} {w : Fin q → ℕ}

private theorem active_rank_ge_pattern_add_one
    (initial : Nonempty (WeightedCopy (activeArc A) (TransArc q) w))
    (rules : GeneralWeightedCoreRules (activeArc A) (TransArc q) w)
    (pos : 0 < ∑ i,w i) :
    (∑ i,w i)+1 ≤ Fintype.card (Active A) := by
  classical
  obtain ⟨C⟩ := initial
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0 < C.carrier.card by rwa [C.carrier_size])
  obtain ⟨D,hd⟩ := rules.avoid x
  have sub : D.carrier ⊆ (Finset.univ : Finset (Active A)).erase x :=
    fun y hy => Finset.mem_erase.mpr ⟨fun e => hd (e ▸ hy),Finset.mem_univ _⟩
  have le := Finset.card_le_card sub
  rw [D.carrier_size,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at le
  omega

/-- An insertion between already active vertices cannot supply new active
vertices, so it cannot make F+e when its total order is too small. -/
private theorem transitive_active_complete_of_small
    (hA : Oriented A) (hq : 2 ≤ q) (hw : ∀ i, 0 < w i)
    (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    (small : Fintype.card (Active A) ≤ (∑ i,w i)+1) :
    Complete (activeArc A) := by
  classical
  let : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  intro x y ne
  by_contra hn
  have ne' : x.val ≠ y.val := fun e => ne (Subtype.ext e)
  have no : ¬ Adj A x.val y.val := hn
  let B := Insert A x.val y.val
  have hb : Oriented B := insert_oriented hA ne' no
  obtain ⟨C,u,v,uv,hu,hv⟩ := sat.2 _ _ ne' no
  have oldActive (z : V) (hz : ∃ t, Adj B z t) : ∃ t, Adj A z t := by
    obtain ⟨t,ht⟩ := hz
    rcases ht with (h|⟨he,_⟩)|(h|⟨_,he⟩)
    · exact ⟨t,Or.inl h⟩
    · exact he.symm ▸ x.property
    · exact ⟨t,Or.inr h⟩
    · exact he.symm ▸ y.property
  let support : Finset V := Finset.univ.filter (fun z => ∃ t, Adj A z t)
  have support_sz : support.card = Fintype.card (Active A) := by
    symm
    exact Fintype.card_subtype (fun z => ∃ t, Adj A z t)
  have Ssub : insert u (insert v C.carrier) ⊆ support := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,oldActive z ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨v,Or.inl uv⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨u,Or.inr uv⟩
    exact C.positive_member_active (transArc_tournament q).2 hw hz
  have hu' : u ∉ insert v C.carrier := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · exact hb.1 u (e.symm ▸ uv)
    · exact hu h
  have lc := Finset.card_le_card Ssub
  rw [Finset.card_insert_of_notMem hu',Finset.card_insert_of_notMem hv,C.carrier_size,
    support_sz] at lc
  omega

theorem transitive_weighted_tournament_cost_of_small_active
    (hA : Oriented A) (hq : 2 ≤ q) (hw : ∀ i, 0 < w i) (large : 3 ≤ ∑ i,w i)
    (sat : GeneralWeightedLiteralSat A (TransArc q) w)
    {a b : V} (ab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b)
    (small : Fintype.card (Active A) ≤ (∑ i,w i)+1) :
    (arcs A).card = ((∑ i,w i)+1).choose 2 := by
  obtain ⟨initial,rules⟩ := transitive_weighted_core_rules hq hw large sat ab ha hb
  have hs : Fintype.card (Active A) = (∑ i,w i)+1 := by
    exact le_antisymm small (active_rank_ge_pattern_add_one initial rules (by omega))
  have oriented : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  have toc : Tournament (activeArc A) :=
    ⟨oriented,transitive_active_complete_of_small hA hq hw sat small⟩
  rw [← arc_count_active A,tournament_arcs toc,hs]

end OrientedBlowup
