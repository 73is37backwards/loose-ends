module

public import problems.prime_tournament_blowup_saturation.lean.core

/-! Component sizes from minimum intersections of admissible omission cliques. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s : ℕ}

omit [DecidableEq I] in
private theorem universal_compl_size (C : Copy A Q s)
    (hsize : Fintype.card V = (Fintype.card I+1)*s) : C.carrierᶜ.card = s := by
  rw [Finset.card_compl,C.carrier_size,hsize,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]

/-- The nonadjacency blocks are literal cliques, without comparing s with
    the size of the quotient. The active-core size is an input. -/
theorem core_blocks_universal (h : CoreRules A Q s) (hQ : Complete Q) (hno : ∀ x, ¬ A x x)
    (hsize : Fintype.card V = (Fintype.card I+1)*s)
    (hq : 3 ≤ Fintype.card I) (hs : 2 ≤ s) (x : V) :
    ∃ U : Finset V, x ∈ U ∧ U.card = s ∧ ∀ z ∈ U, nonNbr A z = U := by
  classical
  obtain ⟨C,hx⟩ := h.avoid x
  let U := C.carrierᶜ
  have hxU : x ∈ U := Finset.mem_compl.mpr hx
  have hu : U.card = s := universal_compl_size C hsize
  have noAdjU (z w : V) (hz : z ∈ U) (hw : w ∈ U) : ¬ Adj A z w :=
    h.outside C z (Finset.mem_compl.mp hz) w (Finset.mem_compl.mp hw)
  have hc : Cohesive A Q s U := by
    intro D hD
    obtain ⟨i,hi⟩ := D.mem_carrier.mp (hD hxU)
    refine ⟨i, ?_⟩
    intro w hw
    obtain ⟨j,hj⟩ := D.mem_carrier.mp (hD hw)
    by_cases eq : i = j
    · exact eq.symm ▸ hj
    · exact ((noAdjU x w hxU hw) (D.adj_of_classes hQ eq hi hj)).elim
  have hfull (v : V) (hvH : v ∈ hood A U) (hvU : v ∉ U) :
      hood A (insert v U) = Finset.univ := by
    obtain ⟨b,hb,hbv⟩ := mem_hood.mp hvH
    apply h.cohesive_large (cohesive_grow hQ hc hb hbv)
    rw [Finset.card_insert_of_notMem hvU,hu]
    omega
  have noDisjoint (w : V) (hwH : w ∈ hood A U) (hwU : w ∉ U)
      (D : Copy A Q s) : ¬ Disjoint U D.carrierᶜ := by
    intro dis
    have huD : U ⊆ D.carrier := by
      intro z hz
      by_contra hn
      exact (Finset.disjoint_left.mp dis hz) (Finset.mem_compl.mpr hn)
    have hbd : hood A U ⊆ U ∪ D.carrierᶜ := by
      intro v hv
      apply Finset.mem_union.mpr
      by_cases hvU : v ∈ U
      · exact Or.inl hvU
      · right
        apply Finset.mem_compl.mpr
        intro hvD
        obtain ⟨b,hb,hbv⟩ := mem_hood.mp hv
        have sub : insert v U ⊆ D.carrier := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hvD
          · exact huD hy
        obtain ⟨j,hj⟩ := (cohesive_grow hQ hc hb hbv) D sub
        have cnt := Finset.card_le_card hj
        rw [D.size,Finset.card_insert_of_notMem hvU,hu] at cnt
        omega
    have hn : (hood A U).card ≤ 2*s := by
      have hh := (Finset.card_le_card hbd).trans (Finset.card_union_le U D.carrierᶜ)
      rw [hu, universal_compl_size D hsize] at hh
      omega
    obtain ⟨b,hb,hbw⟩ := mem_hood.mp hwH
    have gg := hood_grow hno hwU hb hbw
    rw [hfull w hwH hwU, Finset.card_univ] at gg
    have degree := h.nonNbr_upper hQ hsize w
    have sz : 4*s ≤ Fintype.card V := by
      rw [hsize]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have closed : hood A U ⊆ U := by
    intro w hwH
    by_contra hwU
    let P (a : ℕ) := ∃ D : Copy A Q s, D.carrierᶜ ≠ U ∧ (U ∩ D.carrierᶜ).card = a
    have hm : ∃ a : ℕ, P a := by
      obtain ⟨D,hd⟩ := h.avoid w
      exact ⟨_,D,fun e => hwU (e ▸ Finset.mem_compl.mpr hd),rfl⟩
    obtain ⟨D,hDU,hmD⟩ := Nat.find_spec hm
    let B := D.carrierᶜ
    let T := U \ B
    let J := U ∩ B
    have hb : B.card = s := universal_compl_size D hsize
    have hJ : J.card = Nat.find hm := hmD
    have hmin (E : Copy A Q s) (he : E.carrierᶜ ≠ U) :
        J.card ≤ (U ∩ E.carrierᶜ).card := by
      rw [hJ]
      exact Nat.find_min' hm (show P (U ∩ E.carrierᶜ).card from ⟨E,he,rfl⟩)
    have htJ : T.card + J.card = s := (Finset.card_sdiff_add_card_inter U B).trans hu
    have hBT : (B \ U).card + J.card = s := by
      simpa only [Finset.inter_comm B U] using (Finset.card_sdiff_add_card_inter B U).trans hb
    obtain ⟨u0,hu0U,hu0B⟩ := Finset.not_disjoint_iff.mp (noDisjoint w hwH hwU D)
    have hu0J : u0 ∈ J := Finset.mem_inter.mpr ⟨hu0U,hu0B⟩
    have htN : T.Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro sub
      exact hDU ((Finset.eq_of_subset_of_card_le sub (by rw [hu,hb])).symm)
    obtain ⟨z,hzT⟩ := htN
    have hzD : z ∈ D.carrier := by
      exact not_not.mp (Finset.mem_compl.not.mp (Finset.mem_sdiff.mp hzT).2)
    obtain ⟨i,hzi⟩ := D.mem_carrier.mp hzD
    have hTi : T ⊆ D.part i := by
      intro v hvT
      have hvD : v ∈ D.carrier := not_not.mp (Finset.mem_compl.not.mp (Finset.mem_sdiff.mp hvT).2)
      obtain ⟨j,hvj⟩ := D.mem_carrier.mp hvD
      by_cases eq : i = j
      · exact eq.symm ▸ hvj
      · exact ((noAdjU z v (Finset.mem_sdiff.mp hzT).1 (Finset.mem_sdiff.mp hvT).1)
          (D.adj_of_classes hQ eq hzi hvj)).elim
    let N := hood A T \ U
    have hN : N.card ≤ s := by
      have sub : N ⊆ (D.part i \ T) ∪ (B \ U) := by
        intro v hv
        obtain ⟨hvH,hvU⟩ := Finset.mem_sdiff.mp hv
        by_cases hvB : v ∈ B
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hvB,hvU⟩))
        · apply Finset.mem_union.mpr
          left
          refine Finset.mem_sdiff.mpr ⟨?_,fun hvT => hvU (Finset.mem_sdiff.mp hvT).1⟩
          obtain ⟨b,hbT,hbv⟩ := mem_hood.mp hvH
          obtain ⟨j,hvj⟩ := D.mem_carrier.mp (not_not.mp (Finset.mem_compl.not.mp hvB))
          by_cases eq : i = j
          · exact eq.symm ▸ hvj
          · exact (hbv (D.adj_of_classes hQ eq (hTi hbT) hvj)).elim
      have hh := (Finset.card_le_card sub).trans (Finset.card_union_le (D.part i \ T) (B \ U))
      rw [Finset.card_sdiff_of_subset hTi,D.size] at hh
      have ht_le : T.card ≤ s := by omega
      omega
    let X := Uᶜ \ N
    have hX : Fintype.card I * s - s ≤ X.card := by
      have sub : N ⊆ Uᶜ := fun v hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
      change Fintype.card I * s - s ≤ (Uᶜ \ N).card
      rw [Finset.card_sdiff_of_subset sub,Finset.card_compl,hu,hsize,Nat.add_mul,one_mul]
      omega
    have hsub : X ⊆ nonNbr A u0 \ U := by
      intro v hv
      obtain ⟨hvUn,hvN⟩ := Finset.mem_sdiff.mp hv
      have hvU : v ∉ U := Finset.mem_compl.mp hvUn
      have hvH : v ∉ hood A T := fun hvH => hvN (Finset.mem_sdiff.mpr ⟨hvH,hvU⟩)
      obtain ⟨E,he⟩ := h.avoid v
      have eNe : E.carrierᶜ ≠ U := fun e => hvU (e ▸ Finset.mem_compl.mpr he)
      have hh : U ∩ E.carrierᶜ ⊆ J := by
        intro y hy
        obtain ⟨hyU,hyE⟩ := Finset.mem_inter.mp hy
        refine Finset.mem_inter.mpr ⟨hyU,?_⟩
        by_contra hyB
        apply hvH
        exact mem_hood.mpr ⟨y,Finset.mem_sdiff.mpr ⟨hyU,hyB⟩,
          h.outside E y (Finset.mem_compl.mp hyE) v he⟩
      have eq := Finset.eq_of_subset_of_card_le hh (hmin E eNe)
      have h0E := (Finset.mem_inter.mp (eq.symm ▸ hu0J)).2
      exact Finset.mem_sdiff.mpr ⟨mem_nonNbr.mpr (h.outside E u0
        (Finset.mem_compl.mp h0E) v he), hvU⟩
    have hu0 : U ⊆ nonNbr A u0 := fun v hv => mem_nonNbr.mpr (noAdjU u0 v hu0U hv)
    have hhi := h.nonNbr_upper hQ hsize u0
    have hlast := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hu0,hu] at hlast
    have hqs : 3*s ≤ Fintype.card I*s := Nat.mul_le_mul_right _ hq
    omega
  refine ⟨U,hxU,hu,?_⟩
  intro z hz
  apply Finset.Subset.antisymm
  · intro w hw
    exact closed (mem_hood.mpr ⟨z,hz,mem_nonNbr.mp hw⟩)
  · intro w hw
    exact mem_nonNbr.mpr (noAdjU z w hz hw)

end OrientedBlowup
