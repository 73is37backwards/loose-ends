module

public import problems.oneill_spiro_diagonal.lean.crossing
public import problems.oneill_spiro_diagonal.lean.incidence

/-! Incidence bounds for crossings of active and inactive chords. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V]

theorem crossing_sorted {e f : Finset V} (h : ChordCross e f) :
    ∃ a b c d : V, a < b ∧ b < c ∧ c < d ∧
      (e = {a,c} ∧ f = {b,d} ∨ e = {b,d} ∧ f = {a,c}) := by
  obtain ⟨a,b,c,d,rfl,rfl,h1,h2⟩ := h
  have H : (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
    unfold CCW at h1 h2
    grind
  rcases H with h | h | h | h
  · exact ⟨a,b,c,d,h.1,h.2.1,h.2.2,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨b,c,d,a,h.1,h.2.1,h.2.2,Or.inr ⟨pair_comm a c,rfl⟩⟩
  · exact ⟨c,d,a,b,h.1,h.2.1,h.2.2,Or.inl ⟨pair_comm a c,pair_comm b d⟩⟩
  · exact ⟨d,a,b,c,h.1,h.2.1,h.2.2,Or.inr ⟨rfl,pair_comm b d⟩⟩

private theorem ordered_quad_unique {a b c d a' b' c' d' : V}
    (h1 : a<b) (h2 : b<c) (h3 : c<d)
    (h1' : a'<b') (h2' : b'<c') (h3' : c'<d')
    (h : ({a,b,c,d} : Finset V) = {a',b',c',d'}) :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  have ha : a ∈ ({a',b',c',d'} : Finset V) := h ▸ (by simp)
  have hb : b ∈ ({a',b',c',d'} : Finset V) := h ▸ (by simp)
  have hc : c ∈ ({a',b',c',d'} : Finset V) := h ▸ (by simp)
  have hd : d ∈ ({a',b',c',d'} : Finset V) := h ▸ (by simp)
  have ha' : a' ∈ ({a,b,c,d} : Finset V) := h.symm ▸ (by simp)
  have hb' : b' ∈ ({a,b,c,d} : Finset V) := h.symm ▸ (by simp)
  have hc' : c' ∈ ({a,b,c,d} : Finset V) := h.symm ▸ (by simp)
  have hd' : d' ∈ ({a,b,c,d} : Finset V) := h.symm ▸ (by simp)
  simp only [mem_insert,mem_singleton] at ha hb hc hd ha' hb' hc' hd'
  have A : a = a' := le_antisymm (by grind) (by grind)
  have B : b = b' := le_antisymm (by grind) (by grind)
  have C : c = c' := le_antisymm (by grind) (by grind)
  have D : d = d' := le_antisymm (by grind) (by grind)
  exact ⟨A,B,C,D⟩

theorem crossing_pair_unique {e f e' f' : Finset V} (hx : ChordCross e f)
    (hy : ChordCross e' f') (h : e ∪ f = e' ∪ f') :
    (e=e' ∧ f=f') ∨ (e=f' ∧ f=e') := by
  obtain ⟨a,b,c,d,h1,h2,h3,H⟩ := crossing_sorted hx
  obtain ⟨a',b',c',d',h1',h2',h3',H'⟩ := crossing_sorted hy
  have quad {u v : Finset V} {a b c d : V}
      (H : u = {a,c} ∧ v = {b,d} ∨ u = {b,d} ∧ v = {a,c}) :
      u ∪ v = {a,b,c,d} := by
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      (ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto)
  have heq : ({a,b,c,d} : Finset V) = {a',b',c',d'} := (quad H).symm.trans (h.trans (quad H'))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ordered_quad_unique h1 h2 h3 h1' h2' h3' heq
  rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases H' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- Each ordered mixed crossing can be charged to a bad face, its fourth
vertex, and one bit indicating which direction of the ordered pair was used. -/
theorem ordered_mixed_budget (U : Finset V) (B : Finset (Finset V)) (tag : Finset V → Bool)
    (witness : ∀ e f, e ⊆ U → f ⊆ U → ChordCross e f → tag e ≠ tag f →
      ∃ t ∈ B, ∃ x ∈ U, insert x t = e ∪ f) :
    (((Chords U) ×ˢ (Chords U)).filter
      (fun p => ChordCross p.1 p.2 ∧ tag p.1 ≠ tag p.2)).card ≤ 2*U.card*B.card := by
  classical
  let P := ((Chords U) ×ˢ (Chords U)).filter
    (fun p => ChordCross p.1 p.2 ∧ tag p.1 ≠ tag p.2)
  have w (p : {p // p∈P}) : ∃ t ∈ B, ∃ x ∈ U, insert x t = p.val.1 ∪ p.val.2 := by
    obtain ⟨hp,hc,hm⟩ := mem_filter.mp p.prop
    obtain ⟨he,hf⟩ := mem_product.mp hp
    exact witness _ _ (mem_powersetCard.mp he).1 (mem_powersetCard.mp hf).1 hc hm
  choose t ht x hx H using w
  let g := fun p : {p // p∈P} => ((t p,x p),tag p.val.1)
  have inj : Function.Injective g := by
    intro p q eq
    have tq : t p = t q := congrArg (fun z : (Finset V × V) × Bool => z.1.1) eq
    have xq : x p = x q := congrArg (fun z : (Finset V × V) × Bool => z.1.2) eq
    have bq : tag p.val.1 = tag q.val.1 := congrArg Prod.snd eq
    obtain ⟨_,pc,pm⟩ := mem_filter.mp p.prop
    obtain ⟨_,qc,qm⟩ := mem_filter.mp q.prop
    have hh : p.val.1 ∪ p.val.2 = q.val.1 ∪ q.val.2 :=
      (H p).symm.trans (by rw [tq,xq,H q])
    rcases crossing_pair_unique pc qc hh with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · exact False.elim (qm (((congrArg tag h.1).symm.trans bq).symm))
  have sub : P.attach.image g ⊆ ((B ×ˢ U) ×ˢ (univ : Finset Bool)) := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_product.mpr ⟨ht p,hx p⟩,mem_univ _⟩
  change P.card ≤ _
  rw [← (card_attach (s := P)), ← card_image_of_injective P.attach inj]
  refine (card_le_card sub).trans ?_
  simp only [card_product, card_univ, Fintype.card_bool]
  ring_nf
  exact le_rfl

set_option maxHeartbeats 600000 in
/-- A mixed crossing in the shadow of a triangle family gives a bad face of
the quadrilateral cut out by its two chords. -/
theorem crossing_bad_face (U : Finset V) (H : Finset (Finset V))
    (tag : Finset V → Bool) (tagLaw : ∀ a b, a ≠ b →
      (tag {a,b} = true ↔ used H a b = 1))
    {e f : Finset V} (he : e ⊆ U) (hf : f ⊆ U)
    (hc : ChordCross e f) (hm : tag e ≠ tag f) :
    ∃ t ∈ ((U.powersetCard 3).filter (fun t => weight H t ≠ 1)), ∃ x ∈ U,
        insert x t = e ∪ f := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hd⟩ := crossing_sorted hc
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  have hmix : tag {a,c} ≠ tag {b,d} := by
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hm
    · exact hm.symm
  have hne : used H a c ≠ used H b d := by
    intro h
    apply hmix
    by_cases h1 : used H a c = 1
    · exact ((tagLaw a c hac.ne).mpr h1).trans ((tagLaw b d hbd.ne).mpr (h ▸ h1)).symm
    · have h2 : used H b d ≠ 1 := h ▸ h1
      have ex : tag {a,c} = false := Bool.eq_false_iff.mpr (mt (tagLaw a c hac.ne).mp h1)
      have ey : tag {b,d} = false := Bool.eq_false_iff.mpr (mt (tagLaw b d hbd.ne).mp h2)
      exact ex.trans ey.symm
  have Q : e ∪ f = {a,b,c,d} := by
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      (ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto)
  have quadU : ({a,b,c,d} : Finset V) ⊆ U := Q ▸ union_subset he hf
  have allU (v : V) (h : v=a ∨ v=b ∨ v=c ∨ v=d) : v ∈ U :=
    quadU (by simpa only [mem_insert,mem_singleton] using h)
  have target (i j k x : V) (hij : i<j) (hjk : j<k)
      (hx : x ∈ U) (hq : insert x ({i,j,k} : Finset V) = {a,b,c,d})
      (hb : weight H {i,j,k} ≠ 1) :
      ∃ t ∈ ((U.powersetCard 3).filter (fun t => weight H t ≠ 1)), ∃ x ∈ U,
        insert x t = e ∪ f := by
    have ts : ({i,j,k} : Finset V) ⊆ U := by
      intro z hz; apply quadU; rw [← hq]; exact mem_insert_of_mem hz
    refine ⟨{i,j,k},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ts,?_⟩,hb⟩,x,hx,hq.trans Q.symm⟩
    simp [hij.ne,(hij.trans hjk).ne,hjk.ne]
  by_cases e1 : weight H {a,b,c} = 1
  · by_cases e2 : weight H {a,c,d} = 1
    · by_cases e3 : weight H {a,b,d} = 1
      · by_cases e4 : weight H {b,c,d} = 1
        · rw [weight_triangle H (Or.inl ⟨hab,hbc⟩)] at e1
          rw [weight_triangle H (Or.inl ⟨hac,hcd⟩)] at e2
          rw [weight_triangle H (Or.inl ⟨hab,hbd⟩)] at e3
          rw [weight_triangle H (Or.inl ⟨hbc,hcd⟩)] at e4
          exact (hne (crossing_agrees e1 e2 e3 e4)).elim
        · exact target b c d a hbc hcd (allU a (Or.inl rfl)) rfl e4
      · exact target a b d c hab hbd (allU c (Or.inr (Or.inr (Or.inl rfl))))
          (by ext z; simp only [mem_insert,mem_singleton]; tauto) e3
    · exact target a c d b hac hcd (allU b (Or.inr (Or.inl rfl)))
        (by ext z; simp only [mem_insert,mem_singleton]; tauto) e2
  · exact target a b c d hab hbc (allU d (Or.inr (Or.inr (Or.inr rfl))))
      (by ext z; simp only [mem_insert,mem_singleton]; tauto) e1

theorem mixed_count (U : Finset V) (H : Finset (Finset V)) (tag : Finset V → Bool)
    (tagLaw : ∀ a b, a ≠ b → (tag {a,b} = true ↔ used H a b = 1)) :
    (∑ e ∈ Chords U, ((Chords U).filter fun f => ChordCross e f ∧ tag e ≠ tag f).card) ≤
      2*U.card*((U.powersetCard 3).filter (fun t => weight H t ≠ 1)).card := by
  classical
  have B := ordered_mixed_budget U ((U.powersetCard 3).filter (fun t => weight H t ≠ 1))
    tag (fun _ _ he hf hc hm => crossing_bad_face U H tag tagLaw he hf hc hm)
  calc
    _ = (((Chords U) ×ˢ (Chords U)).filter
        (fun p => ChordCross p.1 p.2 ∧ tag p.1 ≠ tag p.2)).card := by
      simp only [card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ _ := B

end ConvexDiagonal
