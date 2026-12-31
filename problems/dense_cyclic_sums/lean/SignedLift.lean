module
public import problems.dense_cyclic_sums.lean.AbsorptionGlue
public import problems.dense_cyclic_sums.lean.LinkAvoid

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

/-- Lift a signed core edge to an actual edge by choosing the occurrence
identity for X and negating the signed Z label. -/
def liftSignedEdge (f : G→C) (e : CoreEdge G) : Edge G C :=
  (f e.1,e.2.1,-e.2.2)

def liftSignedPiece (f : G→C) (P : AbsPiece G G) : AbsPiece G C :=
  ⟨P.x.image f,P.y,P.z.image Neg.neg⟩

@[simp] theorem liftSignedPiece_cup (f : G→C) (P Q : AbsPiece G G) :
    liftSignedPiece f (P.cup Q) = (liftSignedPiece f P).cup (liftSignedPiece f Q) := by
  simp [liftSignedPiece,AbsPiece.cup,Finset.image_union]

theorem liftSignedPiece_disjoint (I : DenseInstance G C) (f : G→C)
    {P Q : AbsPiece G G} (h : P.disj Q)
    (hP : ∀ x∈P.x,I.label (f x)=x)
    (hQ : ∀ x∈Q.x,I.label (f x)=x) :
    (liftSignedPiece f P).disj (liftSignedPiece f Q) := by
  refine ⟨?_,h.2.1,?_⟩
  · rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨x,hx,hxc⟩ := Finset.mem_image.mp hc
    obtain ⟨y,hy,hyc⟩ := Finset.mem_image.mp hc'
    have hxy : x=y := by
      have hh := congrArg I.label (hxc.trans hyc.symm)
      rwa [hP x hx,hQ y hy] at hh
    exact Finset.disjoint_left.mp h.1 hx (hxy ▸ hy)
  · rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨x,hx,hxc⟩ := Finset.mem_image.mp hc
    obtain ⟨y,hy,hyc⟩ := Finset.mem_image.mp hc'
    have hxy : x=y := neg_injective (hxc.trans hyc.symm)
    exact Finset.disjoint_left.mp h.2.2 hx (hxy ▸ hy)

/-- The signed matching is transported edge by edge to the actual instance.
The hypotheses require label preservation at the selected occurrence IDs,
not distinct labels in the original sequence. -/
theorem lift_signed_perfect (I : DenseInstance G C) (f : G→C)
    (P : AbsPiece G G) (M : Finset (CoreEdge G)) (hM : IsMatching M)
    (hP : edgePiece M=P)
    (hX : ∀ e∈M, f e.1∈I.X ∧ I.label (f e.1)=e.1)
    (hY : ∀ e∈M, e.2.1∈I.Y)
    (hZ : ∀ e∈M, -e.2.2∈I.Z)
    (hSum : ∀ e∈M, e.1+e.2.1+e.2.2=0) :
    PerfectOn I (liftSignedPiece f P) (M.image (liftSignedEdge f)) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨e0,he0,rfl⟩ := Finset.mem_image.mp he
    apply (I.mem_edges _).2
    exact ⟨(hX e0 he0).1,hY e0 he0,hZ e0 he0,by
      change I.label (f e0.1)+e0.2.1 = -e0.2.2
      rw [(hX e0 he0).2]
      exact eq_neg_iff_add_eq_zero.mpr (hSum e0 he0)⟩
  · constructor
    · intro a ha b hb hab
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp hb
      have H := congrArg I.label hab
      change I.label (f e.1)=I.label (f e'.1) at H
      rw [(hX e he).2,(hX e' he').2] at H
      exact congrArg (liftSignedEdge f) (hM.injX e he e' he' H)
    · intro a ha b hb hab
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp hb
      exact congrArg (liftSignedEdge f) (hM.injY e he e' he' hab)
    · intro a ha b hb hab
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp hb
      have H : e.2.2=e'.2.2 := neg_injective hab
      exact congrArg (liftSignedEdge f) (hM.injZ e he e' he' H)
  · rw [← hP]
    simp [edgePiece,liftSignedPiece,liftSignedEdge,Finset.image_image,Function.comp_def]

/-- One can choose a representative occurrence for each label in an active
support, even when the sequence contains arbitrary repeated labels. -/
def chooseRepresentative (I : DenseInstance G C) [Nonempty C] (a : G) : C :=
  if h : a∈I.support then
    Classical.choose (Finset.mem_image.mp h)
  else Classical.choice inferInstance

omit [AddCommGroup G] [DecidableEq C] in
theorem chooseRepresentative_spec (I : DenseInstance G C) [Nonempty C] {a : G}
    (ha : a∈I.support) :
    chooseRepresentative I a∈I.X ∧ I.label (chooseRepresentative I a)=a := by
  unfold chooseRepresentative
  rw [dite_eq_left ha]
  exact Classical.choose_spec (Finset.mem_image.mp ha)

/-- For an edge anchored at a prescribed real clone, override only that
one label. Its physical occurrence identity is now fixed. -/
def overrideRepresentative (f : G→C) (a : G) (c : C) (x : G) : C :=
  if x=a then c else f x

omit [AddCommGroup G] [DecidableEq C] in
theorem overrideRepresentative_at (f : G→C) (a : G) (c : C) :
    overrideRepresentative f a c a=c := by simp [overrideRepresentative]

omit [AddCommGroup G] [DecidableEq C] in
theorem overrideRepresentative_spec (I : DenseInstance G C) (f : G→C) (a : G) (c : C)
    (hc : c∈I.X ∧ I.label c=a) (x : G)
    (hx : x=a ∨ (f x∈I.X ∧ I.label (f x)=x)) :
    overrideRepresentative f a c x∈I.X ∧ I.label (overrideRepresentative f a c x)=x := by
  by_cases h : x=a
  · subst x
    simpa [overrideRepresentative] using hc
  · rcases hx with hx|hx
    · exact (h hx).elim
    · simpa [overrideRepresentative,h] using hx

theorem liftSignedPiece_override (f : G→C) (a : G) (c : C) (P : AbsPiece G G)
    (ha : a∉P.x) :
    liftSignedPiece (overrideRepresentative f a c) P=liftSignedPiece f P := by
  unfold liftSignedPiece
  congr 1
  apply Finset.image_congr
  intro x hx
  have hn : x≠a := by intro h; exact ha (h ▸ hx)
  simp [overrideRepresentative,hn]

end DenseCyclicSums
