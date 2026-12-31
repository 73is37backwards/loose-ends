module
public import problems.dense_cyclic_sums.lean.CoreSwitch

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def coreRot (e : CoreEdge G) : CoreEdge G := (e.2.1,e.2.2,e.1)

def pieceRot (P : AbsPiece G G) : AbsPiece G G := ⟨P.y,P.z,P.x⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem coreRot_injective : Function.Injective (coreRot : CoreEdge G → CoreEdge G) := by
  intro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simp [coreRot] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem coreRot_three (e : CoreEdge G) : coreRot (coreRot (coreRot e))=e := by
  rcases e with ⟨a,b,c⟩
  rfl

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem pieceRot_three (P : AbsPiece G G) : pieceRot (pieceRot (pieceRot P))=P := by
  cases P; rfl

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem coreRot_image_three (F : Finset (CoreEdge G)) :
    ((F.image coreRot).image coreRot).image coreRot = F := by
  simp only [Finset.image_image,Function.comp_def,coreRot_three,Finset.image_id']

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem pieceRot_cup (P Q : AbsPiece G G) :
    pieceRot (P.cup Q) = (pieceRot P).cup (pieceRot Q) := rfl

omit [Fintype G] in
theorem corePerfect_rotate {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {P : AbsPiece G G} {M : Finset (CoreEdge G)} (hM : CorePerfect X Y Z F P M) :
    CorePerfect Y Z X (F.image coreRot) (pieceRot P) (M.image coreRot) := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> intro a ha b hb heq <;>
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha <;>
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
    · exact congrArg coreRot (hM.1.injY e he f hf heq)
    · exact congrArg coreRot (hM.1.injZ e he f hf heq)
    · exact congrArg coreRot (hM.1.injX e he f hf heq)
  · rw [← hM.2.1]
    simp [edgePiece,pieceRot,Finset.image_image,Function.comp_def,coreRot]
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx,hy,hz,hzero,hF⟩ := hM.2.2 f hf
    refine ⟨hy,hz,hx,?_,?_⟩
    · simpa only [coreRot,add_comm,add_left_comm,add_assoc] using hzero
    · intro h
      obtain ⟨j,hj,hjf⟩ := Finset.mem_image.mp h
      exact hF (coreRot_injective hjf ▸ hj)

omit [Fintype G] in
def CoreSwitch.rotate {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {B P Q : AbsPiece G G} (S : CoreSwitch X Y Z F B P Q) :
    CoreSwitch Y Z X (F.image coreRot) (pieceRot B) (pieceRot P) (pieceRot Q) where
  helper := pieceRot S.helper
  before := S.before.image coreRot
  after := S.after.image coreRot
  beforePerfect := by simpa using corePerfect_rotate S.beforePerfect
  afterPerfect := by simpa using corePerfect_rotate S.afterPerfect
  disjP := ⟨S.disjP.2.1,S.disjP.2.2,S.disjP.1⟩
  disjQ := ⟨S.disjQ.2.1,S.disjQ.2.2,S.disjQ.1⟩
  avoidance := ⟨S.avoidance.2.1,S.avoidance.2.2,S.avoidance.1⟩
  sizeX := S.sizeY
  sizeY := S.sizeZ
  sizeZ := S.sizeX

/-- The deletion budget is a bound at every vertex of the core. -/
def CoreDegreeBound (F : Finset (CoreEdge G)) (D : ℕ) : Prop :=
  (∀ x, (F.filter fun e => e.1=x).card≤D) ∧
  (∀ y, (F.filter fun e => e.2.1=y).card≤D) ∧
  (∀ z, (F.filter fun e => e.2.2=z).card≤D)

omit [AddCommGroup G] [Fintype G] in
theorem coreDegreeBound_rotate {F : Finset (CoreEdge G)} {D : ℕ}
    (h : CoreDegreeBound F D) : CoreDegreeBound (F.image coreRot) D := by
  constructor
  · intro x
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ coreRot_injective]
    exact h.2.1 x
  · constructor
    · intro x
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injective _ coreRot_injective]
      exact h.2.2 x
    · intro x
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injective _ coreRot_injective]
      exact h.1 x

/-- Numerical room for the three possible common-link orientations,
with at most L forbidden vertices in any one class. -/
def CoreLinkRoom (X Y Z : Finset G) (D L : ℕ) : Prop :=
    (Fintype.card G-Y.card)+3*L+3+2*D+Fintype.card G<2*X.card ∧
    2*(Fintype.card G-Y.card)+4*L+4+4*D+Fintype.card G<2*Z.card

def CoreAllLinkRoom (X Y Z : Finset G) (D L : ℕ) : Prop :=
  CoreLinkRoom X Y Z D L ∧ CoreLinkRoom Y Z X D L ∧ CoreLinkRoom Z X Y D L

omit [AddCommGroup G] [DecidableEq G] in
theorem coreAllLinkRoom_rotate {X Y Z : Finset G} {D L : ℕ}
    (h : CoreAllLinkRoom X Y Z D L) : CoreAllLinkRoom Y Z X D L :=
  ⟨h.2.1,h.2.2,h.1⟩

def PieceSizeLE (B : AbsPiece G G) (L : ℕ) : Prop :=
  B.x.card≤L ∧ B.y.card≤L ∧ B.z.card≤L

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem pieceSizeLE_rotate {B : AbsPiece G G} {L : ℕ} (h : PieceSizeLE B L) :
    PieceSizeLE (pieceRot B) L := ⟨h.2.1,h.2.2,h.1⟩

theorem core_link_switch_room (X Y Z : Finset G) (B : AbsPiece G G) (F : Finset (CoreEdge G))
    (g r s : G) (D L : ℕ) (hg : g≠0)
    (hr : r∈X) (hrg : r-g∈X) (hs : -s∈Z) (hsg : g-s∈Z)
    (hD : CoreDegreeBound F D) (hR : CoreLinkRoom X Y Z D L) (hB : PieceSizeLE B L) :
    Nonempty (CoreSwitch X Y Z F B (corePair r (-s)) (corePair (r-g) (g-s))) := by
  exact core_link_switch X Y Z B F g r s D hg hr hrg hs hsg hD.1 hD.2.2 (by
    obtain ⟨h1,h2⟩ := hR
    obtain ⟨hx,hy,hz⟩ := hB
    omega) (by obtain ⟨h1,h2⟩ := hR; obtain ⟨hx,hy,hz⟩ := hB; omega)

end DenseCyclicSums
