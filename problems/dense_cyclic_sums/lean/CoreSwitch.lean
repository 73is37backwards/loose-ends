module
public import problems.dense_cyclic_sums.lean.TripleChoice
public import problems.dense_cyclic_sums.lean.AbsorptionGlue

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A signed core has third labels equal to the negatives of the sum labels. -/
def CoreValid (X Y Z : Finset G) (F : Finset (CoreEdge G)) (e : CoreEdge G) : Prop :=
  e.1∈X ∧ e.2.1∈Y ∧ e.2.2∈Z ∧ e.1+e.2.1+e.2.2=0 ∧ e∉F

def CorePerfect (X Y Z : Finset G) (F : Finset (CoreEdge G)) (P : AbsPiece G G)
    (M : Finset (CoreEdge G)) : Prop :=
  IsMatching M ∧ edgePiece M=P ∧ ∀ e∈M, CoreValid X Y Z F e

def corePair (a c : G) : AbsPiece G G := ⟨{a},∅,{c}⟩

def coreSingleton (e : CoreEdge G) : AbsPiece G G := ⟨{e.1},{e.2.1},{e.2.2}⟩

omit [Fintype G] in
theorem core_perfect_singleton {X Y Z : Finset G} {F : Finset (CoreEdge G)} {e : CoreEdge G}
    (h : CoreValid X Y Z F e) : CorePerfect X Y Z F (coreSingleton e) {e} := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> intro a ha b hb _ <;> simp_all
  · simp [coreSingleton,edgePiece]
  · intro a ha
    simpa [Finset.mem_singleton.mp ha] using h

omit [Fintype G] in
theorem core_perfect_union {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A B : AbsPiece G G} {M N : Finset (CoreEdge G)}
    (hM : CorePerfect X Y Z F A M) (hN : CorePerfect X Y Z F B N) (hAB : A.disj B) :
    CorePerfect X Y Z F (A.cup B) (M∪N) := by
  refine ⟨matching_union_disj hM.1 hN.1 ?_,?_,?_⟩
  · rwa [hM.2.1,hN.2.1]
  · rw [edgePiece_union,hM.2.1,hN.2.1]
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hM.2.2 e he
    · exact hN.2.2 e he

omit [Fintype G] in
theorem core_perfect_image {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    (f : Fin 3 → CoreEdge G) (P : AbsPiece G G)
    (hX : Function.Injective (fun i => (f i).1))
    (hY : Function.Injective (fun i => (f i).2.1))
    (hZ : Function.Injective (fun i => (f i).2.2))
    (hV : ∀ i, CoreValid X Y Z F (f i))
    (hP : edgePiece (Finset.univ.image f)=P) :
    CorePerfect X Y Z F P (Finset.univ.image f) := by
  refine ⟨?_,hP,?_⟩
  · constructor <;> intro a ha b hb heq <;>
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha <;>
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    · exact congrArg f (hX heq)
    · exact congrArg f (hY heq)
    · exact congrArg f (hZ heq)
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hV i

/-- Two core endpoint pairs have a common, disjoint, bounded-size helper
with full core matchings on either alternative. -/
structure CoreSwitch (X Y Z : Finset G) (F : Finset (CoreEdge G))
    (ban P Q : AbsPiece G G) where
  helper : AbsPiece G G
  before : Finset (CoreEdge G)
  after : Finset (CoreEdge G)
  beforePerfect : CorePerfect X Y Z F (helper.cup P) before
  afterPerfect : CorePerfect X Y Z F (helper.cup Q) after
  disjP : helper.disj P
  disjQ : helper.disj Q
  avoidance : helper.disj ban
  sizeX : helper.x.card ≤ 3
  sizeY : helper.y.card ≤ 3
  sizeZ : helper.z.card ≤ 3

theorem core_link_switch (X Y Z : Finset G) (B : AbsPiece G G) (F : Finset (CoreEdge G))
    (g r s : G) (D : ℕ) (hg : g≠0)
    (hr : r∈X) (hrg : r-g∈X) (hs : -s∈Z) (hsg : g-s∈Z)
    (hDX : ∀ x, (F.filter fun e => e.1 = x).card ≤ D)
    (hDZ : ∀ z, (F.filter fun e => e.2.2 = z).card ≤ D)
    (hu : (Fintype.card G-Y.card)+2*B.x.card+B.y.card+3+2*D+Fintype.card G<2*X.card)
    (hv : 2*(Fintype.card G-Y.card)+2*B.z.card+2*B.y.card+4+4*D+Fintype.card G<2*Z.card) :
    Nonempty (CoreSwitch X Y Z F B (corePair r (-s)) (corePair (r-g) (g-s))) := by
  obtain ⟨u,v,hbefore,hafter,⟨hbx,hby,hbz,hax,hay,haz⟩,
    hbu,hbug,hbv,hbvg,hbyr,hbyu,hbys,hun,hun1,hun2,hvn,hvn1,hvn2⟩ :=
    link_switch_witness X Y Z B.x B.y B.z F g r s D hg hr hrg hs hsg hDX hDZ hu hv
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := link_projections g r s u v
  refine ⟨⟨⟨{u,u-g},{v-r,v-u,s-u},{-v,g-v}⟩,
    Finset.univ.image (linkBefore g r s u v),Finset.univ.image (linkAfter g r s u v),
    core_perfect_image _ _ hbx hby hbz hbefore ?_,
    core_perfect_image _ _ hax hay haz hafter ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [edgePiece,Finset.image_image,AbsPiece.cup,corePair,Finset.union_empty,
      Function.comp_def]
    rw [p1,p2,p3]
    congr 1 <;> (ext x; simp [or_assoc,or_left_comm,or_comm])
  · simp only [edgePiece,Finset.image_image,AbsPiece.cup,corePair,Finset.union_empty,
      Function.comp_def]
    rw [p4,p5,p6]
    congr 1 <;> (ext x; simp [or_assoc,or_left_comm,or_comm])
  · have h1 : u-g≠r := by intro h; apply hun2; rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    have h2 : g-v≠ -s := by
      intro h; apply hvn2
      calc v = g-(g-v) := by abel
        _ = s+g := by rw [h]; abel
    simp [AbsPiece.disj,corePair,Finset.disjoint_left,hun,h1,hvn,h2]
  · have h1 : u-g≠r-g := fun h => hun (sub_left_inj.mp h)
    have h2 : -v≠g-s := by intro h; apply hvn1; apply neg_injective; rw [h]; abel
    simp [AbsPiece.disj,corePair,Finset.disjoint_left,hun1,h1,hvn,h2]
  · simp [AbsPiece.disj,Finset.disjoint_left,hbu,hbug,hbv,hbvg,hbyr,hbyu,hbys]
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  · exact (Finset.card_insert_le _ _).trans (by simp)

end DenseCyclicSums
