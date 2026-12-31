module
public import problems.dense_cyclic_sums.lean.PartnerLift
public import problems.dense_cyclic_sums.lean.PartnerBad
public import problems.dense_cyclic_sums.lean.NearFullFinish

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

def signedPairPiece (ab : PartnerVertex G×PartnerVertex G) : AbsPiece G G :=
  signedVertsPiece {ab.1,ab.2}

def signedPieceCharge (P : AbsPiece G G) : G :=
  (∑ x∈P.x,x)+(∑ y∈P.y,y)+∑ z∈P.z,z

omit [AddCommGroup G] in
theorem signedPairPiece_verts (ab : PartnerVertex G×PartnerVertex G) :
    signedPieceVerts (signedPairPiece ab)={ab.1,ab.2} := signedVertsPiece_inverse _

omit [AddCommGroup G] in
theorem signedPairPiece_disjoint {ab cd : PartnerVertex G×PartnerVertex G}
    (h : Disjoint ({ab.1,ab.2}:Finset (PartnerVertex G)) {cd.1,cd.2}) :
    (signedPairPiece ab).disj (signedPairPiece cd) := by
  apply (signedPieceVerts_disj _ _).mp
  simpa only [signedPairPiece_verts] using h

/-- Partner pair membership implies both physical vertices lie in the signed
core. The ordered pair is never a loop. -/
theorem signedPairPiece_sub {X Y Z : Finset G} {s t : G} {j : Fin 3}
    {ab : PartnerVertex G×PartnerVertex G}
    (h : ab∈signedPartnerPairs X Y Z s t j) :
    (signedPairPiece ab).sub ⟨X,Y,Z⟩ := by
  have hh := mem_signedPartnerPairs.mp h
  have H : signedPieceVerts (signedPairPiece ab)⊆signedPieceVerts ⟨X,Y,Z⟩ := by
    rw [signedPairPiece_verts]
    intro v hv
    rcases Finset.mem_insert.mp hv with h|h
    · simpa [h] using hh.1
    · rw [Finset.mem_singleton.mp h]
      exact hh.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have H' := H ((mem_signedPieceVerts (signedPairPiece ab) (0,a)).mpr (Or.inl ⟨rfl,ha⟩))
    simpa [mem_signedPieceVerts] using H'
  · intro a ha
    have H' := H ((mem_signedPieceVerts (signedPairPiece ab) (1,a)).mpr (Or.inr (Or.inl ⟨rfl,ha⟩)))
    simpa [mem_signedPieceVerts] using H'
  · intro a ha
    have H' := H ((mem_signedPieceVerts (signedPairPiece ab) (2,a)).mpr (Or.inr (Or.inr ⟨rfl,ha⟩)))
    simpa [mem_signedPieceVerts] using H'

theorem signedPairPiece_X {X Y Z : Finset G} {s t : G}
    {ab : PartnerVertex G×PartnerVertex G}
    (h : ab∈signedPartnerPairs X Y Z s t 0) :
    signedPairPiece ab=⟨{ab.1.2},∅,{-t-ab.1.2}⟩ := by
  obtain ⟨⟨j,a⟩,b⟩ := ab
  -- Extract the type and image equations without changing the others.
  have hj : j=0 := (mem_signedPartnerPairs.mp h).2.1
  subst j
  have hb : b=(2,-t-a) := by
    simpa [partnerPerm,partnerMap] using (mem_signedPartnerPairs.mp h).2.2.2.2
  subst b
  simp [signedPairPiece,signedVertsPiece,Finset.filter_insert,Finset.filter_singleton]

theorem signedPairPiece_Y {X Y Z : Finset G} {s t : G}
    {ab : PartnerVertex G×PartnerVertex G}
    (h : ab∈signedPartnerPairs X Y Z s t 1) :
    signedPairPiece ab=⟨∅,{ab.1.2,t-s-ab.1.2},∅⟩ ∧ ab.1.2≠t-s-ab.1.2 := by
  obtain ⟨⟨j,a⟩,b⟩ := ab
  have hj : j=1 := (mem_signedPartnerPairs.mp h).2.1
  subst j
  have hb : b=(1,t-s-a) := by
    simpa [partnerPerm,partnerMap] using (mem_signedPartnerPairs.mp h).2.2.2.2
  subst b
  have hn := (mem_signedPartnerPairs.mp h).2.2.2.1
  refine ⟨by simp [signedPairPiece,signedVertsPiece,Finset.filter_insert,Finset.filter_singleton], ?_⟩
  intro ha
  exact hn (Prod.ext rfl ha.symm)

theorem signedPairPiece_Z {X Y Z : Finset G} {s t : G}
    {ab : PartnerVertex G×PartnerVertex G}
    (h : ab∈signedPartnerPairs X Y Z s t 2) :
    signedPairPiece ab=⟨{s-ab.1.2},∅,{ab.1.2}⟩ := by
  obtain ⟨⟨j,a⟩,b⟩ := ab
  have hj : j=2 := (mem_signedPartnerPairs.mp h).2.1
  subst j
  have hb : b=(0,s-a) := by
    simpa [partnerPerm,partnerMap] using (mem_signedPartnerPairs.mp h).2.2.2.2
  subst b
  simp [signedPairPiece,signedVertsPiece,Finset.filter_insert,Finset.filter_singleton]

/-- §7.3: three mutually disjoint partner pairs of the same index, one of
each type, give exactly two vertices per class and total signed charge zero.
In the abelian specialization no further product condition is needed. -/
theorem signed_partner_triple {X Y Z : Finset G} {s t : G}
    {a b c : PartnerVertex G×PartnerVertex G}
    (ha : a∈signedPartnerPairs X Y Z s t 0)
    (hb : b∈signedPartnerPairs X Y Z s t 1)
    (hc : c∈signedPartnerPairs X Y Z s t 2)
    (hac : (signedPairPiece a).disj (signedPairPiece c)) :
    let P := ((signedPairPiece a).cup (signedPairPiece b)).cup (signedPairPiece c)
    P.sub ⟨X,Y,Z⟩ ∧ P.x.card=2 ∧ P.y.card=2 ∧ P.z.card=2 ∧ signedPieceCharge P=0 := by
  dsimp only
  have hax := signedPairPiece_X ha
  obtain ⟨hby,hbn⟩ := signedPairPiece_Y hb
  have hcz := signedPairPiece_Z hc
  have h1 := signedPairPiece_sub ha
  have h2 := signedPairPiece_sub hb
  have h3 := signedPairPiece_sub hc
  have hxn : a.1.2≠s-c.1.2 := by
    have H := hac.1
    rw [hax,hcz] at H
    simpa using H
  have hzn : -t-a.1.2≠c.1.2 := by
    have H := hac.2.2
    rw [hax,hcz] at H
    simpa using H
  refine ⟨⟨Finset.union_subset (Finset.union_subset h1.1 h2.1) h3.1,
      Finset.union_subset (Finset.union_subset h1.2.1 h2.2.1) h3.2.1,
      Finset.union_subset (Finset.union_subset h1.2.2 h2.2.2) h3.2.2⟩,?_⟩
  rw [hax,hby,hcz]
  simp only [AbsPiece.cup,Finset.union_empty,Finset.empty_union,Finset.singleton_union]
  refine ⟨by simp [hxn],by simp [hbn],by simp [hzn],?_⟩
  simp [signedPieceCharge,Finset.sum_insert,hxn,hbn,hzn]
  abel

variable {C : Type*} [DecidableEq C]

/-- A signed zero-charge piece becomes an actual clone piece of the same
class sizes and zero charge, by the designated representative map. -/
theorem lift_signed_piece_charge (I : DenseInstance G C) (f : G→C)
    (P : AbsPiece G G) (hf : ∀ a∈P.x,I.label (f a)=a) :
    pieceCharge I (liftSignedPiece f P)=signedPieceCharge P := by
  have hinj : Set.InjOn f (↑P.x : Set G) := by
    intro a ha b hb he
    exact (hf a ha).symm.trans ((congrArg I.label he).trans (hf b hb))
  unfold pieceCharge DenseInstance.charge liftSignedPiece signedPieceCharge
  dsimp
  rw [Finset.sum_image hinj,Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  have he : (∑ a∈P.x,I.label (f a))=∑ a∈P.x,a :=
    Finset.sum_congr rfl fun a ha=>hf a ha
  rw [he,Finset.sum_neg_distrib,sub_neg_eq_add]

theorem lift_signed_piece_size (I : DenseInstance G C) (f : G→C)
    (P : AbsPiece G G) (hf : ∀ a∈P.x,I.label (f a)=a) :
    (liftSignedPiece f P).x.card=P.x.card ∧
      (liftSignedPiece f P).y.card=P.y.card ∧ (liftSignedPiece f P).z.card=P.z.card := by
  refine ⟨Finset.card_image_of_injOn ?_,rfl,Finset.card_image_of_injective _ neg_injective⟩
  intro a ha b hb he
  exact (hf a ha).symm.trans ((congrArg I.label he).trans (hf b hb))

theorem lift_signed_piece_sub (I : DenseInstance G C) (f : G→C)
    {P : AbsPiece G G} {X Y Z : Finset G}
    (hP : P.sub ⟨X,Y,Z⟩)
    (hf : ∀ a∈X,f a∈I.X) (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    (liftSignedPiece f P).sub (instancePiece I) := by
  refine ⟨?_,hP.2.1.trans hy,?_⟩
  · intro a ha
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    exact hf _ (hP.1 ha')
  · exact (Finset.image_subset_image hP.2.2).trans hz

/-- Actual 2-by-2-by-2 piece supplied by a template edge to the local
absorber construction. -/
theorem lift_signed_partner_triple (I : DenseInstance G C) (f : G→C)
    {X Y Z : Finset G} {s t : G}
    {a b c : PartnerVertex G×PartnerVertex G}
    (ha : a∈signedPartnerPairs X Y Z s t 0)
    (hb : b∈signedPartnerPairs X Y Z s t 1)
    (hc : c∈signedPartnerPairs X Y Z s t 2)
    (hac : (signedPairPiece a).disj (signedPairPiece c))
    (hf : ∀ x∈X,f x∈I.X ∧ I.label (f x)=x)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    let P := liftSignedPiece f (((signedPairPiece a).cup (signedPairPiece b)).cup (signedPairPiece c))
    P.sub (instancePiece I) ∧ P.x.card=2 ∧ P.y.card=2 ∧ P.z.card=2 ∧ pieceCharge I P=0 := by
  obtain ⟨hs,hx,hY,hZ,hcharge⟩ := signed_partner_triple ha hb hc hac
  let Q := ((signedPairPiece a).cup (signedPairPiece b)).cup (signedPairPiece c)
  change Q.sub ⟨X,Y,Z⟩ at hs
  have hfQ : ∀ a∈Q.x,I.label (f a)=a := fun a ha=>(hf a (hs.1 ha)).2
  have hsize := lift_signed_piece_size I f Q hfQ
  have hsub := lift_signed_piece_sub I f hs (fun a ha=>(hf a ha).1) hy hz
  have hchg := lift_signed_piece_charge I f Q hfQ
  exact ⟨hsub,hsize.1.trans hx,hsize.2.1.trans hY,hsize.2.2.trans hZ,hchg.trans hcharge⟩

end DenseCyclicSums
