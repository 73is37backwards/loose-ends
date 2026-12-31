module
public import problems.calbet_zero_link_turan.lean.B3Core
@[expose] public section

namespace SignedDaisies
open Finset

/-- Symmetric pair-coordinate after fixing the common root. -/
def pairValue {n:ℕ}(D:Finset (Fin n)→ZMod 3)(I:Finset (Fin n))(x y:Fin n):ZMod 3:=
  D (I ∪ {x,y})

theorem pairValue_comm {n:ℕ}(D:Finset (Fin n)→ZMod 3)(I:Finset (Fin n))(x y:Fin n):
    pairValue D I x y=pairValue D I y x:=by
  unfold pairValue
  congr 1
  ext j
  simp [or_left_comm]

/-- The selected pair crosses the other pair in the inherited linear order. -/
abbrev interleaves {n:ℕ}(x y u v:Fin n):Prop:=
  (x<u ∧ u<y ∧ (v<x ∨ y<v)) ∨ (x<v ∧ v<y ∧ (u<x ∨ y<u))

theorem interleaves_comm {n:ℕ}(x y u v:Fin n):
    interleaves x y u v ↔ interleaves x y v u:=by
  unfold interleaves
  exact or_comm

/-- With five equal nonzero pair-coordinates, Plücker determines the sixth:
it is twice the common value for a crossing pair, and zero otherwise. -/
theorem plucker_pair_ordered {n r:ℕ}(D:Finset (Fin n)→ZMod 3)(hP:PluckerRankTwo r D)
    (I:Finset (Fin n))(hI:I.card+2=r)(k:ZMod 3)(hk:k≠0)
    (x y u v:Fin n)(hxy:x<y)(huv:u<v)
    (hxu:x≠u)(hxv:x≠v)(hyu:y≠u)(hyv:y≠v)
    (hx:x∉I)(hy:y∉I)(hu:u∉I)(hv:v∉I)
    (hxuC:pairValue D I x u=k)(hxvC:pairValue D I x v=k)
    (hyuC:pairValue D I y u=k)(hyvC:pairValue D I y v=k)
    (huvC:pairValue D I u v=k):
    pairValue D I x y=if interleaves x y u v then 2*k else 0:=by
  classical
  have huxC:pairValue D I u x=k:=(pairValue_comm D I u x).trans hxuC
  have hvxC:pairValue D I v x=k:=(pairValue_comm D I v x).trans hxvC
  have huyC:pairValue D I u y=k:=(pairValue_comm D I u y).trans hyuC
  have hvyC:pairValue D I v y=k:=(pairValue_comm D I v y).trans hyvC
  by_cases h1:y<u
  · have H:=hP I x y u v hI hxy h1 huv hx hy hu hv
    change pairValue D I x y*pairValue D I u v-pairValue D I x u*pairValue D I y v+
      pairValue D I x v*pairValue D I y u=0 at H
    rw [huvC,hxuC,hyvC,hxvC,hyuC] at H
    rw [ite_eq_right (by unfold interleaves; omega)]
    have H0:pairValue D I x y*k=0:=by linear_combination H
    exact (mul_eq_zero.mp H0).resolve_right hk
  · by_cases h2:v<x
    · have H:=hP I u v x y hI huv h2 hxy hu hv hx hy
      change pairValue D I u v*pairValue D I x y-pairValue D I u x*pairValue D I v y+
        pairValue D I u y*pairValue D I v x=0 at H
      rw [huvC,huxC,hvyC,huyC,hvxC] at H
      rw [ite_eq_right (by unfold interleaves; omega)]
      have H0:pairValue D I x y*k=0:=by linear_combination H
      exact (mul_eq_zero.mp H0).resolve_right hk
    · by_cases h3:x<u
      · have h4:u<y:=by omega
        by_cases h5:y<v
        · have H:=hP I x u y v hI h3 h4 h5 hx hu hy hv
          change pairValue D I x u*pairValue D I y v-pairValue D I x y*pairValue D I u v+
            pairValue D I x v*pairValue D I u y=0 at H
          rw [hxuC,hyvC,huvC,hxvC,huyC] at H
          rw [ite_eq_left (by unfold interleaves; omega)]
          have H0:(pairValue D I x y-2*k)*k=0:=by linear_combination -H
          exact sub_eq_zero.mp ((mul_eq_zero.mp H0).resolve_right hk)
        · have hvy:v<y:=by omega
          have H:=hP I x u v y hI h3 huv hvy hx hu hv hy
          change pairValue D I x u*pairValue D I v y-pairValue D I x v*pairValue D I u y+
            pairValue D I x y*pairValue D I u v=0 at H
          rw [hxuC,hvyC,hxvC,huyC,huvC] at H
          rw [ite_eq_right (by unfold interleaves; omega)]
          have H0:pairValue D I x y*k=0:=by linear_combination H
          exact (mul_eq_zero.mp H0).resolve_right hk
      · have h4:u<x:=by omega
        by_cases h5:v<y
        · have hxv':x<v:=by omega
          have H:=hP I u x v y hI h4 hxv' h5 hu hx hv hy
          change pairValue D I u x*pairValue D I v y-pairValue D I u v*pairValue D I x y+
            pairValue D I u y*pairValue D I x v=0 at H
          rw [huxC,hvyC,huvC,huyC,hxvC] at H
          rw [ite_eq_left (by unfold interleaves; omega)]
          have H0:(pairValue D I x y-2*k)*k=0:=by linear_combination -H
          exact sub_eq_zero.mp ((mul_eq_zero.mp H0).resolve_right hk)
        · have hyv':y<v:=by omega
          have H:=hP I u x y v hI h4 hxy hyv' hu hx hy hv
          change pairValue D I u x*pairValue D I y v-pairValue D I u y*pairValue D I x v+
            pairValue D I u v*pairValue D I x y=0 at H
          rw [huxC,hyvC,huyC,hxvC,huvC] at H
          rw [ite_eq_right (by unfold interleaves; omega)]
          have H0:pairValue D I x y*k=0:=by linear_combination H
          exact (mul_eq_zero.mp H0).resolve_right hk

theorem plucker_pair {n r:ℕ}(D:Finset (Fin n)→ZMod 3)(hP:PluckerRankTwo r D)
    (I:Finset (Fin n))(hI:I.card+2=r)(k:ZMod 3)(hk:k≠0)
    (x y u v:Fin n)(hxy:x<y)(huv:u≠v)
    (hxu:x≠u)(hxv:x≠v)(hyu:y≠u)(hyv:y≠v)
    (hx:x∉I)(hy:y∉I)(hu:u∉I)(hv:v∉I)
    (hxuC:pairValue D I x u=k)(hxvC:pairValue D I x v=k)
    (hyuC:pairValue D I y u=k)(hyvC:pairValue D I y v=k)
    (huvC:pairValue D I u v=k):
    pairValue D I x y=if interleaves x y u v then 2*k else 0:=by
  classical
  rcases lt_or_gt_of_ne huv with h|h
  · exact plucker_pair_ordered D hP I hI k hk x y u v hxy h hxu hxv hyu hyv hx hy hu hv
      hxuC hxvC hyuC hyvC huvC
  · have H:=plucker_pair_ordered D hP I hI k hk x y v u hxy h hxv hxu hyv hyu hx hy hv hu
      hxvC hxuC hyvC hyuC ((pairValue_comm D I v u).trans huvC)
    simpa only [interleaves_comm x y v u] using H

/-- The four labels 1,2,4,7 have XOR zero; any ordering of them admits
a fifth label i and an auxiliary label z yielding exactly the needed bases. -/
def fanoQuad : Finset (Fin 7):={0,1,3,6}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem fano_quad_witness (a b c d:Fin 7)
    (ha:a∈fanoQuad)(hb:b∈fanoQuad)(hc:c∈fanoQuad)(hd:d∈fanoQuad)
    (hab:a≠b)(hac:a≠c)(had:a≠d)(hbc:b≠c)(hbd:b≠d)(hcd:c≠d):
    ∃ i z:Fin 7, i≠a ∧ i≠b ∧ i≠c ∧ i≠d ∧ z≠i ∧ z≠a ∧ z≠b ∧ z≠c ∧ z≠d ∧
      basisTriple i a b ∧ basisTriple i a d ∧ basisTriple i a z ∧
      basisTriple i c b ∧ basisTriple i c d ∧ basisTriple i c z ∧
      basisTriple i b z ∧ basisTriple i d z:=by
  revert a b c d
  unfold basisTriple
  decide

/-- No augmented Fano complement has all its basis coordinates equal
to one nonzero ternary value in a Plücker coordinate system. -/
theorem fano_signed_obstruction {n r:ℕ}(D:Finset (Fin n)→ZMod 3)(hP:PluckerRankTwo r D)
    (k:ZMod 3)(hk:k≠0):¬B3Copy r (SignedEdges r D k):=by
  classical
  rintro ⟨S,f,hS,hf,hdisj,hE⟩
  let T:=fanoQuad.image f
  have hT:T.card=4:=by
    unfold T
    rw [card_image_of_injective _ hf]
    decide
  let iso:=T.orderIsoOfFin hT
  let g:Fin 4→Fin 7:=fun j=>Function.invFun f (iso j).val
  have hg:∀ j,g j∈fanoQuad ∧ f (g j)=(iso j).val:=by
    intro j
    obtain ⟨i,hi,he⟩:=mem_image.mp (iso j).property
    have hgi:g j=i:=by
      dsimp [g]
      rw [←he]
      exact Function.leftInverse_invFun hf i
    rw [hgi]
    exact ⟨hi,he⟩
  have hginj:Function.Injective g:=by
    intro i j h
    apply iso.injective
    apply Subtype.ext
    rw [←(hg i).2,←(hg j).2,h]
  let a:=g 0
  let b:=g 1
  let c:=g 2
  let d:=g 3
  have hab:f a<f b:=by
    change f (g 0)<f (g 1)
    rw [(hg 0).2,(hg 1).2]
    exact iso.strictMono (by decide : (0:Fin 4)<1)
  have hbc:f b<f c:=by
    change f (g 1)<f (g 2)
    rw [(hg 1).2,(hg 2).2]
    exact iso.strictMono (by decide : (1:Fin 4)<2)
  have hcd:f c<f d:=by
    change f (g 2)<f (g 3)
    rw [(hg 2).2,(hg 3).2]
    exact iso.strictMono (by decide : (2:Fin 4)<3)
  obtain ⟨i,z,hia,hib,hic,hid,hzi,hza,hzb,hzc,hzd,habB,hadB,hazB,hcbB,hcdB,hczB,hbzB,hdzB⟩:=
    fano_quad_witness a b c d (hg 0).1 (hg 1).1 (hg 2).1 (hg 3).1
      (hginj.ne (by decide)) (hginj.ne (by decide)) (hginj.ne (by decide))
      (hginj.ne (by decide)) (hginj.ne (by decide)) (hginj.ne (by decide))
  let I:=insert (f i) S
  have hI:I.card+2=r:=by
    unfold I
    rw [card_insert_of_notMem (hdisj i)]
    omega
  have hout:∀ j,j≠i→f j∉I:=by
    intro j hj
    simp [I,hdisj j,hf.ne hj]
  have hconst:∀ u v,basisTriple i u v→pairValue D I (f u) (f v)=k:=by
    intro u v huv
    have H: D (S ∪ {f i,f u,f v})=k:=(mem_filter.mp (hE i u v huv)).2
    have HE:I ∪ {f u,f v}=S ∪ {f i,f u,f v}:=by
      ext t
      simp [I,or_left_comm]
    unfold pairValue
    rw [HE,H]
  have H1:=plucker_pair D hP I hI k hk (f a) (f c) (f b) (f z) (hab.trans hbc)
    (hf.ne hzb.symm) hab.ne (hf.ne hza.symm) hbc.ne' (hf.ne hzc.symm)
    (hout a hia.symm) (hout c hic.symm) (hout b hib.symm) (hout z hzi)
    (hconst a b habB) (hconst a z hazB) (hconst c b hcbB) (hconst c z hczB) (hconst b z hbzB)
  have H2:=plucker_pair D hP I hI k hk (f a) (f c) (f d) (f z) (hab.trans hbc)
    (hf.ne hzd.symm) (hab.trans (hbc.trans hcd)).ne (hf.ne hza.symm) hcd.ne (hf.ne hzc.symm)
    (hout a hia.symm) (hout c hic.symm) (hout d hid.symm) (hout z hzi)
    (hconst a d hadB) (hconst a z hazB) (hconst c d hcdB) (hconst c z hczB) (hconst d z hdzB)
  have haz':f a≠f z:=hf.ne hza.symm
  have hcz':f c≠f z:=hf.ne hzc.symm
  by_cases hz:f a<f z ∧ f z<f c
  · have H1':¬interleaves (f a) (f c) (f b) (f z):=by unfold interleaves; omega
    have H2':interleaves (f a) (f c) (f d) (f z):=by unfold interleaves; omega
    rw [ite_eq_right H1'] at H1
    rw [ite_eq_left H2'] at H2
    have hzero:2*k=0:=H2.symm.trans H1
    exact hk ((mul_eq_zero.mp hzero).resolve_left (by decide))
  · have H1':interleaves (f a) (f c) (f b) (f z):=by unfold interleaves; omega
    have H2':¬interleaves (f a) (f c) (f d) (f z):=by unfold interleaves; omega
    rw [ite_eq_left H1'] at H1
    rw [ite_eq_right H2'] at H2
    have hzero:2*k=0:=H1.symm.trans H2
    exact hk ((mul_eq_zero.mp hzero).resolve_left (by decide))

#print axioms fano_signed_obstruction

end SignedDaisies
