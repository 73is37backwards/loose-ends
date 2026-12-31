module
public import problems.calbet_zero_link_turan.lean.B3Core
public import problems.calbet_zero_link_turan.lean.PairPlucker
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace SignedDaisies
open Finset Matrix
open scoped BigOperators
noncomputable section

/-- Literal maximal minor: columns indexed in increasing order by S. -/
def orderedDet {n r : ℕ} (V : Fin n → Fin r → ZMod 3)
    (S : Finset (Fin n)) : ZMod 3 :=
  if h : S.card = r then Matrix.det (fun i j : Fin r=>V (S.orderEmbOfFin h j) i) else 0

theorem orderedDet_card {n r : ℕ} (V : Fin n → Fin r → ZMod 3)
    (S : Finset (Fin n)) (h : S.card=r) :
    orderedDet V S = Matrix.det (fun i j : Fin r=>V (S.orderEmbOfFin h j) i) := by
  rw [orderedDet,dite_eq_left h]

private theorem cast_lt_cast {k l:ℕ} (i j:Fin k) :
    Fin.castAdd l i < Fin.castAdd l j ↔ i<j := by rfl

private theorem cast_lt_nat {k l:ℕ} (i:Fin k) (j:Fin l) :
    Fin.castAdd l i < Fin.natAdd k j := by
  change i.val<k+j.val
  omega

private theorem nat_not_lt_cast {k l:ℕ} (i:Fin l) (j:Fin k) :
    ¬ Fin.natAdd k i < Fin.castAdd l j :=
  not_lt_of_ge (cast_lt_nat j i).le

private theorem pair_strictMono {n:ℕ} {a b:Fin n} (hab:a<b) :
    StrictMono (![a,b]:Fin 2→Fin n) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Sign of orienting a single additional point after the fixed sorted
columns. The product is in integer units, hence always ±1. -/
def endpointSign {n k:ℕ} (xs:Fin k→Fin n) (a:Fin n) : ℤˣ :=
  ∏ i, if xs i<a then 1 else -1

/-- The parity of sorting an appended ordered pair factors into the two
individual endpoint signs; all inversions internal to the old list or
the new pair vanish. -/
theorem append_pair_sign {n k:ℕ} (xs:Fin k→Fin n) (hmono:StrictMono xs)
    (a b:Fin n) (hab:a<b) (σ:Equiv.Perm (Fin (k+2)))
    (hcmp:∀ i j, σ i<σ j ↔
      Fin.append xs ![a,b] i < Fin.append xs ![a,b] j) :
    σ.sign = endpointSign xs a * endpointSign xs b := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hinner : ∀ j:Fin (k+2),
      (∏ i ∈ Finset.Iio j, (if σ i<σ j then (1:ℤˣ) else -1)) =
      ∏ i:Fin (k+2), if i<j then
        (if Fin.append xs ![a,b] i < Fin.append xs ![a,b] j then (1:ℤˣ) else -1)
        else 1 := by
    intro j
    simp_rw [hcmp]
    have hI:Finset.Iio j = univ.filter (fun i=>i<j) := by ext i; simp
    rw [hI,Finset.prod_filter]
  simp_rw [hinner]
  rw [Fin.prod_univ_add]
  simp_rw [Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  have hmono' := pair_strictMono hab
  simp +contextual [cast_lt_cast,cast_lt_nat,nat_not_lt_cast,Fin.natAdd_lt_natAdd_iff,
    hmono.lt_iff_lt,hmono'.lt_iff_lt,Fin.prod_univ_two,endpointSign]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h:xs i<a <;> simp [h]

private theorem append_pair_card {n k:ℕ} (I:Finset (Fin n)) (hI:I.card=k)
    {a b:Fin n} (hab:a≠b) (ha:a∉I) (hb:b∉I) :
    (I∪{a,b}).card=k+2 := by
  have hd:Disjoint I ({a,b}:Finset (Fin n)) := by
    rw [Finset.disjoint_left]
    intro x hx h'
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl
    · exact ha hx
    · exact hb hx
  rw [card_union_of_disjoint hd,card_pair hab,hI]

/-- Appending the two labels after the sorted common set. -/
def appendLabels {n k:ℕ} (I:Finset (Fin n)) (hI:I.card=k)
    (a b:Fin n) : Fin (k+2)→Fin n :=
  Fin.append (I.orderEmbOfFin hI) ![a,b]

private theorem appendLabels_mem {n k:ℕ} (I:Finset (Fin n)) (hI:I.card=k)
    (a b:Fin n) (i:Fin (k+2)) :
    appendLabels I hI a b i∈I∪{a,b} := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [appendLabels]
  · fin_cases j <;> simp [appendLabels]

private theorem appendLabels_injective {n k:ℕ} (I:Finset (Fin n)) (hI:I.card=k)
    {a b:Fin n} (hab:a<b) (ha:a∉I) (hb:b∉I) :
    Function.Injective (appendLabels I hI a b) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨(I.orderEmbOfFin hI).injective,(pair_strictMono hab).injective,?_⟩
  intro i j
  have hm:=I.orderEmbOfFin_mem hI i
  fin_cases j
  · intro h
    change I.orderEmbOfFin hI i=a at h
    exact ha (h ▸ hm)
  · intro h
    change I.orderEmbOfFin hI i=b at h
    exact hb (h ▸ hm)

def endpointSignMod {n k:ℕ} (xs:Fin k→Fin n) (a:Fin n) : ZMod 3 :=
  ((endpointSign xs a:ℤ):ZMod 3)

theorem endpointSignMod_sq {n k:ℕ} (xs:Fin k→Fin n) (a:Fin n) :
    endpointSignMod xs a * endpointSignMod xs a=1 := by
  have h:=Int.units_mul_self (endpointSign xs a)
  simpa only [endpointSignMod,Units.val_mul,Int.cast_mul,Units.val_one,Int.cast_one] using congrArg (fun u:ℤˣ=>((u:ℤ):ZMod 3)) h

/-- Literal relation between the ordered minor and the common-prefix
minor. Only the two endpoint signs can change the determinant. -/
theorem append_pair_det {n k:ℕ} (V:Fin n→Fin (k+2)→ZMod 3)
    (I:Finset (Fin n)) (hI:I.card=k) {a b:Fin n}
    (hab:a<b) (ha:a∉I) (hb:b∉I) :
    Matrix.det (fun i j:Fin (k+2)=>V (appendLabels I hI a b j) i) =
      endpointSignMod (I.orderEmbOfFin hI) a * endpointSignMod (I.orderEmbOfFin hI) b *
        orderedDet V (I∪{a,b}) := by
  let J := I∪{a,b}
  have hJ:J.card=k+2:=append_pair_card I hI hab.ne ha hb
  let f : Fin (k+2)→J := fun i=>⟨appendLabels I hI a b i,appendLabels_mem I hI a b i⟩
  have hf:Function.Injective f := by
    intro i j h
    exact appendLabels_injective I hI hab ha hb (congrArg Subtype.val h)
  let e : Fin (k+2) ≃ J := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simpa using hJ.symm⟩)
  let σ : Equiv.Perm (Fin (k+2)) := e.trans (J.orderIsoOfFin hJ).toEquiv.symm
  have hlabel : ∀j,J.orderEmbOfFin hJ (σ j)=appendLabels I hI a b j := by
    intro j
    change ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).symm (f j))).val=_
    rw [OrderIso.apply_symm_apply]
  have hcmp:∀ i j,σ i<σ j ↔ appendLabels I hI a b i<appendLabels I hI a b j := by
    intro i j
    rw [←hlabel i,←hlabel j]
    exact ((J.orderEmbOfFin hJ).strictMono.lt_iff_lt).symm
  let M : Matrix (Fin (k+2)) (Fin (k+2)) (ZMod 3) :=
    fun i j=>V (J.orderEmbOfFin hJ j) i
  have hmat : (fun i j:Fin (k+2)=>V (appendLabels I hI a b j) i)=M.submatrix id σ := by
    funext i j
    change _ = V (J.orderEmbOfFin hJ (σ j)) i
    rw [hlabel]
  rw [hmat,Matrix.det_permute', append_pair_sign _ (I.orderEmbOfFin hI).strictMono a b hab σ hcmp,
    orderedDet_card V J hJ]
  unfold M endpointSignMod
  push_cast
  rfl

private theorem endpointSignMod_ne_zero {n k:ℕ} (xs:Fin k→Fin n) (a:Fin n) :
    endpointSignMod xs a≠0 := by
  intro h
  have H:=endpointSignMod_sq xs a
  rw [h,zero_mul] at H
  exact zero_ne_one H

/-- Transfer a usual fixed-prefix determinant Plücker relation to
the literal increasing-order maximal-minor coordinates. -/
theorem orderedDet_plucker_from_pair
    (pairRelation : ∀ (k:ℕ) (U:Fin k→Fin (k+2)→ZMod 3)
      (a b c d:Fin (k+2)→ZMod 3),
      (Matrix.det (fun i j:Fin (k+2)=>Fin.append U ![a,b] j i)) *
      (Matrix.det (fun i j:Fin (k+2)=>Fin.append U ![c,d] j i)) -
      (Matrix.det (fun i j:Fin (k+2)=>Fin.append U ![a,c] j i)) *
      (Matrix.det (fun i j:Fin (k+2)=>Fin.append U ![b,d] j i)) +
      (Matrix.det (fun i j:Fin (k+2)=>Fin.append U ![a,d] j i)) *
      (Matrix.det (fun i j:Fin (k+2)=>Fin.append U ![b,c] j i))=0)
    {n r:ℕ} (V:Fin n→Fin r→ZMod 3) : PluckerRankTwo r (orderedDet V) := by
  intro I a b c d hI hab hbc hcd ha hb hc hd
  subst r
  let k := I.card
  let xs : Fin k→Fin n := I.orderEmbOfFin rfl
  let U : Fin k→Fin (k+2)→ZMod 3 := fun i=>V (xs i)
  have h := pairRelation k U (V a) (V b) (V c) (V d)
  have hMat : ∀ x y:Fin n,
      (fun i j:Fin (k+2)=>Fin.append U ![V x,V y] j i) =
      (fun i j:Fin (k+2)=>V (appendLabels I (rfl:I.card=k) x y j) i) := by
    intro x y
    funext i j
    refine Fin.addCases (fun u=>?_) (fun u=>?_) j
    · simp [appendLabels,U,xs]
    · have hL : Fin.append U ![V x,V y] (Fin.natAdd k u) = ![V x,V y] u :=
        Fin.append_right U _ u
      have hR : appendLabels I (rfl:I.card=k) x y (Fin.natAdd k u) = ![x,y] u :=
        Fin.append_right (I.orderEmbOfFin (rfl:I.card=k)) _ u
      rw [hL,hR]
      fin_cases u <;> rfl
  simp_rw [hMat] at h
  rw [append_pair_det V I (rfl:I.card=k) hab ha hb,
    append_pair_det V I (rfl:I.card=k) hcd hc hd,
    append_pair_det V I (rfl:I.card=k) (hab.trans hbc) ha hc,
    append_pair_det V I (rfl:I.card=k) (hbc.trans hcd) hb hd,
    append_pair_det V I (rfl:I.card=k) (hab.trans (hbc.trans hcd)) ha hd,
    append_pair_det V I (rfl:I.card=k) hbc hb hc] at h
  let s : Fin n→ZMod 3 := endpointSignMod xs
  have h' : (s a*s b*s c*s d)*
      (orderedDet V (I∪{a,b})*orderedDet V (I∪{c,d})-
      orderedDet V (I∪{a,c})*orderedDet V (I∪{b,d})+
      orderedDet V (I∪{a,d})*orderedDet V (I∪{b,c}))=0 := by
    change (s a*s b*orderedDet V (I∪{a,b}))*(s c*s d*orderedDet V (I∪{c,d}))-
      (s a*s c*orderedDet V (I∪{a,c}))*(s b*s d*orderedDet V (I∪{b,d}))+
      (s a*s d*orderedDet V (I∪{a,d}))*(s b*s c*orderedDet V (I∪{b,c}))=0 at h
    convert h using 1; ring
  exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (endpointSignMod_ne_zero xs a) (endpointSignMod_ne_zero xs b))
       (endpointSignMod_ne_zero xs c)) (endpointSignMod_ne_zero xs d))

/-- The ordered maximal minors themselves satisfy the rank-two
Grassmann--Plücker relation, with no external premise. -/
theorem orderedDet_plucker {n r:ℕ} (V:Fin n→Fin r→ZMod 3) :
    PluckerRankTwo r (orderedDet V) :=
  orderedDet_plucker_from_pair (fun _ U a b c d=>pair_plucker U a b c d) V

end
#print axioms orderedDet_card
#print axioms append_pair_sign
#print axioms append_pair_det
#print axioms orderedDet_plucker_from_pair
#print axioms orderedDet_plucker
end SignedDaisies
