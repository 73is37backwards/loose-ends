module

public import problems.oriented_double_weight_saturation.lean.parent_sufficiency

/-! Carousel tournaments supply prime parents of every admissible odd order. -/

@[expose] public section

namespace OrientedBlowup

/-- The carousel on 2k+1 cyclically ordered vertices, with forward range k. -/
def carouselArc (k : ℕ) (x y : Fin (2*k+1)) : Prop :=
  (x.val < y.val ∧ y.val ≤ x.val+k) ∨ (y.val < x.val ∧ y.val+k < x.val)

theorem carouselArc_tournament (k : ℕ) : Tournament (carouselArc k) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    unfold carouselArc
    omega
  · intro x y
    unfold carouselArc
    omega
  · intro x y he
    have H : x.val ≠ y.val := fun e => he (Fin.ext e)
    unfold carouselArc
    omega

def carouselRotate (k : ℕ) (d x : Fin (2*k+1)) : Fin (2*k+1) :=
  if hx : x.val+d.val < 2*k+1 then ⟨x.val+d.val,hx⟩ else
    ⟨x.val+d.val-(2*k+1),by have := x.isLt; have := d.isLt; omega⟩

theorem carouselRotate_preserves (k : ℕ) (d x y : Fin (2*k+1)) :
    carouselArc k (carouselRotate k d x) (carouselRotate k d y) ↔ carouselArc k x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hd := d.isLt
  unfold carouselRotate carouselArc
  split <;> split <;> dsimp <;> omega

theorem carouselRotate_injective (k : ℕ) (d : Fin (2*k+1)) :
    Function.Injective (carouselRotate k d) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have hd := d.isLt
  apply Fin.ext
  have e := congrArg Fin.val h
  unfold carouselRotate at e
  split at e <;> split at e <;> dsimp at e <;> omega

noncomputable def carouselRotateEquiv (k : ℕ) (d : Fin (2*k+1)) :
    Fin (2*k+1) ≃ Fin (2*k+1) :=
  Equiv.ofBijective _ ⟨carouselRotate_injective k d,
    Finite.surjective_of_injective (carouselRotate_injective k d)⟩

theorem carouselRotateEquiv_preserves (k : ℕ) (d x y : Fin (2*k+1)) :
    carouselArc k (carouselRotateEquiv k d x) (carouselRotateEquiv k d y) ↔
      carouselArc k x y :=
  carouselRotate_preserves k d x y

theorem carouselRotate_match {k : ℕ} (a b : Fin (2*k+1)) :
    ∃ d, carouselRotateEquiv k d a = b := by
  have ha := a.isLt
  have hb := b.isLt
  let d : Fin (2*k+1) := ⟨if a.val ≤ b.val then b.val-a.val else b.val+(2*k+1)-a.val,
    by split <;> omega⟩
  refine ⟨d,Fin.ext ?_⟩
  change (carouselRotate k d a).val = b.val
  unfold carouselRotate
  dsimp [d]
  split <;> split at * <;> dsimp at * <;> omega

private theorem carousel_module_from_zero (k : ℕ) (M : Set (Fin (2*k+1)))
    (hm : IsModule (carouselArc k) M) (zero : 0 ∉ M) : M.Subsingleton := by
  have zeroVal : (0 : Fin (2*k+1)).val = 0 := Fin.val_zero _
  have compare (x y : Fin (2*k+1)) (hx : x ∈ M) (hy : y ∈ M) (lt : x.val < y.val) :
      False := by
    have xp : x.val ≠ 0 := fun e => zero ((show x = 0 from Fin.ext (e.trans zeroVal.symm)) ▸ hx)
    have yp : y.val ≠ 0 := fun e => zero ((show y = 0 from Fin.ext (e.trans zeroVal.symm)) ▸ hy)
    have lim := hm 0 zero x hx y hy
    unfold carouselArc at lim
    rw [zeroVal] at lim
    have xs := x.isLt
    have ys := y.isLt
    by_cases small : x.val ≤ k
    · have sml (z : Fin (2*k+1)) (hz : z ∈ M) : z.val ≤ k := by
        have e := hm 0 zero x hx z hz
        unfold carouselArc at e
        rw [zeroVal] at e
        omega
      have sy := sml y hy
      let z : Fin (2*k+1) := ⟨x.val+k+1,by omega⟩
      have val : z.val = x.val+k+1 := rfl
      have zn : z ∉ M := fun hz => by have := sml z hz; omega
      have e := hm z zn x hx y hy
      unfold carouselArc at e
      rw [val] at e
      omega
    · have big (z : Fin (2*k+1)) (hz : z ∈ M) : k < z.val := by
        have e := hm 0 zero x hx z hz
        have zp : z.val ≠ 0 := fun q =>
          zero ((show z = 0 from Fin.ext (q.trans zeroVal.symm)) ▸ hz)
        unfold carouselArc at e
        rw [zeroVal] at e
        omega
      let z : Fin (2*k+1) := ⟨y.val-(k+1),by omega⟩
      have val : z.val = y.val-(k+1) := rfl
      have zn : z ∉ M := fun hz => by have := big z hz; omega
      have e := hm z zn x hx y hy
      unfold carouselArc at e
      rw [val] at e
      omega
  intro x hx y hy
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with lt|lt
  · exact compare x y hx hy lt
  · exact compare y x hy hx lt

/-- Elementary primality: rotate any outside vertex to 0, and a pair
inside either neighbourhood has a distinguisher in the other one. -/
theorem carouselArc_prime (k : ℕ) : IsPrime (carouselArc k) := by
  classical
  intro M hm
  by_cases hu : M = Set.univ
  · exact Or.inr hu
  · left
    have nonempty : ∃ v, v ∉ M := by
      by_contra! h
      exact hu (Set.eq_univ_of_forall h)
    obtain ⟨v,hv⟩ := nonempty
    obtain ⟨d,hd⟩ := carouselRotate_match v 0
    let e := carouselRotateEquiv k d
    let N := e '' M
    have not0 : (0 : Fin (2*k+1)) ∉ N := by
      rintro ⟨a,ha,eq⟩
      exact hv (e.injective (eq.trans hd.symm) ▸ ha)
    have arc := carouselRotateEquiv_preserves k d
    have mm : IsModule (carouselArc k) N := by
      rintro z hz _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have hp : e.symm z ∉ M := fun he => hz ⟨e.symm z,he,e.apply_symm_apply z⟩
      obtain ⟨w,rfl⟩ := e.surjective z
      have hwp : w ∉ M := by simpa using hp
      exact (arc w x).trans ((hm w hwp x hx y hy).trans (arc w y).symm)
    intro x hx y hy
    exact e.injective (carousel_module_from_zero k N mm not0 ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)

end OrientedBlowup

namespace OrientedBlowup

def carouselMiddle (k : ℕ) : Fin (2*k+1) := ⟨k,by omega⟩

private theorem carousel_nonzero_value {k : ℕ} (x : {z : Fin (2*(k+1)+1) // z ≠ 0}) :
    0 < x.val.val := by
  by_contra hn
  exact x.property (Fin.ext (by rw [Fin.val_zero]; omega))

/-- Collapse the adjacent twin pair k+1,k+2 after deletion of 0. -/
def carouselCollapseZero (k : ℕ) (x : {z : Fin (2*(k+1)+1) // z ≠ 0}) : Fin (2*k+1) :=
  ⟨if x.val.val ≤ k+1 then x.val.val-1 else x.val.val-2, by
    have := x.val.isLt
    split <;> omega⟩

private theorem carouselCollapseZero_val (k : ℕ) (x : {z : Fin (2*(k+1)+1) // z ≠ 0}) :
    (carouselCollapseZero k x).val =
      if x.val.val ≤ k+1 then x.val.val-1 else x.val.val-2 := rfl

theorem carouselCollapseZero_arc (k : ℕ)
    (x y : {z : Fin (2*(k+1)+1) // z ≠ 0})
    (ne : carouselCollapseZero k x ≠ carouselCollapseZero k y) :
    carouselArc (k+1) x.val y.val ↔
      carouselArc k (carouselCollapseZero k x) (carouselCollapseZero k y) := by
  have xl := x.val.isLt
  have yl := y.val.isLt
  have xp := carousel_nonzero_value x
  have yp := carousel_nonzero_value y
  have hn : (carouselCollapseZero k x).val ≠ (carouselCollapseZero k y).val :=
    fun e => ne (Fin.ext e)
  rw [carouselCollapseZero_val,carouselCollapseZero_val] at hn
  unfold carouselArc
  rw [carouselCollapseZero_val,carouselCollapseZero_val]
  by_cases hx : x.val.val ≤ k+1 <;> by_cases hy : y.val.val ≤ k+1 <;>
    simp only [hx,hy,ite_true,ite_false] at hn ⊢ <;> omega

private def carouselCardLo (k : ℕ) (i : Fin (2*k+1)) :
    {z : Fin (2*(k+1)+1) // z ≠ 0} :=
  ⟨⟨i.val+1,by have := i.isLt; omega⟩,fun e => by
    have h := congrArg Fin.val e
    dsimp at h
    omega⟩

private def carouselCardHi (k : ℕ) (i : Fin (2*k+1)) :
    {z : Fin (2*(k+1)+1) // z ≠ 0} :=
  ⟨⟨i.val+2,by have := i.isLt; omega⟩,fun e => by
    have h := congrArg Fin.val e
    dsimp at h
    omega⟩

theorem carouselCollapseZero_size (k : ℕ) (i : Fin (2*k+1)) :
    ((Finset.univ : Finset {z : Fin (2*(k+1)+1) // z ≠ 0}).filter
      (fun z => carouselCollapseZero k z = i)).card = if i = carouselMiddle k then 2 else 1 := by
  classical
  let F : Finset {z : Fin (2*(k+1)+1) // z ≠ 0} :=
    Finset.univ.filter (fun z => carouselCollapseZero k z = i)
  let a := carouselCardLo k i
  let b := carouselCardHi k i
  have av : a.val.val = i.val+1 := rfl
  have bv : b.val.val = i.val+2 := rfl
  have ab : a ≠ b := fun e => by
    have H := congrArg (fun x : {z : Fin (2*(k+1)+1) // z ≠ 0} => x.val.val) e
    change a.val.val = b.val.val at H
    omega
  have mid : i = carouselMiddle k ↔ i.val = k :=
    ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  have mem (x : {z : Fin (2*(k+1)+1) // z ≠ 0}) :
      x ∈ F ↔ (if x.val.val ≤ k+1 then x.val.val-1 else x.val.val-2) = i.val := by
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  have eq (x y : {z : Fin (2*(k+1)+1) // z ≠ 0}) :
      x = y ↔ x.val.val = y.val.val :=
    ⟨fun h => congrArg (fun p => p.val.val) h,fun h => Subtype.ext (Fin.ext h)⟩
  change F.card = _
  rw [if_congr mid rfl rfl]
  rcases lt_trichotomy i.val k with lt|same|gt
  · have H : F = {a} := by
      ext x
      rw [mem,Finset.mem_singleton,eq,av]
      have := carousel_nonzero_value x
      split <;> omega
    rw [H]
    simp [show i.val ≠ k by omega]
  · have H : F = {a,b} := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rw [mem,eq x a,eq x b,av,bv]
      have := carousel_nonzero_value x
      split <;> omega
    rw [H]
    simp [same,ab]
  · have H : F = {b} := by
      ext x
      rw [mem,Finset.mem_singleton,eq,bv]
      have := carousel_nonzero_value x
      split <;> omega
    rw [H]
    simp [show i.val ≠ k by omega]

end OrientedBlowup

namespace OrientedBlowup

/-- Domain and label changes preserve the specified fibre cardinalities. -/
private theorem carousel_fibre_congr {V W I L : Type*} [Fintype V] [Fintype W]
    [DecidableEq I] [DecidableEq L] (e : V ≃ W) (p : I ≃ L) (f : W → I) (i : L) :
    ((Finset.univ : Finset V).filter (fun x => p (f (e x)) = i)).card =
    ((Finset.univ : Finset W).filter (fun y => f y = p.symm i)).card := by
  classical
  let S := (Finset.univ : Finset V).filter (fun x => p (f (e x)) = i)
  let T := (Finset.univ : Finset W).filter (fun y => f y = p.symm i)
  have st : S.map e.toEmbedding = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      have hh := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.injective
        (hh.trans (p.apply_symm_apply i).symm)⟩
    · intro hy
      have hh := (Finset.mem_filter.mp hy).2
      refine Finset.mem_map.mpr ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        e.apply_symm_apply y⟩
      rw [e.apply_symm_apply,hh,p.apply_symm_apply]
  change S.card = T.card
  rw [← st,Finset.card_map]

/-- Every deletion of the larger carousel gives the prescribed doubled card
of the smaller carousel, for every distinguished vertex h. -/
theorem carousel_doubled_cards (k : ℕ) (h : Fin (2*k+1)) :
    DoubledCard (carouselArc (k+1)) (carouselArc k) h := by
  intro v
  obtain ⟨d,hd⟩ := carouselRotate_match v 0
  obtain ⟨g,hg⟩ := carouselRotate_match (carouselMiddle k) h
  let ed := carouselRotateEquiv (k+1) d
  let eg := carouselRotateEquiv k g
  let e : {z : Fin (2*(k+1)+1) // z ≠ v} ≃ {z : Fin (2*(k+1)+1) // z ≠ 0} :=
    ed.subtypeEquiv (fun z => show z ≠ v ↔ ed z ≠ 0 from
      ⟨fun hn ep => hn (ed.injective (ep.trans hd.symm)),fun hn eq => hn (eq.symm ▸ hd)⟩)
  let f := fun x => eg (carouselCollapseZero k (e x))
  refine ⟨f,?_,?_⟩
  · intro i
    change ((Finset.univ : Finset {z : Fin (2*(k+1)+1) // z ≠ v}).filter
      (fun x => eg (carouselCollapseZero k (e x)) = i)).card = _
    rw [carousel_fibre_congr,carouselCollapseZero_size]
    have heq : eg.symm i = carouselMiddle k ↔ i = h := by
      rw [← eg.apply_eq_iff_eq,eg.apply_symm_apply]
      rw [show eg (carouselMiddle k) = h from hg]
    simp [heq]
  · intro x y ne
    have ep : carouselCollapseZero k (e x) ≠ carouselCollapseZero k (e y) :=
      fun h' => ne (congrArg eg h')
    have ad : carouselArc (k+1) (e x).val (e y).val ↔ carouselArc (k+1) x.val y.val :=
      carouselRotateEquiv_preserves (k+1) d x.val y.val
    exact ad.symm.trans ((carouselCollapseZero_arc k _ _ ep).trans
      (carouselRotateEquiv_preserves k g _ _).symm)

/-- Explicit optimal-cost candidate for every carousel base, all labelled
distinguished vertices and all orders large enough to hold the parent core. -/
theorem oneDouble_carousel_witness (k : ℕ) (hk : 0 < k) (h : Fin (2*k+1))
    {u n : ℕ} (hu : 0 < u) (hn : (2*k+3)*u ≤ n) :
    ∃ B : Fin n → Fin n → Prop, Oriented B ∧
      GeneralWeightedLiteralSat B (carouselArc k) (oneDoubleWeight h u) ∧
      (arcs B).card = (2*k+3).choose 2 * u^2 := by
  have equ : Fintype.card (Fin (2*k+1))+2 = 2*k+3 := by simp
  have ord : Fintype.card (Fin (2*(k+1)+1)) = Fintype.card (Fin (2*k+1))+2 := by
    rw [equ,Fintype.card_fin]
    omega
  have q : 2 ≤ Fintype.card (Fin (2*k+1)) := by rw [Fintype.card_fin]; omega
  rw [← equ] at hn ⊢
  exact oneDouble_prime_parent_witness (carouselArc_tournament (k+1)) (carouselArc_prime (k+1))
    (carouselArc_tournament k).2 q hu ord (carousel_doubled_cards k h) hn

end OrientedBlowup
