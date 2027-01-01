module
public import problems.kovacs_affine_blocking.lean.Construction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
@[expose] public section
open Finset
namespace AffineBlocking.General
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def subgroupPred (h : ℕ) (x : F) : Prop := x^h = 1

instance (h : ℕ) : DecidablePred (subgroupPred (F:=F) h) := fun x => inferInstanceAs (Decidable (x^h=1))

def selectorPred (h : ℕ) (r : F → ℕ) (x : F) : Prop :=
  r (x^h) < r (-(x^h))

instance (h : ℕ) (r : F → ℕ) : DecidablePred (selectorPred h r) := fun _x => inferInstanceAs (Decidable (_ < _))

omit [Fintype F] [DecidableEq F] in
theorem selectorConditions {h : ℕ} (hh : Odd h)
    (hne : (-1:F) ≠ 1) (r : F → ℕ) (hr : Function.Injective r) :
    Conditions (subgroupPred h) (selectorPred h r) := by
  have hp : h ≠ 0 := by obtain ⟨k,hk⟩ := hh; omega
  have hn {x : F} (hx : subgroupPred h x) : x ≠ 0 := by
    intro he
    simp [subgroupPred,he,hp] at hx
  have hneg (x : F) : (-x)^h = -(x^h) := by rw [← neg_one_mul, mul_pow, hh.neg_one_pow, neg_one_mul]
  constructor
  · exact hn
  · intro x hx he
    subst x
    simp [selectorPred,hp] at hx
  · intro x y hx hy
    unfold subgroupPred at *
    rw [div_pow,hx,hy,div_one]
  · intro x y hx hy
    unfold subgroupPred at *
    rw [mul_pow,hx,hy,mul_one]
  · intro x y hx hy
    unfold selectorPred at hx ⊢
    unfold subgroupPred at hy
    simpa [mul_pow,hy] using hx
  · intro x y hx hy
    unfold selectorPred at hx ⊢
    unfold subgroupPred at hy
    simpa [div_pow,hy] using hx
  · intro x hx hbad
    unfold selectorPred at *
    rw [hneg,neg_neg]
    apply lt_of_le_of_ne (Nat.le_of_not_gt hbad)
    intro he
    have he' : -(x^h)=x^h := hr he
    have hp' : x^h ≠ 0 := pow_ne_zero _ hx
    apply hne
    exact mul_right_cancel₀ hp' (by simpa using he')

omit [Fintype F] [DecidableEq F] in
theorem selector_disjoint {h : ℕ} (hh : Odd h) (r : F → ℕ) {x : F}
    (hx : selectorPred h r x) : ¬selectorPred h r (-x) := by
  unfold selectorPred at *
  have hneg : (-x)^h = -(x^h) := by rw [← neg_one_mul, mul_pow, hh.neg_one_pow, neg_one_mul]
  rw [hneg, neg_neg]
  exact Nat.not_lt_of_ge hx.le

theorem selector_count {h : ℕ} (hh : Odd h) (hne : (-1:F) ≠ 1)
    (r : F → ℕ) (hr : Function.Injective r) :
    2 * (univ.filter (selectorPred h r)).card = Fintype.card F - 1 := by
  let C := selectorConditions hh hne r hr
  let S : Finset F := univ.erase 0
  have he : S.filter (selectorPred h r) = univ.filter (selectorPred h r) := by
    ext x
    simp only [S, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨And.right, fun hx => ⟨C.an hx,hx⟩⟩
  have hb : (S.filter (selectorPred h r)).card = (S.filter fun x => ¬selectorPred h r x).card := by
    refine card_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter,S,mem_erase,mem_univ,and_true] at hx ⊢
      exact ⟨neg_ne_zero.mpr hx.1,selector_disjoint hh r hx.2⟩
    · intro x hx
      simp only [mem_filter,S,mem_erase,mem_univ,and_true] at hx ⊢
      exact ⟨neg_ne_zero.mpr hx.1,C.aneg hx.1 hx.2⟩
    · simp
    · simp
  have hsum := card_filter_add_card_filter_not (s := S) (selectorPred h r)
  have hS : S.card = Fintype.card F - 1 := by simp [S]
  rw [← he]
  omega

theorem subgroup_count {h : ℕ} (hp : 0 < h) (hd : h ∣ Fintype.card F - 1) :
    (univ.filter (subgroupPred (F:=F) h)).card = h := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have horder : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hprim : IsPrimitiveRoot g (Fintype.card F - 1) :=
    horder ▸ IsPrimitiveRoot.orderOf g
  obtain ⟨k,hk⟩ := hd
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hprim' := hprim.pow hpos (hk.trans (mul_comm _ _))
  have hprimF := IsPrimitiveRoot.coe_units_iff.mpr hprim'
  have he : univ.filter (subgroupPred (F:=F) h) = Polynomial.nthRootsFinset h (1:F) := by
    ext x
    simp [subgroupPred, Polynomial.mem_nthRootsFinset hp]
  rw [he]
  exact hprimF.card_nthRootsFinset

end AffineBlocking.General
