module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Card

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {K α : Type*} [Field K] [Fintype K] [Fintype α]

def rowSupp (v : α → K) : Finset α := by
  classical
  exact univ.filter (fun a => v a ≠ 0)

@[simp] theorem mem_rowSupp (v : α → K) (a : α) : a∈rowSupp v ↔ v a≠0 := by
  classical
  simp [rowSupp]

theorem disjoint_rows_independent (F : Finset (α → K))
    (hne : ∀ v∈F, (rowSupp v).Nonempty)
    (hd : ∀ v∈F, ∀ w∈F, v≠w → Disjoint (rowSupp v) (rowSupp w)) :
    LinearIndepOn K id (F : Set (α → K)) := by
  classical
  change LinearIndependent K (fun v : (F : Set (α→K)) => (v : α→K))
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  obtain ⟨a,ha⟩ := hne v v.property
  have ha' := (mem_rowSupp _ _).mp ha
  have H := congrFun hc a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
  rw [sum_eq_single v] at H
  · exact (mul_eq_zero.mp H).resolve_right ha'
  · intro w _ hw
    have hne' : (v : α→K) ≠ w := fun he => hw (Subtype.ext he.symm)
    have hwzero : (w : α→K) a=0 := by
      by_contra hn
      exact (Finset.disjoint_left.mp (hd v v.property w w.property hne') ha)
        ((mem_rowSupp _ _).mpr hn)
    rw [hwzero,mul_zero]
  · simp

theorem span_zero_coord {S : Set (α→K)} {a : α}
    (hS : ∀ v∈S,v a=0) {w : α→K}
    (hw : w∈Submodule.span K S) : w a=0 := by
  induction hw using Submodule.span_induction with
  | mem v hv => exact hS v hv
  | zero => rfl
  | add v w _ _ hv hw => simp [hv,hw]
  | smul c v _ hv => simp [hv]

theorem span_isolated_row {S : Set (α→K)} {v : α→K}
    (hiso : ∀ w∈S, w≠v → ∀ a∈rowSupp v,w a=0)
    {w : α→K} (hw : w∈Submodule.span K S) :
    ∃ c : K, ∀ a∈rowSupp v,w a=c*v a := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    by_cases h : w=v
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by intro a ha; simp [hiso w hw h a ha]⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx,hcx⟩ := hx
    obtain ⟨cy,hcy⟩ := hy
    exact ⟨cx+cy,by intro a ha; simp [hcx a ha,hcy a ha,add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨cx,hcx⟩ := hx
    exact ⟨c*cx,by intro a ha; simp [hcx a ha,mul_assoc]⟩

/-- A spanning collection of rows of equal support size that contains an
isolated row cannot express a nonproportional row of the same support size
touching its support. -/
theorem touched_row_not_isolated (S : Set (α→K)) (v w : α→K)
    (hv : (rowSupp v).card=(rowSupp w).card)
    (hw : w∈Submodule.span K S)
    (htouch : ∃ a,v a≠0 ∧ w a≠0)
    (hnprop : ∀ c : K,w≠c • v) :
    ∃ a∈rowSupp v, ∃ z∈S, z≠v ∧ z a≠0 := by
  classical
  by_contra H
  push Not at H
  obtain ⟨c,hc⟩ := span_isolated_row (S:=S) (v:=v) (by
    intro z hz hne a ha
    exact H a ha z hz hne) hw
  obtain ⟨a,hva,hwa⟩ := htouch
  have hca := hc a ((mem_rowSupp v a).mpr hva)
  have hc' : c≠0 := by intro h; simp [h] at hca; exact hwa hca
  have hsub : rowSupp v ⊆ rowSupp w := by
    intro b hb
    rw [mem_rowSupp,hc b hb]
    exact mul_ne_zero hc' ((mem_rowSupp v b).mp hb)
  have heq : rowSupp v=rowSupp w := eq_of_subset_of_card_le hsub (by omega)
  apply hnprop c
  ext b
  by_cases hb : b∈rowSupp v
  · exact hc b hb
  · have hbw : b∉rowSupp w := heq ▸ hb
    have hvz : v b=0 := by simpa using hb
    have hwz : w b=0 := by simpa using hbw
    simp [hvz,hwz]

/-- Incidence rank bound for h-uniform rows. F is a matching of disjoint rows.
Every one is touched by a nonproportional row; all coordinates are covered. -/
theorem rank_deficit (h : ℕ) (S F : Finset (α→K))
    (hpos : 0<h) (hFS : F⊆S)
    (hsize : ∀ v∈S,(rowSupp v).card=h)
    (hd : ∀ v∈F, ∀ w∈F,v≠w → Disjoint (rowSupp v) (rowSupp w))
    (hcover : ∀ a : α,∃ v∈S,v a≠0)
    (hwit : ∀ v∈F,∃ w∈S,(∃ a,v a≠0 ∧ w a≠0) ∧ (∀ c : K,w≠c•v)) :
    Fintype.card α+F.card ≤ h*Module.finrank K (Submodule.span K (S : Set (α→K))) := by
  classical
  have hne : ∀ v∈F, (rowSupp v).Nonempty := by
    intro v hv
    exact card_pos.mp ((hsize v (hFS hv)) ▸ hpos)
  have hli := disjoint_rows_independent F hne hd
  have hsub : (F:Set (α→K)) ⊆ S := hFS
  let B := hli.extend hsub
  have hBS : B ⊆ (S:Set (α→K)) := hli.extend_subset hsub
  have hFB : (F:Set (α→K)) ⊆ B := hli.subset_extend hsub
  have hSpan : Submodule.span K B = Submodule.span K (S : Set (α→K)) :=
    hli.span_extend_eq_span hsub
  have hSp : ∀ w∈S, w∈Submodule.span K B := by
    intro w hw
    rw [hSpan]
    exact Submodule.subset_span hw
  letI : Fintype B := Fintype.ofFinite B
  have hRank : Module.finrank K (Submodule.span K (S : Set (α→K))) =
      Fintype.card B := by
    rw [←hSpan,finrank_span_set_eq_ncard (hli.linearIndepOn_extend hsub)]
    change B.ncard = Fintype.card B
    simp
  have hBcover : ∀ a : α,∃ v : B,(v:α→K) a≠0 := by
    intro a
    by_contra H
    push Not at H
    obtain ⟨w,hw,hwa⟩ := hcover a
    exact hwa (span_zero_coord (fun v hv => H ⟨v,hv⟩) (hSp w hw))
  choose first hfirst using hBcover
  have hBtouch : ∀ v : (F:Set (α→K)),∃ a : α, a∈rowSupp (v:α→K) ∧
      ∃ z : B,(z:α→K)≠v ∧ (z:α→K) a≠0 := by
    intro v
    obtain ⟨w,hw,hT,hN⟩ := hwit v v.property
    obtain ⟨a,ha,z,hz,hzv,hza⟩ := touched_row_not_isolated B v w
      ((hsize v (hFS v.property)).trans (hsize w hw).symm) (hSp w hw) hT hN
    exact ⟨a,ha,⟨z,hz⟩,hzv,hza⟩
  choose a ha using hBtouch
  have hSecond : ∀ v : (F:Set (α→K)),∃ z : B,z≠first (a v) ∧ (z:α→K) (a v)≠0 := by
    intro v
    obtain ⟨hv,z,hzv,hza⟩ := ha v
    let vb : B := ⟨v,hFB v.property⟩
    by_cases he : vb=first (a v)
    · exact ⟨z,fun hz => hzv (congrArg Subtype.val (hz.trans he.symm)),hza⟩
    · exact ⟨vb,he,(mem_rowSupp _ _).mp hv⟩
  choose second hsecond using hSecond
  let Inc := Σ v : B, ↥(rowSupp (v:α→K))
  let encode : α ⊕ (F:Set (α→K)) → Inc := Sum.elim
    (fun x => ⟨first x,⟨x,(mem_rowSupp _ _).mpr (hfirst x)⟩⟩)
    (fun v => ⟨second v,⟨a v,(mem_rowSupp _ _).mpr (hsecond v).2⟩⟩)
  have hcoord (i : α ⊕ (F:Set (α→K))) :
      ((encode i).2 : α) = Sum.elim id a i := by cases i <;> rfl
  have hinj : Injective encode := by
    intro x y he
    have hc := congrArg (fun z : Inc => (z.2:α)) he
    have hb := congrArg (fun z : Inc => z.1) he
    rw [hcoord,hcoord] at hc
    cases x with
    | inl x =>
      cases y with
      | inl y => congr
      | inr y =>
        change x=a y at hc
        change first x=second y at hb
        subst x
        exact ((hsecond y).1 hb.symm).elim
    | inr x =>
      cases y with
      | inl y =>
        change a x=y at hc
        change second x=first y at hb
        subst y
        exact ((hsecond x).1 hb).elim
      | inr y =>
        change a x=a y at hc
        have hxy : x=y := by
          by_contra hn
          have hd' := hd x x.property y y.property (fun e => hn (Subtype.ext e))
          exact (Finset.disjoint_left.mp hd' (ha x).1) (hc.symm ▸ (ha y).1)
        rw [hxy]
  have H := Fintype.card_le_of_injective encode hinj
  have hInc : Fintype.card Inc = h*Fintype.card B := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    simp_rw [fun v : B => hsize v (hBS v.property)]
    simp [Nat.mul_comm]
  rw [hInc,Fintype.card_sum] at H
  rw [hRank]
  simpa using H

#print axioms rank_deficit
end
end NathansonComparison
