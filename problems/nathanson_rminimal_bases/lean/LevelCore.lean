module

public import problems.nathanson_rminimal_bases.lean.Tags
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
open scoped BigOperators
open Finset
namespace NathansonRMinimal
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

abbrev TagLabel (α ι : Type*) := Sum α ι

def weightTag (B G : ℕ) (f : ι) : ℤ :=
  tag B G (Fintype.equivFin ι f).val

def levelCenter (ι : Type*) [Fintype ι] (B G : ℕ) : ℤ :=
  tag B G (Fintype.card ι)

def dependentTags (owner : ι→Option α) (a : α) : Finset ι :=
  univ.filter (fun f => owner f = some a)

def labelZ (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) : TagLabel α ι→ℤ
  | Sum.inl a => levelCenter ι B G - (d a:ℤ) -
      ∑ f ∈ dependentTags owner a, weightTag B G f
  | Sum.inr f => levelCenter ι B G + weightTag B G f

def labelValue (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) (x : TagLabel α ι) : ℕ :=
  (labelZ B G owner d x).toNat

def levelCoeff (owner : ι→Option α) (c : TagLabel α ι→ℤ) (f : ι) : ℤ :=
  c (Sum.inr f) - match owner f with
    | none => 0
    | some a => c (Sum.inl a)

omit [DecidableEq ι] in
theorem weightTag_pos (B G : ℕ) (f : ι) : 0 < weightTag B G f := tag_pos _ _ _
omit [DecidableEq ι] in
theorem center_pos (B G : ℕ) : 0 < levelCenter ι B G := tag_pos _ _ _

omit [DecidableEq ι] in
theorem weighted_center_separation (B G : ℕ) (e : ℤ) (c : ι→ℤ) (d : ℤ)
    (he : e.natAbs≤B) (hc : ∀ f,(c f).natAbs≤B) (hd : d.natAbs≤G)
    (H : e * levelCenter ι B G + (∑ f,c f * weightTag B G f) + d = 0) :
    e=0 ∧ (∀ f,c f=0) ∧ d=0 := by
  let c' : Fin (Fintype.card ι+1)→ℤ :=
    Fin.lastCases e (fun i => c ((Fintype.equivFin ι).symm i))
  have hc' : ∀ i,(c' i).natAbs≤B := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [c'] using he
    · simpa [c'] using hc ((Fintype.equivFin ι).symm j)
  have heq : (∑ i,c' i * tag B G i.val)+d=0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [c',Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,Fin.val_last]
    have hsum : (∑ i : Fin (Fintype.card ι), c ((Fintype.equivFin ι).symm i) *
        tag B G i.val) = ∑ f,c f * weightTag B G f := by
      exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun i => by simp [weightTag])
    rw [hsum]
    unfold levelCenter at H
    linarith
  obtain ⟨h0,hd0⟩ := tag_separation B G c' d hc' hd heq
  refine ⟨?_,?_,hd0⟩
  · simpa [c'] using h0 (Fin.last _)
  · intro f
    simpa [c'] using h0 ((Fintype.equivFin ι f).castSucc)

omit [DecidableEq ι] in
theorem weightTag_mul_le_center (B G : ℕ) (f : ι) :
    ((B+1:ℕ):ℤ)*weightTag B G f≤levelCenter ι B G := by
  unfold weightTag levelCenter tag
  have H := pow_le_pow_right₀ (show (1:ℤ)≤((B+1:ℕ):ℤ) by exact_mod_cast (show 1≤B+1 by omega))
    (show (Fintype.equivFin ι f).val+1≤Fintype.card ι by have := (Fintype.equivFin ι f).isLt; omega)
  rw [pow_succ] at H
  calc
    _ = ((G+1:ℕ):ℤ)*(((B+1:ℕ):ℤ)^(Fintype.equivFin ι f).val*((B+1:ℕ):ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

omit [DecidableEq ι] in
theorem four_sum_tags_le_center (B G : ℕ) (hB:4*Fintype.card ι≤B+1) :
    4*(∑ f:ι,weightTag B G f)≤levelCenter ι B G := by
  let s : ℤ := ∑ f:ι,weightTag B G f
  have hs : 0≤s := sum_nonneg (fun _ _ => (weightTag_pos _ _ _).le)
  have H : ((B+1:ℕ):ℤ)*s≤(Fintype.card ι:ℤ)*levelCenter ι B G := by
    change ((B+1:ℕ):ℤ)*(∑ f:ι,weightTag B G f)≤_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ f:ι,levelCenter ι B G := sum_le_sum (fun f _ => weightTag_mul_le_center B G f)
      _ = _ := by simp
  by_cases hm : Fintype.card ι=0
  · let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
    simpa using (center_pos (ι:=ι) B G).le
  · have hmpos : (0:ℤ)<Fintype.card ι := by exact_mod_cast (Nat.pos_of_ne_zero hm)
    have hB' : 4*(Fintype.card ι:ℤ)≤((B+1:ℕ):ℤ) := by exact_mod_cast hB
    have H' := (mul_le_mul_of_nonneg_right hB' hs).trans H
    change 4*s≤_
    apply le_of_mul_le_mul_left _ hmpos
    nlinarith only [H']

omit [Fintype α] [DecidableEq ι] in
theorem labelZ_range (B G M L : ℕ) (owner : ι→Option α) (d : α→ℕ)
    (hB:4*Fintype.card ι≤B+1) (hG: 4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (x : TagLabel α ι) :
    (M:ℤ)<labelZ B G owner d x ∧ (L:ℤ)<labelZ B G owner d x ∧
      labelZ B G owner d x < 2*levelCenter ι B G := by
  have Hcenter : ((G+1:ℕ):ℤ)≤levelCenter ι B G := tag_ge B G _
  have HG : (4:ℤ)*(M+L+1)≤((G+1:ℕ):ℤ) := by exact_mod_cast hG
  have Hsum := four_sum_tags_le_center (ι:=ι) B G hB
  cases x with
  | inl a =>
    have Hs : ∑ f ∈ dependentTags owner a,weightTag B G f ≤ ∑ f:ι,weightTag B G f :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => (weightTag_pos _ _ _).le)
    have Hs0 : 0≤∑ f ∈ dependentTags owner a,weightTag B G f :=
      sum_nonneg (fun f _ => (weightTag_pos _ _ _).le)
    have Hd : (d a:ℤ)≤M := by exact_mod_cast hd a
    have Hd0 : (0:ℤ)≤d a := by positivity
    simp only [labelZ]
    constructor
    · linarith
    constructor <;> linarith
  | inr f =>
    have Hw : weightTag B G f≤∑ f:ι,weightTag B G f :=
      single_le_sum (f:=weightTag B G) (fun f _ => (weightTag_pos _ _ _).le) (mem_univ f)
    have Hwp := weightTag_pos B G f
    simp only [labelZ]
    constructor
    · linarith
    constructor <;> linarith

omit [DecidableEq ι] in
theorem sum_labelZ_expand (B G : ℕ) (owner : ι→Option α) (d : α→ℕ)
    (c : TagLabel α ι→ℤ) :
    (∑ x,c x * labelZ B G owner d x) =
      (∑ x,c x)*levelCenter ι B G +
      (∑ f,levelCoeff owner c f*weightTag B G f) - ∑ a,c (Sum.inl a)*(d a:ℤ) := by
  classical
  have H : (∑ a:α, c (Sum.inl a) * ∑ f ∈ dependentTags owner a,weightTag B G f) =
      ∑ f:ι, (match owner f with | none => 0 | some a => c (Sum.inl a))*weightTag B G f := by
    simp only [dependentTags,Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    cases hf : owner f with
    | none => simp
    | some a =>
      simp only [Option.some.injEq]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
  simp only [Fintype.sum_sum_type,labelZ,levelCoeff,mul_sub,mul_add,sub_mul,add_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [H]
  ring

omit [DecidableEq ι] in
theorem label_relation (B G : ℕ) (owner : ι→Option α) (d : α→ℕ)
    (c : TagLabel α ι→ℤ) (old e : ℤ)
    (he : ((∑ x,c x)-e).natAbs≤B)
    (hc : ∀ f,(levelCoeff owner c f).natAbs≤B)
    (hd : (old-∑ a,c (Sum.inl a)*(d a:ℤ)).natAbs≤G)
    (H : (∑ x,c x*labelZ B G owner d x)+old=e*levelCenter ι B G) :
    (∑ x,c x)=e ∧ (∀ f,levelCoeff owner c f=0) ∧
      old=∑ a,c (Sum.inl a)*(d a:ℤ) := by
  rw [sum_labelZ_expand] at H
  have heq : ((∑ x,c x)-e)*levelCenter ι B G +
      (∑ f,levelCoeff owner c f*weightTag B G f) +
      (old-∑ a,c (Sum.inl a)*(d a:ℤ))=0 := by
    linarith
  obtain ⟨H1,H2,H3⟩ := weighted_center_separation B G _ _ _ he hc hd heq
  exact ⟨by linarith,H2,by linarith⟩

#print axioms label_relation
#print axioms labelZ_range
end
end NathansonRMinimal

