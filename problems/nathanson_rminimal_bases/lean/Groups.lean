module

public import problems.nathanson_rminimal_bases.lean.LevelCore

@[expose] public section
open Finset
open scoped BigOperators
namespace NathansonRMinimal
noncomputable section
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
def labelVector (owner : ι→Option α) (x : TagLabel α ι) (f : ι) : ℤ :=
  match x with
  | Sum.inl a => if owner f=some a then -1 else 0
  | Sum.inr g => if f=g then 1 else 0
def labelOffset (d : α→ℕ) (x : TagLabel α ι) : ℤ :=
  match x with
  | Sum.inl a => - (d a:ℤ)
  | Sum.inr _ => 0
omit [Fintype α] [Fintype ι] in
theorem labelVector_bound (owner : ι→Option α) (x : TagLabel α ι) (f : ι) :
    (labelVector owner x f).natAbs≤1 := by
  cases x <;> simp only [labelVector] <;> split <;> norm_num
omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem labelOffset_bound (d : α→ℕ) (M:ℕ) (hd : ∀a,d a≤M) (x : TagLabel α ι) :
    (labelOffset d x).natAbs≤M := by
  cases x with
  | inl a => simpa [labelOffset] using hd a
  | inr f => simp [labelOffset]
omit [Fintype α] in
theorem labelZ_vector (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) (x : TagLabel α ι) :
    labelZ B G owner d x =
      levelCenter ι B G + ∑ f,labelVector owner x f * weightTag B G f + labelOffset d x := by
  classical
  cases x with
  | inl a =>
    simp only [labelZ,labelOffset,labelVector,dependentTags]
    have H : (∑ f:ι, (if owner f = some a then (-1:ℤ) else 0) * weightTag B G f) =
      -(∑ f ∈ Finset.univ.filter (fun f => owner f = some a),weightTag B G f) := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf:owner f=some a <;> simp [hf]
    rw [H]
    ring
  | inr f => simp [labelZ,labelOffset,labelVector]
omit [Fintype α] [Fintype ι] in
theorem labelVector_injective (owner : ι→Option α) (hown : ∀a,∃f,owner f=some a) :
    Function.Injective (labelVector owner) := by
  intro x y he
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      by_contra! hne
      have hab : a≠b := by intro h; exact hne (congrArg Sum.inl h)
      obtain ⟨f,hf⟩ := hown a
      have H := congrFun he f
      simp [labelVector,hf,hab] at H
    | inr g =>
      obtain ⟨f,hf⟩ := hown a
      have H := congrFun he f
      by_cases hfg:f=g
      · subst f; simp [labelVector,hf] at H
      · simp [labelVector,hf,hfg] at H
  | inr f =>
    cases y with
    | inl a =>
      obtain ⟨g,hg⟩ := hown a
      have H := congrFun he g
      by_cases hgf:g=f
      · subst g; simp [labelVector,hg] at H
      · simp [labelVector,hg,hgf] at H
    | inr g =>
      by_contra! hne
      have hfg : f≠g := by intro h; exact hne (congrArg Sum.inr h)
      have H := congrFun he f
      simp [labelVector,hfg] at H
omit [Fintype α] in
theorem labelZ_injective (B G M : ℕ) (owner : ι→Option α) (d : α→ℕ)
    (hB:2≤B) (hG:2*M≤G) (hd:∀a,d a≤M) (hown : ∀a,∃f,owner f=some a) :
    Function.Injective (labelZ B G owner d) := by
  intro x y hxy
  have Hx := labelZ_vector B G owner d x
  have Hy := labelZ_vector B G owner d y
  let c : ι→ℤ := fun f => labelVector owner x f-labelVector owner y f
  have hc : ∀ f,(c f).natAbs≤B := by
    intro f
    have H := Int.natAbs_sub_le (labelVector owner x f) (labelVector owner y f)
    have Hx := labelVector_bound owner x f
    have Hy := labelVector_bound owner y f
    dsimp [c]; omega
  have hconst : (labelOffset d x-labelOffset d y).natAbs≤G := by
    have H := Int.natAbs_sub_le (labelOffset d x) (labelOffset d y)
    have Hx := labelOffset_bound d M hd x
    have Hy := labelOffset_bound d M hd y
    omega
  have hsum : (∑ f,c f*weightTag B G f) =
      (∑ f,labelVector owner x f*weightTag B G f) -
      (∑ f,labelVector owner y f*weightTag B G f) := by
    simp [c,sub_mul,Finset.sum_sub_distrib]
  have hzero : (0:ℤ)*levelCenter ι B G + (∑ f,c f*weightTag B G f) +
      (labelOffset d x-labelOffset d y)=0 := by
    rw [hsum]; linarith
  obtain ⟨_,H,_⟩ := weighted_center_separation B G 0 c _ (by simp) hc hconst hzero
  apply labelVector_injective owner hown
  funext f
  have hh := H f
  dsimp [c] at hh
  omega
omit [Fintype α] in
theorem labelValue_injective (B G M L : ℕ) (owner : ι→Option α) (d : α→ℕ)
    (hB:2≤B) (hG:2*M≤G) (hB3:4*Fintype.card ι≤B+1)
    (hG2:4*(M+L+1)≤G+1) (hd:∀a,d a≤M) (hown : ∀a,∃f,owner f=some a) :
    Function.Injective (labelValue B G owner d) := by
  intro x y hxy
  apply labelZ_injective B G M owner d hB hG hd hown
  have hx := (labelZ_range B G M L owner d hB3 hG2 hd x).1
  have hy := (labelZ_range B G M L owner d hB3 hG2 hd y).1
  have hxc : (labelValue B G owner d x:ℤ)=labelZ B G owner d x :=
    Int.toNat_of_nonneg (by linarith)
  have hyc : (labelValue B G owner d y:ℤ)=labelZ B G owner d y :=
    Int.toNat_of_nonneg (by linarith)
  rw [← hxc,← hyc,hxy]

def groupLabels (owner : ι→Option α) (a : α) : Finset (TagLabel α ι) :=
  insert (Sum.inl a) ((dependentTags owner a).image Sum.inr)
omit [Fintype α] in
theorem groupLabels_card (owner : ι→Option α) (a : α) :
    (groupLabels owner a).card=(dependentTags owner a).card+1 := by
  unfold groupLabels
  rw [Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ Sum.inr_injective]
omit [Fintype α] in
theorem groupLabels_sum (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) (a : α) :
    (∑ x∈groupLabels owner a,labelZ B G owner d x) =
      ((groupLabels owner a).card:ℤ)*levelCenter ι B G-(d a:ℤ) := by
  unfold groupLabels
  rw [Finset.sum_insert (by simp),Finset.sum_image (fun _ _ _ _ h=>Sum.inr_injective h),
      Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ Sum.inr_injective]
  simp only [labelZ,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring
omit [Fintype α] in
theorem independentLabels_sum (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) (S : Finset ι) :
    (∑ x∈S.image Sum.inr,labelZ B G owner d x) =
      (S.card:ℤ)*levelCenter ι B G+∑f∈S,weightTag B G f := by
  rw [Finset.sum_image (fun _ _ _ _ h=>Sum.inr_injective h)]
  simp [labelZ,Finset.sum_add_distrib]
end
end NathansonRMinimal

