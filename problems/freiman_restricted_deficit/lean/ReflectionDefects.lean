module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic

@[expose] public section


open Finset
open scoped BigOperators

namespace FreimanRestricted

def shift (A : Finset ℤ) (h : ℤ) : Finset ℤ := A.image (· + h)
def reflect (A : Finset ℤ) (s : ℤ) : Finset ℤ := A.image (s - ·)
def defect (A B : Finset ℤ) : ℕ := (A \ B).card

@[simp] theorem card_shift (A : Finset ℤ) (h : ℤ) : (shift A h).card = A.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  dsimp at hab
  omega

@[simp] theorem card_reflect (A : Finset ℤ) (s : ℤ) : (reflect A s).card = A.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  dsimp at hab
  omega

@[simp] theorem mem_shift {A : Finset ℤ} {h x : ℤ} : x ∈ shift A h ↔ x-h ∈ A := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-h,hx,by omega⟩

@[simp] theorem mem_reflect {A : Finset ℤ} {s x : ℤ} : x ∈ reflect A s ↔ s-x ∈ A := by
  simp only [reflect, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨s-x,hx,by omega⟩

@[simp] theorem shift_zero (A : Finset ℤ) : shift A 0 = A := by ext x; simp
theorem shift_shift (A : Finset ℤ) (h k : ℤ) : shift (shift A h) k = shift A (h+k) := by
  ext x
  simp only [mem_shift]
  rw [show x-k-h=x-(h+k) by omega]
theorem reflect_reflect (A : Finset ℤ) (s t : ℤ) :
    reflect (reflect A s) t = shift A (t-s) := by
  ext x
  simp only [mem_reflect,mem_shift]
  rw [show s-(t-x)=x-(t-s) by omega]

theorem defect_triangle (A B C : Finset ℤ) : defect A C ≤ defect A B + defect B C := by
  unfold defect
  have H : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    simp only [mem_sdiff,mem_union] at *
    by_cases h : x ∈ B <;> tauto
  exact (card_le_card H).trans (card_union_le _ _)

theorem defect_eq_card_sub (A B : Finset ℤ) : defect A B = A.card - (A∩B).card := by
  rw [defect, Finset.card_sdiff, Finset.inter_comm]

theorem defect_symm {A B : Finset ℤ} (h : A.card=B.card) : defect A B=defect B A := by
  rw [defect_eq_card_sub,defect_eq_card_sub,h,inter_comm]

theorem defect_image (A B : Finset ℤ) (f : ℤ → ℤ) (hf : Function.Injective f) :
    defect (A.image f) (B.image f) = defect A B := by
  unfold defect
  rw [show A.image f \ B.image f = (A \ B).image f by
    ext x
    simp only [mem_sdiff,mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hb⟩
      exact ⟨a,⟨ha,fun h => hb ⟨a,h,rfl⟩⟩,rfl⟩
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩
      refine ⟨⟨a,ha,rfl⟩,?_⟩
      rintro ⟨b,hb',he⟩
      exact hb (hf he ▸ hb')]
  exact card_image_of_injective _ hf

theorem defect_shift (A B : Finset ℤ) (h : ℤ) :
    defect (shift A h) (shift B h) = defect A B := by
  apply defect_image
  intro a b hab
  dsimp at hab
  omega

theorem defect_reflect (A B : Finset ℤ) (s : ℤ) :
    defect (reflect A s) (reflect B s) = defect A B := by
  apply defect_image
  intro a b hab
  dsimp at hab
  omega

def epsilon (A : Finset ℤ) (h : ℤ) : ℕ := defect A (shift A h)

@[simp] theorem epsilon_zero (A : Finset ℤ) : epsilon A 0 = 0 := by
  simp [epsilon,defect]

theorem epsilon_add (A : Finset ℤ) (h k : ℤ) :
    epsilon A (h+k) ≤ epsilon A h+epsilon A k := by
  unfold epsilon
  calc
    defect A (shift A (h+k)) ≤ defect A (shift A k) + defect (shift A k) (shift A (h+k)) :=
      defect_triangle _ _ _
    _ = defect A (shift A h) + defect A (shift A k) := by
      rw [← shift_shift A h k, defect_shift, Nat.add_comm]

theorem epsilon_neg (A : Finset ℤ) (h : ℤ) : epsilon A (-h)=epsilon A h := by
  unfold epsilon
  rw [← defect_shift A (shift A (-h)) h, shift_shift, neg_add_cancel, shift_zero]
  exact defect_symm (card_shift _ _)

theorem epsilon_nat_mul (A : Finset ℤ) (h : ℤ) (k : ℕ) :
    epsilon A ((k:ℤ)*h) ≤ k*epsilon A h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact (epsilon_add _ _ _).trans (Nat.add_le_add_right ih _)

theorem epsilon_int_mul (A : Finset ℤ) (h c : ℤ) :
    epsilon A (c*h) ≤ c.natAbs*epsilon A h := by
  cases c with
  | ofNat n => exact epsilon_nat_mul _ _ _
  | negSucc n =>
    change epsilon A (-((n+1:ℕ):ℤ)*h) ≤ (n+1)*epsilon A h
    rw [neg_mul,epsilon_neg]
    exact epsilon_nat_mul _ _ _

theorem epsilon_sum {ι : Type*} (A : Finset ℤ) (I : Finset ι) (g c : ι → ℤ)
    (D : ℕ) (H : ∀ i∈I,epsilon A (g i)≤D) :
    epsilon A (∑ i∈I,c i*g i) ≤ (∑ i∈I,(c i).natAbs)*D := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul]
    apply (epsilon_add _ _ _).trans
    apply Nat.add_le_add
    · exact (epsilon_int_mul _ _ _).trans (Nat.mul_le_mul_left _ (H i (mem_insert_self _ _)))
    · exact ih (fun j hj => H j (mem_insert_of_mem hj))

def reflectedDomain (A : Finset ℤ) (s : ℤ) : Finset ℤ := A ∩ reflect A s
def centerDiffs (A : Finset ℤ) (s : ℤ) : Finset ℤ :=
  (reflectedDomain A s).image (fun a => 2*a-s)
def delta (A : Finset ℤ) (s : ℤ) : ℕ := defect A (reflect A s)

theorem card_centerDiffs (A : Finset ℤ) (s : ℤ) :
    (centerDiffs A s).card = (reflectedDomain A s).card := by
  apply card_image_of_injective
  intro a b hab
  dsimp at hab
  omega

theorem card_centerDiffs_add_delta (A : Finset ℤ) (s : ℤ) :
    (centerDiffs A s).card + delta A s = A.card := by
  rw [card_centerDiffs, delta, defect_eq_card_sub, reflectedDomain]
  have h := card_le_card (inter_subset_left : A ∩ reflect A s ⊆ A)
  omega

theorem epsilon_center (A : Finset ℤ) (s t : ℤ) :
    epsilon A (t-s) ≤ delta A t + delta A s := by
  unfold epsilon delta
  rw [← reflect_reflect A s t]
  exact (defect_triangle A (reflect A t) _).trans_eq (by rw [defect_reflect])


def sumSet (G : Finset (ℤ × ℤ)) : Finset ℤ := G.image (fun p => p.1+p.2)
def diffSet (G : Finset (ℤ × ℤ)) : Finset ℤ := G.image (fun p => p.1-p.2)
abbrev fiberDiff := centerDiffs
abbrev fiberDefect := delta
abbrev shiftDef := epsilon
def fullDiff (A S : Finset ℤ) := S.biUnion (fiberDiff A)
def totalDefect (A S : Finset ℤ) := A.card*S.card-(fullDiff A S).card

theorem mem_fiberDiff {A : Finset ℤ} {s d : ℤ} :
    d ∈ fiberDiff A s ↔ ∃ a∈A, ∃ b∈A, a+b=s ∧ a-b=d := by
  simp only [fiberDiff,centerDiffs,reflectedDomain,mem_image,mem_inter,mem_reflect]
  constructor
  · rintro ⟨a,⟨ha,hb⟩,hd⟩
    exact ⟨a,ha,s-a,hb,by omega,by omega⟩
  · rintro ⟨a,ha,b,hb,hs,hd⟩
    refine ⟨a,⟨ha,?_⟩,by omega⟩
    rwa [show s-a=b by omega]

theorem diffSet_subset_fullDiff {A : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hG : G ⊆ A ×ˢ A) : diffSet G ⊆ fullDiff A (sumSet G) := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  have ha := mem_product.mp (hG hp)
  apply mem_biUnion.mpr
  refine ⟨p.1+p.2,mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
  exact mem_fiberDiff.mpr ⟨p.1,ha.1,p.2,ha.2,rfl,rfl⟩

theorem card_fiber_le (A : Finset ℤ) (s : ℤ) : (fiberDiff A s).card ≤ A.card := by
  have := card_centerDiffs_add_delta A s
  change (centerDiffs A s).card ≤ A.card
  omega

theorem fullDiff_card_le (A S : Finset ℤ) : (fullDiff A S).card ≤ A.card*S.card := by
  unfold fullDiff
  calc
    _ ≤ ∑ s∈S,(fiberDiff A s).card := card_biUnion_le
    _ ≤ ∑ _s∈S,A.card := sum_le_sum (fun s _ => card_fiber_le A s)
    _ = _ := by simp [Nat.mul_comm]

theorem fiber_defect_sum_le (A S : Finset ℤ) :
    (∑ s∈S,fiberDefect A s) ≤ totalDefect A S := by
  have hSum : (∑ s∈S,(fiberDiff A s).card)+(∑ s∈S,fiberDefect A s) = A.card*S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _s∈S,A.card := sum_congr rfl (fun s _ => card_centerDiffs_add_delta A s)
      _ = _ := by simp [Nat.mul_comm]
  have hUnion : (fullDiff A S).card ≤ ∑ s∈S,(fiberDiff A s).card := card_biUnion_le
  unfold totalDefect
  omega

theorem fiber_defect_pair_le {A S : Finset ℤ} {s t : ℤ} (hs : s∈S) (ht : t∈S)
    (hst : s≠t) : fiberDefect A s+fiberDefect A t≤totalDefect A S := by
  have H : ({s,t}:Finset ℤ) ⊆ S := by simp [insert_subset_iff,hs,ht]
  have h := sum_le_sum_of_subset_of_nonneg H (fun x _ _ => Nat.zero_le (fiberDefect A x))
  rw [sum_insert (by simpa using hst),sum_singleton] at h
  exact h.trans (fiber_defect_sum_le A S)

theorem fiber_overlap_le_deficit {A S : Finset ℤ} {s t : ℤ}
    (hs : s∈S) (ht : t∈S) (hst : s≠t) :
    (fiberDiff A s ∩ fiberDiff A t).card ≤ totalDefect A S := by
  let R := (S.erase s).erase t
  have hcard : R.card+2 = S.card := by
    have h1 := card_erase_add_one hs
    have h2 := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hst,ht⟩)
    dsimp [R]
    omega
  have hSub : fullDiff A S ⊆ (fiberDiff A s ∪ fiberDiff A t) ∪ fullDiff A R := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    by_cases h1 : u=s
    · subst u
      simp [hx]
    by_cases h2 : u=t
    · subst u
      simp [hx]
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hu⟩⟩,hx⟩)
  have hC := (card_le_card hSub).trans (card_union_le _ _)
  have hp := card_union_add_card_inter (fiberDiff A s) (fiberDiff A t)
  have h1 := card_fiber_le A s
  have h2 := card_fiber_le A t
  have h3 := fullDiff_card_le A R
  have h4 : A.card*S.card=A.card*R.card+2*A.card := by rw [← hcard,mul_add]; ring
  unfold totalDefect
  omega

theorem shiftDef_sum (A : Finset ℤ) {r : ℕ} (g c : Fin r → ℤ)
    (D : ℕ) (H : ∀ i,shiftDef A (g i)≤D) :
    shiftDef A (∑ i,c i*g i) ≤ (∑ i,(c i).natAbs)*D :=
  epsilon_sum A univ g c D (fun i _ => H i)

theorem overlap_lower (A : Finset ℤ) (s t h : ℤ) (hst : t-s=2*h) :
    A.card ≤ (fiberDiff A s ∩ fiberDiff A t).card + fiberDefect A s +
      fiberDefect A t + shiftDef A h := by
  let B:=reflectedDomain A s
  let C:=reflectedDomain A t
  let T:=B ∩ shift C (-h)
  have hcard : A.card≤T.card+delta A s+delta A t+epsilon A h := by
    have h1 : defect A B=delta A s := by
      unfold defect delta B reflectedDomain
      congr 1
      ext x
      simp only [mem_sdiff,mem_inter]
      tauto
    have h2 : defect A C=delta A t := by
      unfold defect delta C reflectedDomain
      congr 1
      ext x
      simp only [mem_sdiff,mem_inter]
      tauto
    have h3 : defect A (shift C (-h))≤ epsilon A h+delta A t := by
      have hh := defect_triangle A (shift A (-h)) (shift C (-h))
      rw [defect_shift,h2] at hh
      change defect A (shift C (-h)) ≤ epsilon A (-h)+delta A t at hh
      simpa only [epsilon_neg] using hh
    have h4 : A \ T ⊆ (A \ B) ∪ (A \ shift C (-h)) := by
      intro x hx
      simp only [T,mem_sdiff,mem_union,mem_inter] at *
      tauto
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    change defect A T ≤ defect A B + defect A (shift C (-h)) at h5
    have h6 : T⊆A := (inter_subset_left : T⊆B).trans inter_subset_left
    have h7 := card_sdiff_add_card_eq_card h6
    change defect A T+T.card=A.card at h7
    omega
  have hi : T.card ≤ (fiberDiff A s ∩ fiberDiff A t).card := by
    apply card_le_card_of_injOn (fun a : ℤ => 2*a-s)
    · intro a ha
      have haa : a∈B ∧ a∈shift C (-h) := mem_inter.mp ha
      have hb : a+h∈C := by
        have hh := mem_shift.mp haa.2
        convert hh using 1; omega
      apply mem_inter.mpr
      refine ⟨mem_image.mpr ⟨a,haa.1,rfl⟩,mem_image.mpr ⟨a+h,hb,by dsimp; omega⟩⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  change A.card ≤ (fiberDiff A s ∩ fiberDiff A t).card + delta A s + delta A t + epsilon A h
  omega

theorem totalDefect_pos {A S : Finset ℤ} (hn : 0<A.card) (hm : 2≤S.card) :
    0<totalDefect A S := by
  obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0<S.card)
  have hC := card_erase_add_one hs
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<(S.erase s).card)
  have hts := mem_erase.mp ht
  have hd := fiber_defect_pair_le hts.2 hs hts.1 (A:=A)
  by_contra! h
  have he := epsilon_center A s t
  change delta A t+delta A s≤totalDefect A S at hd
  have hz : epsilon A (t-s)=0 := by omega
  have hs' : A=shift A (t-s) := by
    have hh : A\shift A (t-s)=∅ := card_eq_zero.mp hz
    have hsub : A⊆shift A (t-s) := sdiff_eq_empty_iff_subset.mp hh
    exact eq_of_subset_of_card_le hsub (by simp)
  have hn' := card_pos.mp hn
  by_cases hpos : 0<t-s
  · let a:=A.max' hn'
    have ha := max'_mem A hn'
    have hmem : a+(t-s)∈A := by rw [hs']; exact mem_image.mpr ⟨a,ha,rfl⟩
    have := le_max' A _ hmem
    change a+(t-s)≤a at this
    omega
  · let a:=A.min' hn'
    have ha := min'_mem A hn'
    have hmem : a+(t-s)∈A := by rw [hs']; exact mem_image.mpr ⟨a,ha,rfl⟩
    have := min'_le A _ hmem
    change a≤a+(t-s) at this
    omega


/-- Distinct shifts account for disjoint ordered pairs of A. -/
theorem sum_shift_overlap_bound {ι : Type*} [DecidableEq ι] (A : Finset ℤ)
    (I : Finset ι) (x : ι → ℤ) (hx : Set.InjOn x I) :
    (∑ i∈I,(A ∩ shift A (x i)).card) ≤ A.card^2 := by
  let T := I.sigma (fun i => A ∩ shift A (x i))
  have hC : T.card = ∑ i∈I,(A ∩ shift A (x i)).card := card_sigma _ _
  have H : T.card ≤ (A ×ˢ A).card := by
    apply card_le_card_of_injOn (fun p : Sigma (fun _ : ι => ℤ) => (p.2,p.2-x p.1))
    · intro p hp
      have hh := mem_sigma.mp hp
      have ha := mem_inter.mp hh.2
      exact mem_product.mpr ⟨ha.1,mem_shift.mp ha.2⟩
    · intro p hp q hq h
      have hh := congrArg Prod.fst h
      have hh' := congrArg Prod.snd h
      dsimp at hh hh'
      have hshift : x p.1=x q.1 := by omega
      have he := hx (mem_sigma.mp hp).1 (mem_sigma.mp hq).1 hshift
      cases p
      cases q
      simp only [Sigma.mk.injEq]
      subst_vars
      simp_all
  rw [← hC,card_product,pow_two] at *
  exact H

theorem overlap_card_add_shiftDef (A : Finset ℤ) (h : ℤ) :
    (A ∩ shift A h).card+shiftDef A h=A.card := by
  change (A∩shift A h).card+defect A (shift A h)=A.card
  rw [defect_eq_card_sub]
  have := card_le_card (inter_subset_left : A∩shift A h⊆A)
  omega

end FreimanRestricted
