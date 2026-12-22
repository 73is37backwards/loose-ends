module

public import problems.nathanson_rminimal_bases.lean.Collision
public import problems.nathanson_rminimal_bases.lean.Tags
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
namespace NathansonRMinimal
open Finset
open scoped BigOperators
noncomputable section

def anchorVal (k i : ℕ) : ℕ := (4*k+2)^i

theorem anchorVal_injective (k : ℕ) : Function.Injective (anchorVal k) :=
  pow_right_injective₀ (by omega : 0<4*k+2) (by omega : 4*k+2≠1)

def anchorD (k r : ℕ) : Finset ℕ :=
  (univ : Finset (Fin (2*r*k))).image (fun i=>anchorVal k i.val)

def anchorSet (k r : ℕ) (i : Fin (2*r)) : Finset ℕ :=
  (univ : Finset (Fin k)).image (fun j=>anchorVal k (i.val*k+j.val))

theorem anchorD_card (k r : ℕ) : (anchorD k r).card=2*r*k := by
  rw [anchorD,card_image_of_injective]
  · simp
  · intro i j h
    exact Fin.ext ((anchorVal_injective k) h)

theorem anchorSet_card (k r : ℕ) (i : Fin (2*r)) : (anchorSet k r i).card=k := by
  rw [anchorSet,card_image_of_injective]
  · simp
  · intro a b h
    have H:=anchorVal_injective k h
    apply Fin.ext
    omega

theorem anchorSet_subset (k r : ℕ) (i : Fin (2*r)) : anchorSet k r i⊆anchorD k r := by
  intro x hx
  obtain ⟨j,_,rfl⟩:=mem_image.mp hx
  have H := Nat.mul_le_mul_right k (show i.val+1≤2*r by omega)
  have h : i.val*k+j.val<2*r*k := by rw [Nat.add_mul,one_mul] at H;omega
  exact mem_image.mpr ⟨⟨i.val*k+j.val,h⟩,mem_univ _,rfl⟩

theorem anchorSet_disjoint (k r : ℕ) (i j : Fin (2*r)) (hij:i≠j) :
    Disjoint (anchorSet k r i) (anchorSet k r j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨u,_,rfl⟩:=mem_image.mp hx
  obtain ⟨v,_,he⟩:=mem_image.mp hx'
  have H:=anchorVal_injective k he
  have h : i.val≠j.val := fun h=>hij (Fin.ext h)
  rcases lt_or_gt_of_ne h with h|h
  · have hh := Nat.mul_le_mul_right k (show i.val+1≤j.val by omega)
    rw [Nat.add_mul,one_mul] at hh
    omega
  · have hh := Nat.mul_le_mul_right k (show j.val + 1 ≤ i.val by omega)
    rw [Nat.add_mul,one_mul] at hh
    omega

def anchorM (k r : ℕ) := max r (anchorVal k (2*r*k))

theorem anchorD_bound (k r : ℕ) (x : ℕ) (hx:x∈anchorD k r) : x≤anchorM k r := by
  obtain ⟨i,_,rfl⟩:=mem_image.mp hx
  exact (Nat.pow_le_pow_right (by omega : 0<4*k+2) i.isLt.le).trans (le_max_right _ _)

theorem anchor_sum_counts (k r : ℕ) (U : Multiset ℕ)
    (hU : ∀ x∈U,x∈anchorD k r) :
    U.sum=∑ i:Fin (2*r*k),U.count (anchorVal k i.val)*anchorVal k i.val := by
  classical
  calc
    _ = ∑ x∈U.toFinset,U.count x*x := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_map_count U (fun x : ℕ=>x))
    _ = ∑ x∈anchorD k r,U.count x*x := by
      apply Finset.sum_subset (fun x hx=>hU x (Multiset.mem_toFinset.mp hx))
      intro x _ hx
      rw [Multiset.count_eq_zero_of_notMem (fun h=>hx (Multiset.mem_toFinset.mpr h)),zero_mul]
    _ = _ := by
      unfold anchorD
      rw [Finset.sum_image]
      intro i _ j _ h
      exact Fin.ext ((anchorVal_injective k) h)

theorem anchor_equal_sums (k r : ℕ) (U V : Multiset ℕ)
    (hU:U.card≤2*k) (hV:V.card≤2*k)
    (hDU:∀ x∈U,x∈anchorD k r) (hDV:∀ x∈V,x∈anchorD k r)
    (hS:U.sum=V.sum) : U=V := by
  classical
  let c (i : Fin (2*r*k)) : ℤ := (U.count (anchorVal k i.val):ℤ)-(V.count (anchorVal k i.val):ℤ)
  have hc (i : Fin (2*r*k)) : (c i).natAbs < 4*k+2 := by
    have h1:=Multiset.count_le_card (anchorVal k i.val) U
    have h2:=Multiset.count_le_card (anchorVal k i.val) V
    have H := Int.natAbs_sub_le (U.count (anchorVal k i.val):ℤ) (V.count (anchorVal k i.val):ℤ)
    simp only [Int.natAbs_natCast] at H
    exact lt_of_le_of_lt H (by omega)
  have hsum : ∑ i,c i*((4*k+2:ℕ):ℤ)^i.val=0 := by
    have H1 := anchor_sum_counts k r U hDU
    have H2 := anchor_sum_counts k r V hDV
    have H1z : (U.sum:ℤ)=∑ i:Fin (2*r*k),(U.count (anchorVal k i.val):ℤ)*(anchorVal k i.val:ℤ) := by exact_mod_cast H1
    have H2z : (V.sum:ℤ)=∑ i:Fin (2*r*k),(V.count (anchorVal k i.val):ℤ)*(anchorVal k i.val:ℤ) := by exact_mod_cast H2
    simp only [c,sub_mul,sum_sub_distrib]
    simp only [anchorVal,Nat.cast_pow] at H1z H2z
    simp only [anchorVal]
    rw [←H1z,←H2z,hS,sub_self]
  have H := signed_radix_zero (4*k+2) (by omega) c hc hsum
  apply Multiset.ext.mpr
  intro x
  by_cases hx:x∈anchorD k r
  · obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    have hh:=H i
    dsimp [c] at hh
    omega
  · rw [Multiset.count_eq_zero_of_notMem (fun h=>hx (hDU x h)),
      Multiset.count_eq_zero_of_notMem (fun h=>hx (hDV x h))]

theorem anchorSet_sum_injective {k r : ℕ} (hk:0<k) :
    Function.Injective (fun i : Fin (2*r)=>(anchorSet k r i).val.sum) := by
  intro i j h
  have H := anchor_equal_sums k r (anchorSet k r i).val (anchorSet k r j).val
    (by change (anchorSet k r i).card≤2*k;rw [anchorSet_card];omega)
    (by change (anchorSet k r j).card≤2*k;rw [anchorSet_card];omega)
    (fun x hx=>anchorSet_subset k r i hx) (fun x hx=>anchorSet_subset k r j hx) h
  by_contra hij
  have hd := anchorSet_disjoint k r i j hij
  have hs : (anchorSet k r i).Nonempty := card_pos.mp (by rw [anchorSet_card];exact hk)
  obtain ⟨x,hx⟩:=hs
  have hx' : x∈(anchorSet k r j).val := by rw [←H];exact hx
  exact Finset.disjoint_left.mp hd hx hx'

#print axioms anchor_equal_sums
#print axioms anchorSet_sum_injective
end
end NathansonRMinimal

