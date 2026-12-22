module

public import problems.nathanson_rminimal_bases.lean.LevelCore

@[expose] public section
open scoped BigOperators
open Finset
namespace NathansonRMinimal
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem natAbs_sum_bound {J : Type*} [Fintype J] (f : J→ℤ) (M : ℕ)
    (hf : ∀ j,(f j).natAbs≤M) :
    (∑ j,f j).natAbs≤Fintype.card J*M := by
  calc
    _ ≤ ∑ j,(f j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _j:J,M := sum_le_sum (fun j _ => hf j)
    _ = _ := by simp

omit [DecidableEq ι] in
theorem bounded_label_relation {B G M L k : ℕ}
    (owner : ι→Option α) (d : α→ℕ)
    (hB : 2*k*(Fintype.card (TagLabel α ι)+1)≤B)
    (hB2 : 4*k≤B)
    (hG : 2*k*(M+L+1)*(Fintype.card α+1)≤G)
    (hd : ∀ a,d a≤M)
    (c : TagLabel α ι→ℤ) (old e : ℤ)
    (hc : ∀ x,(c x).natAbs≤2*k)
    (he : e.natAbs≤2*k)
    (ho : old.natAbs≤2*k*(M+L+1))
    (H : (∑ x,c x*labelZ B G owner d x)+old=e*levelCenter ι B G) :
    (∑ x,c x)=e ∧ (∀ f,levelCoeff owner c f=0) ∧
      old=∑ a,c (Sum.inl a)*(d a:ℤ) := by
  apply label_relation B G owner d c old e _ _ _ H
  · have Hs := natAbs_sum_bound c (2*k) hc
    have Ht := Int.natAbs_sub_le (∑ x,c x) e
    have Hbound : Fintype.card (TagLabel α ι)*(2*k)+2*k≤B := by
      calc
        _ = 2*k*(Fintype.card (TagLabel α ι)+1) := by ring
        _ ≤ _ := hB
    omega
  · intro f
    unfold levelCoeff
    cases hf : owner f with
    | none => simpa [sub_zero] using (hc (Sum.inr f)).trans (by omega : 2*k≤B)
    | some a =>
      change ((c (Sum.inr f))-(c (Sum.inl a))).natAbs≤B
      have Hs := Int.natAbs_sub_le (c (Sum.inr f)) (c (Sum.inl a))
      have Hf := hc (Sum.inr f)
      have Ha := hc (Sum.inl a)
      omega
  · have Hs := natAbs_sum_bound (fun a:α => c (Sum.inl a)*(d a:ℤ))
        (2*k*(M+L+1)) (fun a => by
          rw [Int.natAbs_mul,Int.natAbs_natCast]
          exact Nat.mul_le_mul (hc _) (by have := hd a; omega))
    have Ht := Int.natAbs_sub_le old (∑ a,c (Sum.inl a)*(d a:ℤ))
    have Hbound : 2*k*(M+L+1)+Fintype.card α*(2*k*(M+L+1))≤G := by
      calc
        _ = 2*k*(M+L+1)*(Fintype.card α+1) := by ring
        _ ≤ _ := hG
    omega

omit [Fintype α] [DecidableEq ι] in
theorem labelValue_pos_cast (B G M L : ℕ) (owner : ι→Option α) (d : α→ℕ)
    (hB:4*Fintype.card ι≤B+1) (hG: 4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (x : TagLabel α ι) :
    (labelValue B G owner d x : ℤ)=labelZ B G owner d x := by
  have H := (labelZ_range B G M L owner d hB hG hd x).1
  unfold labelValue
  exact Int.toNat_of_nonneg (by linarith)

#print axioms bounded_label_relation
#print axioms labelValue_pos_cast
end
end NathansonRMinimal

