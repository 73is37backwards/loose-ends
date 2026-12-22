module

public import problems.tao_asymmetric_bsg.lean.Digits
public import problems.tao_asymmetric_bsg.lean.Lower

@[expose] public section

open scoped BigOperators Pointwise
open Finset
namespace CrootBSG
noncomputable section

theorem card_lift {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (S : Finset β)
    (hS : S ⊆ Finset.univ.image f) :
    (Finset.univ.filter (fun a : α => f a ∈ S)).card = S.card := by
  classical
  have H : (Finset.univ.filter (fun a : α => f a ∈ S)).image f = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hS hx)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hx⟩,rfl⟩
  calc
    _ = ((Finset.univ.filter (fun a : α => f a ∈ S)).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ = S.card := congrArg Finset.card H

theorem lower_sumset {n L c C : ℕ}
    (hn : 4*L*c^2*(C+1)+2 ≤ n) (hL : 2 ≤ L) (hc : 0 < c)
    (A' B' : Finset ℤ) (hA' : A' ⊆ A n L) (hB' : B' ⊆ B n L)
    (hU : L^n ≤ c*A'.card) (hJ : n ≤ c*B'.card) :
    C*L^n < (A' + B').card := by
  classical
  let U : Finset (Word n L) := univ.filter (fun a => encode a ∈ A')
  let J : Finset (Fin n) := univ.filter (fun i => negBasis L i ∈ B')
  have hu : U.card = A'.card := card_lift _ (encode_injective n L hL) A' hA'
  have hj : J.card = B'.card := card_lift _ (negBasis_injective n L hL) B' hB'
  let E := (U.product J).filter (fun p => (p.1 p.2).val = 0)
  let f : Word n L × Fin n → ℤ := fun p => encode p.1 + negBasis L p.2
  have hinj : Set.InjOn f ↑E := by
    apply (exterior_injective hL).mono
    intro p hp
    exact (mem_filter.mp hp).2
  have hcE : (E.image f).card = E.card := Finset.card_image_of_injOn hinj
  have hsub : E.image f ⊆ A'+B' := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have H := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have HA := (Finset.mem_filter.mp H.1).2
    have HB := (Finset.mem_filter.mp H.2).2
    exact Finset.mem_add.mpr ⟨_,HA,_,HB,rfl⟩
  have H := lower_exterior_counts hn hL hc U J (by rwa [hu]) (by rwa [hj])
  change C*L^n < E.card at H
  rw [← hcE] at H
  exact lt_of_lt_of_le H (Finset.card_le_card hsub)

end
end CrootBSG
