module

public import problems.nathanson_rminimal_bases.lean.Anchor
public import problems.nathanson_rminimal_bases.lean.Stage

@[expose] public section
namespace NathansonRMinimal
open Finset
noncomputable section

def anchorBase (h r : ℕ) : Finset ℕ := (range r).image (fun d=>h*d)

theorem anchorBase_card (h r : ℕ) (hh:0<h) : (anchorBase h r).card=r := by
  rw [anchorBase,card_image_of_injective]
  · simp
  · intro a b he
    exact Nat.eq_of_mul_eq_mul_left hh he

def anchorStage (k r : ℕ) : Stage where
  D := anchorD k r
  F := ∅
  M := anchorM k r
  D_bound := anchorD_bound k r
  F_bound := by simp

theorem anchorBase_eligible (h k r : ℕ) (hh:0<h) :
    Eligible h r (anchorStage k r) (anchorBase h r) := by
  refine ⟨anchorBase_card h r hh,?_⟩
  intro x hx
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  have hd' := mem_range.mp hd
  refine ⟨d,?_ ,Or.inr ⟨rfl,by simp [anchorStage]⟩⟩
  exact hd'.le.trans (le_max_left _ _)

def anchorInit (h k r : ℕ) (hh:0<h) : BasedStage h r (anchorBase h r) :=
  ⟨anchorStage k r,anchorBase_eligible h k r hh⟩

#print axioms anchorBase_eligible
end
end NathansonRMinimal

