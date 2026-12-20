module

public import problems.oneill_spiro_diagonal.lean.local

/-! The same-side diagonal conflict and the literal D₂ saturation predicate. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
variable {V : Type*} [LinearOrder V]

def SameConflict (H : Finset (Finset V)) : Prop :=
  ∃ a b c d, c≠d ∧ CCW a b c ∧ CCW a b d ∧ HasTri H a b c ∧ HasTri H a b d

def D2Saturated (H : Finset (Finset V)) : Prop :=
  (∀ T ∈ H, T.card = 3) ∧ ¬ SameConflict H ∧
  (∀ a b c, CCW a b c → ¬HasTri H a b c → SameConflict (insert {a,b,c} H))

theorem d2_conflict_of_mark {H : Finset (Finset V)} {a b c : V}
    (h : CCW a b c) (miss : ¬ HasTri H a b c) (M : Mark H a b) :
    SameConflict (insert {a,b,c} H) := by
  obtain ⟨d,hD,inD⟩ := M
  refine ⟨a,b,c,d,fun e => miss (e ▸ inD),h,hD,?_,?_⟩
  · simp [HasTri]
  · unfold HasTri at *; exact mem_insert_of_mem inD

end ConvexDiagonal
