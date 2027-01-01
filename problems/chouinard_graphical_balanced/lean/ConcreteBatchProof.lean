module
public import Mathlib.Data.List.Basic
@[expose] public section
namespace Chouinard

theorem cert_all_take_drop {α : Type*} (xs : List α) (f : α → Bool) (k : ℕ)
    (h1 : (xs.take k).all f = true) (h2 : (xs.drop k).all f = true) : xs.all f = true := by
  have h := List.take_append_drop k xs
  have h' := congrArg (fun ys ↦ ys.all f) h
  rw [List.all_append, h1, h2] at h'
  exact h'.symm

end Chouinard
