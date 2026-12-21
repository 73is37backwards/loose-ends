module

public import Mathlib.Data.Nat.Basic

/-! Agreement of shared finite-side order labels. -/
@[expose] public section

namespace TournamentZones
variable {V : Type*}

theorem rank_eq_of_range_order (left right : V → ℕ)
    (sameRange : ∀ t, (∃ x, left x = t) ↔ ∃ x, right x = t)
    (order : ∀ x y, left x < left y ↔ right x < right y) (x : V) :
    left x = right x := by
  suffices hh : ∀ n : ℕ, ∀ z, left z = n → left z = right z from hh (left x) x rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind t ih =>
      intro z hz
      rcases Nat.lt_trichotomy (left z) (right z) with (lt | eq | gt)
      · obtain ⟨y,hy⟩ := (sameRange (left z)).mp ⟨z,rfl⟩
        have hyl' : left y < left z := (order y z).mpr (by omega)
        have hyl : left y < t := by omega
        have eq := ih (left y) hyl y rfl
        omega
      · exact eq
      · obtain ⟨y,hy⟩ := (sameRange (right z)).mpr ⟨z,rfl⟩
        have hyl : left y < t := by omega
        have eq := ih (left y) hyl y rfl
        have hyz : left y < left z := by omega
        have rr := (order y z).mp hyz
        omega

theorem rank_eq_of_common_relation (A : V → V → Prop) (left right : V → ℕ)
    (sameRange : ∀ t, (∃ x, left x = t) ↔ ∃ x, right x = t)
    (sameFibre : ∀ x y, left x = left y ↔ right x = right y)
    (asym : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (lf : ∀ ⦃x y⦄, left x < left y → A x y)
    (rf : ∀ ⦃x y⦄, right x < right y → A x y) (x : V) :
    left x = right x := by
  apply rank_eq_of_range_order left right sameRange _ x
  intro a b
  constructor
  · intro l
    rcases Nat.lt_trichotomy (right a) (right b) with (r | r | r)
    · exact r
    · exact ((Nat.ne_of_lt l) ((sameFibre a b).mpr r)).elim
    · exact (asym (lf l) (rf r)).elim
  · intro r
    rcases Nat.lt_trichotomy (left a) (left b) with (l | l | l)
    · exact l
    · exact ((Nat.ne_of_lt r) ((sameFibre a b).mp l)).elim
    · exact (asym (rf r) (lf l)).elim

end TournamentZones
