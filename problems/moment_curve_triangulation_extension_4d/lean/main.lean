module

public import problems.moment_curve_triangulation_extension_4d.lean.calendar
public import problems.moment_curve_triangulation_extension_4d.lean.interlacing

/-! The exact relation between the calendar answers and the two
    compatibility tests used in the triangular sweep. -/

@[expose] public section

namespace MomentCurve4

open MomentCurveCalendar

def liveMiddle (S : Finset Tri) (x c d : ℕ) : Prop :=
  ∃ a ∈ S, a.z = c ∧ a.x < x ∧ x < a.y ∧ a.y = d

def PastBlocksRead (read : ℕ → Option ℕ) (b : Tri) : Prop :=
  ∃ c d, b.y < c ∧ c < b.z ∧ read c = some d ∧ d < b.y

theorem calendar_read_past_iff (S : Finset Tri) (b : Tri)
    (read : ℕ → Option ℕ) (ok : ∀ c, MinOf (liveMiddle S b.x c) (read c)) :
    PastBlocksRead read b ↔ PastBlocks S b := by
  constructor
  · rintro ⟨c,d,h1,h2,he,h3⟩
    have hc := ok c
    rw [he] at hc
    obtain ⟨a,ha,ha1,ha2,ha3,ha4⟩ := hc.1
    exact ⟨a,ha,ha2,ha3,ha4.symm ▸ h3,ha1.symm ▸ h1,ha1.symm ▸ h2⟩
  · rintro ⟨a,ha,h1,h2,h3,h4,h5⟩
    have live : liveMiddle S b.x a.z a.y := ⟨a,ha,rfl,h1,h2,rfl⟩
    have hc := ok a.z
    cases e : read a.z with
    | none =>
      rw [e] at hc
      exact (hc a.y live).elim
    | some d =>
      rw [e] at hc
      exact ⟨a.z,d,h4,h5,e,(hc.2 _ live).trans_lt h3⟩

theorem actual_calendar_test (S M : Finset Tri) (b : Tri)
    (read : ℕ → Option ℕ) (ok : ∀ c, MinOf (liveMiddle S b.x c) (read c))
    (earlier : ∀ a ∈ S, a.x ≤ b.x)
    (kept : ∀ a ∈ M, a.x < b.x → a ∈ S) :
    (¬ PastBlocksRead read b ∧ futureThreshold M b.y b.z ≤ (b.x : WithBot ℕ)) ↔
      ¬ (∃ a ∈ S ∪ M, Clash a b) := by
  rw [calendar_read_past_iff S b read ok, future_threshold_iff,
    split_test S M b earlier kept, not_or]

end MomentCurve4
