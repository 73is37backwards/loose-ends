module

public import problems.zelinsky_square_gaps.lean.Scale
public import problems.zelinsky_square_gaps.lean.IntervalScale

@[expose] public section

namespace ZelinskyTau
def IntervalProperty : Prop :=
  ∀ x h D : ℕ, 2≤D → 16*(x+h)≤D^3 → 16*D≤h →
    ∃ t, x<t ∧ t≤x+h ∧ Odd t ∧ Squarefree t

theorem conjecture30_explicit_of_interval (H : IntervalProperty) (J : ℕ) (hJ : 40≤J) :
    ∀ n : ℕ, 2^(4*2^J)≤n → ∃ t : ℕ, n^2<t ∧ t<(n+1)^2 ∧ t.divisors.card∣t := by
  intro n hn
  obtain ⟨j,hj,hlo,hhi⟩ := choose_scale n J hn
  have hj40 : 40≤j := hJ.trans hj
  let p : ℕ := 2^(2^j-1)
  have hp : 0<p := by dsimp [p]; positivity
  have hlarge := large_j j hj40
  have hscale : 2^20*p^2≤n := by
    calc
      2^20*p^2 = 2^(20+(2^j-1)*2) := by change 2^20*(2^(2^j-1))^2 = _; rw [←pow_mul, ←pow_add]
      _ ≤ 2^(4*2^j) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := hlo
  obtain ⟨x,h,D,hD,hsize,hH,hmprop⟩ := interval_scale n p hp hscale
  obtain ⟨m,hm,hm',ho,hs⟩ := H x h D hD hsize hH
  obtain ⟨hl,hu,hmn⟩ := hmprop m hm hm'
  have hmbound : m≤2^(16*2^j) := by
    calc
      m ≤ (n+1)^2 := hmn
      _ ≤ (2^(8*2^j))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 2^(16*2^j) := by rw [←pow_mul]; congr 1; omega
  exact ⟨p*m,hl,hu,refactorable_of_squarefree j m hj40 ho hs hmbound⟩
theorem conjecture30_of_interval (H : IntervalProperty) :
    ∃ N : ℕ, ∀ n≥N, ∃ t : ℕ, n^2<t ∧ t<(n+1)^2 ∧ t.divisors.card∣t :=
  ⟨2^(4*2^40),conjecture30_explicit_of_interval H 40 le_rfl⟩

end ZelinskyTau
