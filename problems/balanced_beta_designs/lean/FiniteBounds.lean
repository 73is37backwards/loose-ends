module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Choose.Basic
public section
namespace BalancedBeta

open scoped BigOperators

/-- Each row gives a genuinely prime base, a positive exponent, and the
next-multiple gap used to force a divisor of the sphere size. -/
private def forcedRow : ℕ → ℕ × ℕ × ℕ
  | 0 => (2,3,2)
  | 1 => (2,2,1)
  | 2 => (3,2,1)
  | 3 => (5,1,1)
  | 4 => (11,1,1)
  | 5 => (2,2,1)
  | 6 => (2,4,4)
  | 7 => (2,4,3)
  | 8 => (2,3,2)
  | 9 => (2,2,1)
  | 10 => (3,2,2)
  | 11 => (3,2,1)
  | 12 => (19,1,1)
  | 13 => (2,2,1)
  | 14 => (5,2,5)
  | 15 => (3,3,6)
  | 16 => (2,3,2)
  | 17 => (2,2,1)
  | _ => (0,0,0)

private def ForceCheck (R p e g : ℕ) : Prop :=
  p.Prime ∧ p ≤ 31 ∧ 0 < e ∧ 0 < g ∧ 4*g ≤ p^e ∧ g ≤ R ∧
  g = p^e - R%(p^e) ∧
  ∀ i : Fin g, p ∣ Nat.fast_choose (2*(p^e-2*g+i)) (p^e-2*g+i)

private instance (R p e g : ℕ) : Decidable (ForceCheck R p e g) := by
  unfold ForceCheck
  infer_instance

private theorem forceRows_checked : ∀ i : Fin 18,
    ForceCheck (i+6) (forcedRow i).1 (forcedRow i).2.1 (forcedRow i).2.2 := by decide

/-- For every small remaining R, a suitable prime-power carry witness exists. -/
theorem forced_small (R : ℕ) (hR : 6 ≤ R) (hR' : R ≤ 23) :
    ∃ p e g : ℕ, p.Prime ∧ p ≤ 31 ∧ 0 < e ∧ 0 < g ∧ 4*g ≤ p^e ∧ g ≤ R ∧
      g = p^e - R%(p^e) ∧
      ∀ b : ℕ, p^e-2*g ≤ b → b < p^e-g → p ∣ (2*b).choose b := by
  let i : Fin 18 := ⟨R-6,by omega⟩
  let w := forcedRow i
  have h := forceRows_checked i
  have hi : (i:ℕ)+6=R := by dsimp [i]; omega
  rw [hi] at h
  obtain ⟨hp,hp31,he,hg,h4,hgR,hgap,hb⟩ := h
  refine ⟨w.1,w.2.1,w.2.2,hp,hp31,he,hg,h4,hgR,hgap,?_⟩
  intro b hlo hhi
  let j : Fin w.2.2 := ⟨b-(w.1^w.2.1-2*w.2.2),by omega⟩
  have heq : w.1^w.2.1-2*w.2.2+(j:ℕ)=b := by dsimp [j]; omega
  have hj := hb j
  change w.1 ∣ Nat.fast_choose (2*(w.1^w.2.1-2*w.2.2+(j:ℕ))) (w.1^w.2.1-2*w.2.2+(j:ℕ)) at hj
  simpa only [heq, ← Nat.choose_eq_fast_choose] using hj

/-- Fifteen overlapping-free ranges cover all finite comparison-prime cases. -/
theorem comparison_primes_finite (R : ℕ) (hR : 24≤R) (hR' : R≤396) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ R<p ∧ p<q ∧ 3*q≤4*R := by
  by_cases h28 : R≤28
  · exact ⟨29,31,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h30 : R≤30
  · exact ⟨31,37,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h36 : R≤36
  · exact ⟨37,41,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h42 : R≤42
  · exact ⟨43,47,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h46 : R≤46
  · exact ⟨47,53,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h58 : R≤58
  · exact ⟨59,61,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h70 : R≤70
  · exact ⟨71,73,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h82 : R≤82
  · exact ⟨83,89,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h106 : R≤106
  · exact ⟨107,109,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h136 : R≤136
  · exact ⟨137,139,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h178 : R≤178
  · exact ⟨179,181,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h228 : R≤228
  · exact ⟨229,233,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h282 : R≤282
  · exact ⟨283,293,by norm_num,by norm_num,by omega,by omega,by omega⟩
  by_cases h366 : R≤366
  · exact ⟨367,373,by norm_num,by norm_num,by omega,by omega,by omega⟩
  exact ⟨479,487,by norm_num,by norm_num,by omega,by omega,by omega⟩

/-- D,n2 chosen as integer upper bounds, and the rational lower mass target. -/
private def massRow : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (401,1,31,4)
  | 1 => (449,2,97,10)
  | 2 => (491,2,107,10)
  | 3 => (531,2,117,10)
  | 4 => (567,2,127,10)
  | 5 => (601,2,137,10)
  | 6 => (635,2,147,10)
  | 7 => (665,2,157,10)
  | 8 => (695,2,167,10)
  | 9 => (723,2,177,10)
  | 10 => (751,2,187,10)
  | 11 => (777,2,197,10)
  | 12 => (801,2,207,10)
  | 13 => (827,3,222,10)
  | 14 => (851,3,232,10)
  | 15 => (873,3,242,10)
  | 16 => (897,3,252,10)
  | 17 => (919,3,262,10)
  | 18 => (941,3,272,10)
  | _ => (0,0,0,0)

private def MassCheck (R : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let D := w.1
  let n2 := w.2.1
  let n := w.2.2.1
  let den := w.2.2.2
  1 ≤ D ∧ 4*(R-1)*10000 ≤ (D-1)^2 ∧ 0<n2 ∧ R-1 ≤ 4*n2^2 ∧
  0<den ∧ (2*R-1)*den>n ∧
  (R=5 → n=31 ∧ den=4) ∧ (6≤R → n=10*R+5*n2+27 ∧ den=10) ∧
  ((10000^R * (10000-4*(R-1)+1)^(R-1))^den >
      ((R-1).factorial*R.factorial)^den * (10000+D)^n)

private instance (R : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Decidable (MassCheck R w) := by
  unfold MassCheck; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
private theorem massRows_checked : ∀ i : Fin 19, MassCheck (i+5) (massRow i) := by decide

/-- Exact integer comparisons at k₀=10000, with all constants certified. -/
theorem small_mass_comparison (R : ℕ) (hR : 5≤R) (hR' : R≤23) :
    ∃ D n2 n den : ℕ,
      1 ≤ D ∧ 4*(R-1)*10000 ≤ (D-1)^2 ∧ 0<n2 ∧ R-1 ≤ 4*n2^2 ∧
      0<den ∧ (2*R-1)*den>n ∧
      (R=5 → n=31 ∧ den=4) ∧ (6≤R → n=10*R+5*n2+27 ∧ den=10) ∧
      ((10000^R * (10000-4*(R-1)+1)^(R-1))^den >
        ((R-1).factorial*R.factorial)^den * (10000+D)^n) := by
  let i : Fin 19 := ⟨R-5,by omega⟩
  have h := massRows_checked i
  have hi : (i:ℕ)+5=R := by dsimp [i]; omega
  rw [hi] at h
  exact ⟨(massRow i).1,(massRow i).2.1,(massRow i).2.2.1,(massRow i).2.2.2,h⟩

end BalancedBeta
