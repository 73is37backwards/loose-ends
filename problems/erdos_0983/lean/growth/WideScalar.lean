module
public import problems.erdos_0983.lean.growth.PolyScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology
theorem wideRate_bound {a:ℝ} (ha : 1/2≤a) {d:ℕ} (hd:3≤d) :
    polyRate a d≤1/6 := by
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have hpos : (0:ℝ)<d := by linarith
  have hden : 0<(d:ℝ)-2 := by linarith
  unfold polyRate
  apply (div_le_iff₀ hden).mpr
  apply (mul_le_mul_iff_right₀ hpos).mp
  have hA := mul_nonneg (sub_nonneg.mpr ha) hpos.le
  calc
    (d:ℝ)*(1-a-1/(d:ℝ)) = (1-a)*(d:ℝ)-1 := by field_simp
    _ ≤ (d:ℝ)*((1/6)*((d:ℝ)-2)) := by
      nlinarith [mul_nonneg (show 0≤(d:ℝ)-2 by linarith) (show 0≤(d:ℝ)-3 by linarith)]

theorem wideRates_bdd {a:ℝ} (ha:1/2≤a) : BddAbove (polyRates a) :=
  ⟨1/6, fun x hx => by
    change ∃ d:ℕ, 3≤d ∧ x=polyRate a d at hx
    obtain ⟨d,hd,rfl⟩ := hx
    exact wideRate_bound ha hd⟩

theorem wideRate_le_exponent {a:ℝ} (ha:1/2≤a) {d:ℕ} (hd:3≤d) :
    polyRate a d ≤ polyExponent a :=
  le_csSup (wideRates_bdd ha) ⟨d,hd,rfl⟩

theorem wideExponent_pos {a:ℝ} (ha:1/2≤a) (ha1:a<1) :
    0<polyExponent a := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max 3 (1/(1-a)))
  have hd3 : 3≤d := by
    have H := (le_max_left (3:ℝ) (1/(1-a))).trans_lt hd
    exact_mod_cast H.le
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd3
  have hpos : (0:ℝ)<d := by linarith
  have hn : 1/(1-a)<(d:ℝ) := (le_max_right _ _).trans_lt hd
  have hn' := (div_lt_iff₀ (show 0<1-a by linarith)).mp hn
  have H : 1/(d:ℝ)<1-a := (div_lt_iff₀ hpos).mpr (by linarith [hn'])
  exact (div_pos (by linarith : 0<1-a-1/(d:ℝ)) (by linarith : 0<(d:ℝ)-2)).trans_le
    (wideRate_le_exponent ha hd3)

theorem wideExponent_le {a:ℝ} (ha:1/2≤a) : polyExponent a≤1/6 :=
  csSup_le (polyRates_nonempty a) (fun x hx=>by
    change ∃ d:ℕ, 3≤d ∧ x=polyRate a d at hx
    obtain ⟨d,hd,rfl⟩ := hx
    exact wideRate_bound ha hd)

theorem wideExponent_lt_half {a:ℝ} (ha:1/2≤a) : polyExponent a<a/2 :=
  (wideExponent_le ha).trans_lt (by linarith)

theorem wideRate_exists_gt {a u:ℝ} (_ha:1/2≤a) (hu:u<polyExponent a) :
    ∃ d:ℕ, 3≤d ∧ u<polyRate a d := by
  by_contra! h
  have : polyExponent a≤u :=
    csSup_le (polyRates_nonempty a) (fun x hx=>by
      change ∃ d:ℕ, 3≤d ∧ x=polyRate a d at hx
      obtain ⟨d,hd,rfl⟩ := hx
      exact h d hd)
  linarith

theorem wide_rate_margin {a β:ℝ} (ha:1/2≤a)
    (hβ:polyExponent a<β) {d:ℕ} (hd:0<d) :
    1-1/((d:ℝ)+2)<a+(d:ℝ)*β := by
  have H := (wideRate_le_exponent ha (d:=d+2) (by omega)).trans_lt hβ
  unfold polyRate at H
  push_cast at H
  rw [show (d:ℝ)+2-2=(d:ℝ) by ring] at H
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have H' := (div_lt_iff₀ hdR).mp H
  linarith

#print axioms wideRate_bound
#print axioms wideExponent_pos
#print axioms wideRate_exists_gt
#print axioms wide_rate_margin
end Erdos983Intermediate.Growth
