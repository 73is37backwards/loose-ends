module
public import problems.erdos_erdelyi_markov_gap.lean.Definitions
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section
namespace MarkovGap
open Polynomial
noncomputable section

private theorem norm_multiset_complex_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun a => ‖a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem norm_eval_roots (p : ℂ[X]) (z : ℂ) :
    ‖p.eval z‖ = ‖p.leadingCoeff‖ * (p.roots.map fun a => ‖z-a‖).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul,
      norm_multiset_complex_prod, Multiset.map_map]
  rfl

theorem norm_eval_compare (p : ℂ[X]) (z w : ℂ) (B : ℝ)
    (h : ∀ a ∈ p.roots, ‖z-a‖ ≤ ‖w-a‖ * B) :
    ‖p.eval z‖ ≤ ‖p.eval w‖ * B^p.natDegree := by
  have H := Multiset.prod_map_le_prod_map₀ (s:=p.roots)
    (fun a => ‖z-a‖) (fun a => ‖w-a‖ * B) (fun _ _ => norm_nonneg _) h
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at H
  rw [norm_eval_roots p z, norm_eval_roots p w, mul_assoc]
  exact mul_le_mul_of_nonneg_left H (norm_nonneg _)

theorem norm_eval_pair_compare (p : ℂ[X]) (z v w : ℂ) (B : ℝ)
    (h : ∀ a ∈ p.roots, ‖z-a‖ * ‖v-a‖ ≤ (‖w-a‖ * ‖w-a‖) * B) :
    ‖p.eval z‖ * ‖p.eval v‖ ≤ ‖p.eval w‖ * ‖p.eval w‖ * B^p.natDegree := by
  have H := Multiset.prod_map_le_prod_map₀ (s:=p.roots)
    (fun a => ‖z-a‖ * ‖v-a‖) (fun a => (‖w-a‖ * ‖w-a‖) * B)
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) h
  rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_mul,
      Multiset.map_const', Multiset.prod_replicate,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at H
  rw [norm_eval_roots p z, norm_eval_roots p v, norm_eval_roots p w]
  calc
    _ = (‖p.leadingCoeff‖*‖p.leadingCoeff‖) *
         ((p.roots.map fun a => ‖z-a‖).prod*(p.roots.map fun a => ‖v-a‖).prod) := by ring
    _ ≤ (‖p.leadingCoeff‖*‖p.leadingCoeff‖) *
         (((p.roots.map fun a => ‖w-a‖).prod*(p.roots.map fun a => ‖w-a‖).prod)* B^p.natDegree) :=
      mul_le_mul_of_nonneg_left H (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem root_norm_ge {p : ℂ[X]} {r : ℝ} (hf : ZeroFree p r)
    {a : ℂ} (ha : a ∈ p.roots) : r ≤ ‖a‖ := by
  by_contra! h
  exact hf a h ((Polynomial.mem_roots'.mp ha).2)

private theorem norm_imag_mul (y : ℝ) : ‖(y:ℂ)*Complex.I‖ = |y| := by
  simp

theorem central_pair_defect (p : ℂ[X]) (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hdeg : p.natDegree ≤ n)
    (hb : Bounded p) (hf : ZeroFree p r) :
    ‖p.eval (((r*r/4:ℝ):ℂ)*Complex.I)‖ *
      ‖p.eval (-(((r*r/4:ℝ):ℂ)*Complex.I))‖ ≤ Real.exp ((n:ℝ)*(r*r/4)/4) := by
  let y : ℝ := r*r/4
  let w : ℂ := (y:ℂ)*Complex.I
  have hy : 0 < y := by dsimp [y]; positivity
  have hroot : ∀ a ∈ p.roots,
      ‖w-a‖ * ‖-w-a‖ ≤ (‖(0:ℂ)-a‖*‖(0:ℂ)-a‖) * Real.exp (y/4) := by
    intro a ha
    have hra := root_norm_ge hf ha
    have hmul : (w-a)*(-w-a) = a*a + (y:ℂ)*(y:ℂ) := by
      dsimp [w]
      calc
        ((y:ℂ)*Complex.I-a)*(-((y:ℂ)*Complex.I)-a) =
            a*a - ((y:ℂ)*(y:ℂ))*(Complex.I*Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [← norm_mul, hmul, zero_sub, norm_neg]
    calc
      ‖a*a+(y:ℂ)*(y:ℂ)‖ ≤ ‖a*a‖ + ‖(y:ℂ)*(y:ℂ)‖ := norm_add_le _ _
      _ = ‖a‖*‖a‖+y*y := by simp [abs_of_pos hy]
      _ ≤ ‖a‖*‖a‖*(1+y/4) := by
        have hsq : r*r ≤ ‖a‖*‖a‖ := by nlinarith [norm_nonneg a]
        dsimp [y] at *
        nlinarith [mul_le_mul_of_nonneg_right hsq (show 0≤r*r by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y/4)])
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have H := norm_eval_pair_compare p w (-w) 0 (Real.exp (y/4)) hroot
  have H0 : ‖p.eval (0:ℂ)‖ ≤ 1 := by simpa using hb 0 (by constructor <;> norm_num)
  have Hsq : ‖p.eval (0:ℂ)‖ * ‖p.eval (0:ℂ)‖ ≤ 1 := by
    simpa using mul_le_mul H0 H0 (norm_nonneg (p.eval (0:ℂ))) zero_le_one
  change ‖p.eval w‖ * ‖p.eval (-w)‖ ≤ Real.exp ((n:ℝ)*y/4)
  calc
    ‖p.eval w‖ * ‖p.eval (-w)‖ ≤
      ‖p.eval (0:ℂ)‖ * ‖p.eval (0:ℂ)‖ * Real.exp (y/4)^p.natDegree := H
    _ ≤ 1 * Real.exp (y/4)^p.natDegree :=
      mul_le_mul_of_nonneg_right Hsq (by positivity)
    _ = Real.exp ((p.natDegree:ℝ)*(y/4)) := by rw [one_mul, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh : (p.natDegree:ℝ) ≤ n := by exact_mod_cast hdeg
      nlinarith [mul_le_mul_of_nonneg_right hh hy.le]

theorem central_point_defect (p : ℂ[X]) (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hdeg : p.natDegree ≤ n)
    (hb : Bounded p) (hf : ZeroFree p r) :
    ∃ w : ℂ, (w = ((r*r/4:ℝ):ℂ)*Complex.I ∨ w = -(((r*r/4:ℝ):ℂ)*Complex.I)) ∧
      ‖p.eval w‖ ≤ Real.exp ((n:ℝ)*(r*r/4)/8) := by
  let y : ℝ := r*r/4
  let w : ℂ := (y:ℂ)*Complex.I
  have H := central_pair_defect p n hr hdeg hb hf
  by_cases hw : ‖p.eval w‖ ≤ Real.exp ((n:ℝ)*y/8)
  · exact ⟨w, Or.inl rfl, hw⟩
  · refine ⟨-w, Or.inr rfl, ?_⟩
    change ‖p.eval (-w)‖ ≤ Real.exp ((n:ℝ)*y/8)
    by_contra! h
    have hh1 := mul_lt_mul_of_pos_right (lt_of_not_ge hw) (Real.exp_pos ((n:ℝ)*y/8))
    have hh2 := mul_lt_mul_of_pos_left h (lt_trans (Real.exp_pos _) (lt_of_not_ge hw))
    have hh := hh1.trans hh2
    have he : Real.exp ((n:ℝ)*y/8) * Real.exp ((n:ℝ)*y/8) =
        Real.exp ((n:ℝ)*y/4) := by rw [← Real.exp_add]; congr 1; ring
    rw [he] at hh
    exact (not_lt_of_ge H) hh

theorem nearby_eval_defect (p : ℂ[X]) (n : ℕ) {r : ℝ} {w z : ℂ}
    (hr : 0 < r) (hdeg : p.natDegree ≤ n) (hf : ZeroFree p r)
    (hw : ‖w‖ ≤ r/2) :
    ‖p.eval z‖ ≤ ‖p.eval w‖ * Real.exp ((n:ℝ)*(2*‖z-w‖/r)) := by
  have H : ∀ a ∈ p.roots, ‖z-a‖ ≤ ‖w-a‖*Real.exp (2*‖z-w‖/r) := by
    intro a ha
    have hroot := root_norm_ge hf ha
    have ha' : r/2 ≤ ‖w-a‖ := by
      have h := norm_add_le (a-w) w
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith
    have htri : ‖z-a‖ ≤ ‖z-w‖+‖w-a‖ := by
      have he : z-w+(w-a)=z-a := by ring
      rw [← he]
      exact norm_add_le _ _
    have h := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2*‖z-w‖/r by positivity)
    have hcancel : (r/2)*(2*‖z-w‖/r) = ‖z-w‖ := by field_simp
    rw [hcancel] at h
    calc
      ‖z-a‖ ≤ ‖z-w‖+‖w-a‖ := htri
      _ ≤ ‖w-a‖*(1+2*‖z-w‖/r) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2*‖z-w‖/r)])
        (norm_nonneg _)
  have H' := norm_eval_compare p z w _ H
  rw [← Real.exp_nat_mul] at H'
  refine H'.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply Real.exp_le_exp.mpr
  have hh : (p.natDegree:ℝ) ≤ n := by exact_mod_cast hdeg
  exact mul_le_mul_of_nonneg_right hh (by positivity)

/-- A zero-free disc produces an exponential defect on a fixed neighborhood
of at least one of the two imaginary points ±i r²/4. -/
theorem root_neighborhood_defect (p : ℂ[X]) (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hdeg : p.natDegree ≤ n)
    (hb : Bounded p) (hf : ZeroFree p r) :
    ∃ w : ℂ, (w = ((r*r/4:ℝ):ℂ)*Complex.I ∨ w = -(((r*r/4:ℝ):ℂ)*Complex.I)) ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ Real.exp ((n:ℝ)*(r*r/4/8 + 2*‖z-w‖/r)) := by
  obtain ⟨w, hsign, hcentral⟩ := central_point_defect p n hr hdeg hb hf
  refine ⟨w, hsign, fun z => ?_⟩
  have hw : ‖w‖ ≤ r/2 := by
    rcases hsign with h | h <;> rw [h]
    · rw [norm_imag_mul, abs_of_pos (by positivity)]
      nlinarith
    · rw [norm_neg, norm_imag_mul, abs_of_pos (by positivity)]
      nlinarith
  calc
    ‖p.eval z‖ ≤ ‖p.eval w‖ * Real.exp ((n:ℝ)*(2*‖z-w‖/r)) :=
      nearby_eval_defect p n hr hdeg hf hw
    _ ≤ Real.exp ((n:ℝ)*(r*r/4)/8) * Real.exp ((n:ℝ)*(2*‖z-w‖/r)) :=
      mul_le_mul_of_nonneg_right hcentral (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end MarkovGap
