module
public import problems.erdos_sigma_exponent_irrationality.lean.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.NumberTheory.Real.Irrational
@[expose] public section

namespace ErdosSigmaExponent

open Finset

/-- Literal positive-integer series of Erdős (1957), with the index n representing n+1. -/
noncomputable def series (t : ℕ) : ℝ :=
  ∑' n : ℕ, ((t : ℝ) ^ expn n)⁻¹

noncomputable def weightedCoeff (t k : ℕ) : ℝ :=
  (coeff k : ℝ) * ((t : ℝ)⁻¹) ^ k

/-- Tail after exponent m, normalized by t^m. Repeated exponents are counted with
their exact multiplicities. -/
noncomputable def tail (t m : ℕ) : ℝ :=
  ∑' j : ℕ, (coeff (m+j+1) : ℝ) * ((t : ℝ)⁻¹) ^ (j+1)

theorem inv_base_pos {t : ℕ} (ht : 1 < t) : 0 < (t : ℝ)⁻¹ := by
  have h : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  exact inv_pos.mpr h

theorem inv_base_lt_one {t : ℕ} (ht : 1 < t) : (t : ℝ)⁻¹ < 1 := by
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast ht)

theorem summable_series {t : ℕ} (ht : 1 < t) :
    Summable (fun n : ℕ => ((t : ℝ) ^ expn n)⁻¹) := by
  have hq := inv_base_pos ht
  have hq1 := inv_base_lt_one ht
  have hgeom := summable_geometric_of_norm_lt_one (show ‖(t : ℝ)⁻¹‖ < 1 by
    rwa [Real.norm_eq_abs, abs_of_pos hq])
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => ((t : ℝ)⁻¹)^n) (fun n => by positivity) _ hgeom
  intro n
  rw [← inv_pow]
  exact pow_le_pow_of_le_one hq.le hq1.le (Nat.le_of_lt (index_lt_expn n))

theorem summable_weightedCoeff {t : ℕ} (ht : 1 < t) : Summable (weightedCoeff t) := by
  have hq := inv_base_pos ht
  have hq1 := inv_base_lt_one ht
  have hh := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(t : ℝ)⁻¹‖ < 1 by
    rwa [Real.norm_eq_abs, abs_of_pos hq])
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => (n : ℝ)^1 * ((t : ℝ)⁻¹)^n)
      (fun n => by unfold weightedCoeff; positivity) _ hh
  intro n
  unfold weightedCoeff
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast coeff_le n) (pow_nonneg hq.le _)

private def fiberEquiv (k : ℕ) :
    {n : ℕ // expn n = k} ≃ ↑((range k).filter (fun n => expn n = k)) where
  toFun n := ⟨n.1, mem_filter.mpr ⟨mem_range.mpr (by have h := index_lt_expn n.1; have he := n.2; omega), n.2⟩⟩
  invFun n := ⟨n.1, (mem_filter.mp n.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem series_eq_coeff {t : ℕ} (ht : 1 < t) :
    series t = ∑' k, weightedCoeff t k := by
  classical
  let e := Equiv.sigmaFiberEquiv expn
  have hs : Summable (fun p : (k : ℕ) × {n : ℕ // expn n = k} =>
      ((t : ℝ) ^ expn (e p))⁻¹) :=
    (e.summable_iff (f := fun n : ℕ => ((t : ℝ)^expn n)⁻¹)).mpr (summable_series ht)
  calc
    series t = ∑' p : (k : ℕ) × {n : ℕ // expn n = k},
        ((t : ℝ)^expn (e p))⁻¹ := (e.tsum_eq _).symm
    _ = ∑' (k : ℕ) (n : {n : ℕ // expn n = k}), ((t : ℝ)^expn (e ⟨k,n⟩))⁻¹ :=
      hs.tsum_sigma
    _ = ∑' k, weightedCoeff t k := by
      apply tsum_congr
      intro k
      let F := (range k).filter (fun n => expn n = k)
      let : Fintype {n : ℕ // expn n = k} := Fintype.ofEquiv F (fiberEquiv k).symm
      have hn : Fintype.card {n : ℕ // expn n = k} = coeff k := by
        rw [Fintype.card_congr (fiberEquiv k), Fintype.card_coe]
        rfl
      rw [tsum_fintype]
      have he (n : {n : ℕ // expn n = k}) : ((t : ℝ)^expn (e ⟨k,n⟩))⁻¹ = ((t : ℝ)^k)⁻¹ := by
        change ((t : ℝ)^expn n.1)⁻¹ = _
        rw [n.2]
      simp_rw [he]
      rw [sum_const, card_univ, hn, nsmul_eq_mul, ← inv_pow]
      rfl

theorem normalized_term {t : ℕ} (ht : 1 < t) (m j : ℕ) :
    (t : ℝ)^m * weightedCoeff t (j + (m+1)) =
      (coeff (m+j+1) : ℝ) * ((t : ℝ)⁻¹)^(j+1) := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have he : j + (m+1) = m + (j+1) := by omega
  unfold weightedCoeff
  rw [he, pow_add, inv_pow (t : ℝ) m]
  have hc : (t : ℝ)^m * ((t : ℝ)^m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ht0)
  rw [show m + (j+1) = m+j+1 by omega]
  calc
    _ = (coeff (m+j+1) : ℝ) * ((t : ℝ)^m * ((t : ℝ)^m)⁻¹) * ((t : ℝ)⁻¹)^(j+1) := by ring
    _ = _ := by rw [hc, mul_one]

theorem summable_tail {t : ℕ} (ht : 1 < t) (m : ℕ) :
    Summable (fun j : ℕ => (coeff (m+j+1) : ℝ) * ((t : ℝ)⁻¹)^(j+1)) := by
  have hshift := (summable_nat_add_iff (m+1)).mpr (summable_weightedCoeff ht)
  have hh := hshift.mul_left ((t : ℝ)^m)
  exact hh.congr (normalized_term ht m)

theorem coeff_pos_expn (n : ℕ) : 0 < coeff (expn n) := by
  unfold coeff
  exact card_pos.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (index_lt_expn n), rfl⟩⟩

theorem tail_pos {t : ℕ} (ht : 1 < t) (m : ℕ) : 0 < tail t m := by
  let j := expn (m+1) - (m+1)
  have he : m+j+1 = expn (m+1) := by
    dsimp [j]; have := index_le_expn (m+1); omega
  have hc : 0 < (coeff (m+j+1) : ℝ) := by
    rw [he]
    exact_mod_cast coeff_pos_expn (m+1)
  have hv : 0 < (coeff (m+j+1) : ℝ) * ((t : ℝ)⁻¹)^(j+1) :=
    mul_pos hc (pow_pos (inv_base_pos ht) _)
  exact hv.trans_le ((summable_tail ht m).le_tsum j (fun _ _ => by positivity))

/-- The finite normalized prefix is an actual natural number. -/
def prefixInteger (t m : ℕ) : ℕ :=
  ∑ k ∈ range (m+1), coeff k * t^(m-k)

theorem series_tail_split {t : ℕ} (ht : 1 < t) (m : ℕ) :
    (t : ℝ)^m * series t = (prefixInteger t m : ℝ) + tail t m := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  rw [series_eq_coeff ht, ← (summable_weightedCoeff ht).sum_add_tsum_nat_add (m+1), mul_add]
  rw [mul_sum, ← tsum_mul_left]
  congr 1
  · unfold prefixInteger
    push_cast
    apply sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold weightedCoeff
    have hpow : (t : ℝ)^m = (t : ℝ)^(m-k) * (t : ℝ)^k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow, inv_pow]
    field_simp
  · unfold tail
    exact tsum_congr (normalized_term ht m)

/-- Rationality would give one fixed strictly positive lower bound for all normalized tails. -/
theorem rational_tail_lower_bound {t : ℕ} (ht : 1 < t)
    (hirr : ¬ Irrational (series t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ε ≤ tail t m := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
  have hb : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  refine ⟨(q.den : ℝ)⁻¹, inv_pos.mpr hb, ?_⟩
  intro m
  let z : ℤ := (t : ℤ)^m * q.num - (q.den : ℤ) * (prefixInteger t m : ℤ)
  have hz : (z : ℝ) = (q.den : ℝ) * tail t m := by
    have hs := series_tail_split ht m
    rw [hq, Rat.cast_def] at hs
    dsimp [z]
    push_cast
    have hh := congrArg (fun x : ℝ => x * (q.den : ℝ)) hs
    field_simp [hb.ne'] at hh
    nlinarith
  have hzpos : 0 < z := by
    have := mul_pos hb (tail_pos ht m)
    rw [← hz] at this
    exact_mod_cast this
  have hz1 : (1 : ℝ) ≤ z := by
    exact_mod_cast (by omega : 1 ≤ z)
  rw [hz] at hz1
  exact (inv_le_iff_one_le_mul₀ hb).mpr (by simpa only [mul_comm] using hz1)

end ErdosSigmaExponent
