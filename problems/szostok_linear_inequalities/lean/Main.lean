module

public import Mathlib

/-!
# Szostok's conjecture on linear functional inequalities

T. Szostok, *Remark (Open problem on linear functional inequalities)*, in: Report of Meeting, The
Twentieth Debrecen–Katowice Winter Seminar, Ann. Math. Sil. 34 (2020).
-/

@[expose] public section

namespace SzostokInequality

open Finset fwdDiff

/-! ### Rational levels and the steep functions -/

/-- `x` is a multiple of `1 / n!`. -/
def InGrid (n : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, x * (n.factorial : ℚ) = k

lemma InGrid.sub {n : ℕ} {x y : ℚ} (hx : InGrid n x) (hy : InGrid n y) : InGrid n (x - y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  exact ⟨k - l, by push_cast; rw [sub_mul, hk, hl]⟩

lemma InGrid.nat_mul {n : ℕ} {x : ℚ} (hx : InGrid n x) (m : ℕ) : InGrid n (m * x) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨m * k, by push_cast; rw [mul_assoc, hk]⟩

lemma InGrid.mono {m n : ℕ} (hmn : m ≤ n) {x : ℚ} (hx : InGrid m x) : InGrid n x := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmn
  exact ⟨k * c, by rw [hc]; push_cast; rw [← mul_assoc, hk]⟩

lemma exists_inGrid (x : ℚ) : ∃ n, InGrid n x := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial x.den_pos le_rfl
  refine ⟨x.den, x.num * c, ?_⟩
  rw [hc]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

open Classical in
/-- The least `n` such that `x` is a multiple of `1 / n!`. -/
noncomputable def level (x : ℚ) : ℕ := Nat.find (exists_inGrid x)

lemma inGrid_level (x : ℚ) : InGrid (level x) x := by
  classical exact Nat.find_spec (exists_inGrid x)

lemma level_le {n : ℕ} {x : ℚ} (h : InGrid n x) : level x ≤ n := by
  classical exact Nat.find_min' (exists_inGrid x) h

/-- A function that grows with slope at least `c` and is nondecreasing in `c`. -/
noncomputable def steep (c x : ℝ) : ℝ := ⨅ s : Set.Ici c, ((s : ℝ) * x + (s : ℝ) ^ 2 / 4)

lemma steep_le {c s : ℝ} (hs : c ≤ s) (x : ℝ) : steep c x ≤ s * x + s ^ 2 / 4 := by
  refine ciInf_le (f := fun s : Set.Ici c ↦ (s : ℝ) * x + (s : ℝ) ^ 2 / 4) ⟨-x ^ 2, ?_⟩ ⟨s, hs⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  nlinarith [sq_nonneg (x + (t : ℝ) / 2)]

lemma le_steep {c x b : ℝ} (h : ∀ s, c ≤ s → b ≤ s * x + s ^ 2 / 4) : b ≤ steep c x :=
  le_ciInf fun s ↦ h s s.2

lemma steep_mono {c c' : ℝ} (h : c ≤ c') (x : ℝ) : steep c x ≤ steep c' x :=
  le_steep fun _ hs ↦ steep_le (h.trans hs) x

lemma steep_add_le {c z y : ℝ} (h : z ≤ y) : steep c z + c * (y - z) ≤ steep c y :=
  le_steep fun s hs ↦ by
    nlinarith [steep_le hs z, mul_le_mul_of_nonneg_right hs (sub_nonneg.2 h)]

lemma le_steep_of_neg_one_le {c x : ℝ} (hc : 8 ≤ c) (hx : -1 ≤ x) : c ≤ steep c x :=
  le_steep fun s hs ↦ by nlinarith

/-- The function on the rationals: at level `n` it grows with slope at least `n! * L`. -/
noncomputable def wild (L : ℝ) (x : ℚ) : ℝ :=
  Real.exp (steep ((level x).factorial * L) x)

lemma wild_pos (L : ℝ) (x : ℚ) : 0 < wild L x := Real.exp_pos _

/-- A point of the highest level dominates all points of the same grid to its left. -/
lemma wild_le {L : ℝ} (hL : 0 ≤ L) {z y : ℚ} (hz : InGrid (level y) z) (hzy : z < y) :
    wild L z ≤ Real.exp (-L) * wild L y := by
  rw [wild, wild, ← Real.exp_add, Real.exp_le_exp]
  have h1 := steep_mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ).2 (Nat.factorial_le (level_le hz))) hL) (z : ℝ)
  have h2 := steep_add_le (c := (level y).factorial * L)
    (show (z : ℝ) ≤ y by exact_mod_cast hzy.le)
  have h3 : (1 : ℚ) ≤ (y - z) * (level y).factorial := by
    obtain ⟨k, hk⟩ := (inGrid_level y).sub hz
    have hpos : (0 : ℚ) < (y - z) * (level y).factorial :=
      mul_pos (sub_pos.2 hzy) (by exact_mod_cast Nat.factorial_pos _)
    rw [hk] at hpos ⊢
    exact_mod_cast hpos
  have h4 : (1 : ℝ) ≤ (y - z) * (level y).factorial := by exact_mod_cast h3
  nlinarith [mul_le_mul_of_nonneg_right h4 hL]

/-- Every inequality whose two last coefficients are at least one is satisfied by `wild L`
if `L` is large. -/
theorem sum_wild_nonneg {L : ℝ} (hL : 0 ≤ L) {d : ℕ} {a : ℕ → ℝ} (h0 : 1 ≤ a d)
    (h1 : 1 ≤ a (d + 1)) (ha : ∑ j ∈ range (d + 2), |a j| ≤ Real.exp L) (x : ℚ) {h : ℚ}
    (hh : 0 < h) : 0 ≤ ∑ j ∈ range (d + 2), a j * wild L (x + j * h) := by
  -- the index of a point of the highest level
  obtain ⟨t, ht, hat, hgrid, hright⟩ : ∃ t ∈ range (d + 2), 1 ≤ a t ∧
      (∀ j ∈ range (d + 2), InGrid (level (x + t * h)) (x + j * h)) ∧
      ∀ j ∈ range (d + 2), t < j → 0 ≤ a j := by
    have key : ∀ n, InGrid n (x + (d : ℕ) * h) → InGrid n (x + (d + 1 : ℕ) * h) →
        ∀ j ∈ range (d + 2), InGrid n (x + j * h) := by
      intro n h2 h3 j hj
      have hh' : InGrid n h := by
        have := h3.sub h2
        rwa [show x + (d + 1 : ℕ) * h - (x + (d : ℕ) * h) = h by push_cast; ring] at this
      have hj' : j ≤ d + 1 := by have := mem_range.1 hj; omega
      have := h3.sub (hh'.nat_mul (d + 1 - j))
      rwa [show x + (d + 1 : ℕ) * h - ((d + 1 - j : ℕ) : ℚ) * h = x + j * h by
        rw [Nat.cast_sub hj']; ring] at this
    rcases le_total (level (x + (d : ℕ) * h)) (level (x + (d + 1 : ℕ) * h)) with hle | hle
    · exact ⟨d + 1, by simp, h1, key _ ((inGrid_level _).mono hle) (inGrid_level _),
        fun j hj hlt ↦ by have := mem_range.1 hj; omega⟩
    · refine ⟨d, by simp, h0, key _ (inGrid_level _) ((inGrid_level _).mono hle),
        fun j hj hlt ↦ ?_⟩
      obtain rfl : j = d + 1 := by have := mem_range.1 hj; omega
      linarith
  set y := x + t * h with hy
  have hterm : ∀ j ∈ range (d + 2),
      (if j = t then wild L y else 0) - |a j| * (Real.exp (-L) * wild L y)
        ≤ a j * wild L (x + j * h) := by
    intro j hj
    have hp : 0 ≤ |a j| * (Real.exp (-L) * wild L y) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (wild_pos _ _).le)
    rcases lt_trichotomy j t with hlt | rfl | hlt
    · rw [ite_eq_right hlt.ne]
      have hw := wild_le hL (hgrid j hj)
        (by rw [hy]; have : (j : ℚ) < t := by exact_mod_cast hlt
            nlinarith)
      have h5 := mul_le_mul_of_nonneg_left hw (abs_nonneg (a j))
      have h6 := mul_le_mul_of_nonneg_right (neg_abs_le (a j)) (wild_pos L (x + j * h)).le
      linarith
    · rw [ite_eq_left rfl]
      nlinarith [mul_le_mul_of_nonneg_right hat (wild_pos L y).le]
    · rw [ite_eq_right hlt.ne']
      have := mul_nonneg (hright j hj hlt) (wild_pos L (x + j * h)).le
      linarith
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_sub_distrib, sum_ite_eq' (range (d + 2)) t, ite_eq_left ht, ← sum_mul]
  have h7 := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (Real.exp_pos (-L)).le (wild_pos L y).le)
  rw [← mul_assoc (Real.exp L), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h7
  linarith

/-! ### The inequality -/

/-- The inequality (1) of the source at the points `x`, `y`. -/
def Holds {n : ℕ} (a α : Fin n → ℝ) (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  0 ≤ ∑ i, a i * f (α i * x + (1 - α i) * y)

/-- Coefficients of `(w ^ 2 - 1) ^ K * (w + 1)`. -/
def coeff (K j : ℕ) : ℝ := (-1) ^ (K - j / 2) * (K.choose (j / 2) : ℝ)

/-- The weights `1 - j / (2 K + 1)`. -/
def weight (K j : ℕ) : ℚ := 1 - j / (2 * K + 1)

lemma sum_range_two_mul (φ : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), φ j = ∑ i ∈ range m, (φ (2 * i) + φ (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, add_assoc]

/-- The sum is `Δ_{2h}^K f(x) + Δ_{2h}^K f(x + h)`. -/
lemma sum_coeff (K : ℕ) (f : ℝ → ℝ) (x h : ℝ) :
    ∑ j ∈ range (2 * K + 2), coeff K j * f (x + j * h)
      = (Δ_[2 * h])^[K] f x + (Δ_[2 * h])^[K] f (x + h) := by
  rw [show 2 * K + 2 = 2 * (K + 1) by ring, sum_range_two_mul, fwdDiff_iter_eq_sum_shift,
    fwdDiff_iter_eq_sum_shift, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : 2 * i / 2 = i := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [coeff, h1, h2, nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  rw [show x + 2 * (i : ℝ) * h = x + i * (2 * h) by ring,
    show x + (2 * (i : ℝ) + 1) * h = x + h + i * (2 * h) by ring]

lemma holds_iff (K : ℕ) (f : ℝ → ℝ) (x y : ℝ) :
    Holds (fun j : Fin (2 * K + 2) ↦ coeff K j) (fun j ↦ (weight K j : ℝ)) f x y ↔
      0 ≤ (Δ_[2 * ((y - x) / (2 * K + 1))])^[K] f x
        + (Δ_[2 * ((y - x) / (2 * K + 1))])^[K] f (x + (y - x) / (2 * K + 1)) := by
  rw [← sum_coeff, Holds, ← Fin.sum_univ_eq_sum_range
    (fun j ↦ coeff K j * f (x + j * ((y - x) / (2 * K + 1))))]
  have hK : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  have : ∀ j : ℕ, (weight K j : ℝ) * x + (1 - (weight K j : ℝ)) * y
      = x + j * ((y - x) / (2 * K + 1)) := by
    intro j
    rw [weight]
    push_cast
    field_simp
    ring
  simp only [this]

lemma weight_mem (K : ℕ) (j : Fin (2 * K + 2)) : 0 ≤ weight K j ∧ weight K j ≤ 1 := by
  have hK : (0 : ℚ) < 2 * K + 1 := by positivity
  have hj : (j : ℚ) ≤ 2 * K + 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  constructor
  · rw [weight, sub_nonneg, div_le_one hK]; exact hj
  · rw [weight, sub_le_self_iff]; positivity

/-! ### Continuous solutions -/

lemma fwdDiff_iter_nat_mul_nonneg {h : ℝ} (K : ℕ) : ∀ {u : ℝ → ℝ}, (∀ x, 0 ≤ (Δ_[h])^[K] u x) →
    ∀ (n : ℕ) x, 0 ≤ (Δ_[n * h])^[K] u x := by
  induction K with
  | zero => intro u hu n x; exact hu x
  | succ K ih =>
    intro u hu n x
    have hcomm : Function.Commute (Δ_[(n * h : ℝ)] : (ℝ → ℝ) → ℝ → ℝ) (Δ_[h]) := by
      intro v
      funext z
      simp only [fwdDiff]
      rw [show z + h + n * h = z + n * h + h by ring]
      ring
    have h1 : ∀ z, 0 ≤ Δ_[h] ((Δ_[n * h])^[K] u) z := by
      intro z
      have := ih (u := Δ_[h] u) (fun w ↦ by simpa [Function.iterate_succ_apply] using hu w) n z
      rwa [(hcomm.iterate_left K) u] at this
    rw [Function.iterate_succ_apply']
    set v := (Δ_[n * h])^[K] u
    have h2 : ∀ m : ℕ, v x ≤ v (x + m * h) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have := h1 (x + m * h)
        rw [fwdDiff, sub_nonneg] at this
        refine ihm.trans (this.trans_eq ?_)
        congr 1
        push_cast
        ring
    simpa [fwdDiff] using h2 n

/-- If the inequality holds for all steps `H / (2 (n + 1))`, then a continuous `f` satisfies
`Δ_H^K f ≥ 0`. -/
lemma fwdDiff_nonneg_of_continuous {K : ℕ} {f : ℝ → ℝ} (hf : Continuous f) {H : ℝ}
    (hyp : ∀ (n : ℕ) x, 0 ≤ (Δ_[2 * (H / (2 * (n + 1)))])^[K] f x
      + (Δ_[2 * (H / (2 * (n + 1)))])^[K] f (x + H / (2 * (n + 1)))) (x : ℝ) :
    0 ≤ (Δ_[H])^[K] f x := by
  have hcont : Continuous ((Δ_[H])^[K] f) := by
    have : (Δ_[H])^[K] f = fun y ↦ ∑ k ∈ range (K + 1),
        ((-1 : ℤ) ^ (K - k) * K.choose k) • f (y + k • H) :=
      funext fun y ↦ fwdDiff_iter_eq_sum_shift ..
    rw [this]
    fun_prop
  have hstep : ∀ n : ℕ, 0 ≤ (Δ_[H])^[K] f x + (Δ_[H])^[K] f (x + H / (2 * (n + 1))) := by
    intro n
    set t := H / (2 * ((n : ℝ) + 1)) with ht
    have h1 : ∀ z, 0 ≤ (Δ_[2 * t])^[K] (f + fun y ↦ f (y + t)) z := by
      intro z
      rw [fwdDiff_iter_add, Pi.add_apply, fwdDiff_iter_comp_add]
      exact hyp n z
    have h2 := fwdDiff_iter_nat_mul_nonneg K h1 (n + 1) x
    rw [fwdDiff_iter_add, Pi.add_apply, fwdDiff_iter_comp_add] at h2
    have h3 : ((n + 1 : ℕ) : ℝ) * (2 * t) = H := by
      rw [ht]; push_cast; field_simp
    rwa [h3] at h2
  have hlim : Filter.Tendsto (fun n : ℕ ↦ x + H / (2 * ((n : ℝ) + 1))) Filter.atTop (nhds x) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (H / 2)
    have h4 := this.const_add x
    rw [mul_zero, add_zero] at h4
    refine h4.congr fun n ↦ ?_
    field_simp
  have := ge_of_tendsto' ((hcont.tendsto x).comp hlim |>.const_add ((Δ_[H])^[K] f x)) hstep
  linarith

/-! ### The counterexample on the line -/

/-- A rational-linear projection of the line onto the rationals. -/
lemma exists_projection : ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  exact ⟨p, fun q ↦ by simpa using LinearMap.congr_fun hp q⟩

lemma coeff_reflect {K : ℕ} (hK : Even K) {j : ℕ} (hj : j < 2 * K + 2) :
    coeff K (2 * K + 1 - j) = coeff K j := by
  have h1 : (2 * K + 1 - j) / 2 = K - j / 2 := by omega
  have h2 : j / 2 ≤ K := by omega
  rw [coeff, coeff, h1, Nat.choose_symm h2, Nat.sub_sub_self h2]
  congr 1
  obtain ⟨m, hm⟩ := hK
  rcases Nat.even_or_odd (j / 2) with h | h
  · rw [h.neg_one_pow, ((Nat.even_sub h2).2 (iff_of_true ⟨m, hm⟩ h)).neg_one_pow]
  · have : Odd (K - j / 2) := by
      obtain ⟨l, hl⟩ := h
      exact ⟨m - l - 1, by omega⟩
    rw [h.neg_one_pow, this.neg_one_pow]

/-- For even `K` the inequality holds for `wild L` on the rationals, for steps of both signs. -/
lemma sum_coeff_wild_nonneg {K : ℕ} (hK : Even K) (hK0 : K ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (ha : ∑ j ∈ range (2 * K + 2), |coeff K j| ≤ Real.exp L) (x h : ℚ) :
    0 ≤ ∑ j ∈ range (2 * K + 2), coeff K j * wild L (x + j * h) := by
  have h0 : 1 ≤ coeff K (2 * K) := by simp [coeff]
  have h1 : 1 ≤ coeff K (2 * K + 1) := by
    simp [coeff, show (2 * K + 1) / 2 = K by omega]
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · rw [← sum_range_reflect]
    refine (sum_wild_nonneg hL h0 h1 ha (x + (2 * K + 1) * h) (neg_pos.2 hh)).trans_eq
      (sum_congr rfl fun j hj ↦ ?_)
    have hj' := mem_range.1 hj
    rw [show 2 * K + 2 - 1 - j = 2 * K + 1 - j by omega, coeff_reflect hK hj']
    congr 2
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · have := sum_coeff K (fun _ ↦ wild L x) 0 0
    rw [show K = (K - 1) + 1 by omega, Function.iterate_succ_apply, fwdDiff_const] at this
    simp only [mul_zero, add_zero]
    rw [show K - 1 + 1 = K by omega] at this
    rw [this]
    have h2 : (Δ_[(2 * 0 : ℝ)])^[K - 1] (fun _ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) :=
      Function.iterate_fixed (by simp) _
    rw [h2, add_zero]
  · exact sum_wild_nonneg hL h0 h1 ha x hh

/-- The difference of order `K` of `wild L` at `-K / m!, ..., -1 / m!, 0` is negative. -/
lemma exists_wild_diff_neg {K : ℕ} (hK : 1 ≤ K) {L : ℝ} (hL : 8 ≤ L)
    (h2 : (2 : ℝ) ^ (K + 1) ≤ Real.exp L) : ∃ h : ℚ, 0 < h ∧
    ∑ i ∈ range (K + 1), (-1 : ℝ) ^ (K - i) * K.choose i * wild L (-K * h + i * h) < 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log (2 * wild L 0))
  have hm0 : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  set h : ℚ := 1 / m.factorial with hh
  have hpos : 0 < h := by positivity
  refine ⟨h, hpos, ?_⟩
  set W := wild L (-h) with hW
  have hWpos : 0 < W := wild_pos _ _
  have hgrid := inGrid_level (-h)
  have hlev : m.factorial ≤ (level (-h)).factorial := by
    obtain ⟨k, hk⟩ := hgrid
    have h3 : ((level (-h)).factorial : ℚ) = (-k : ℤ) * m.factorial := by
      push_cast; rw [← hk, hh]; field_simp
    have h4 : ((level (-h)).factorial : ℤ) = -k * m.factorial := by exact_mod_cast h3
    exact Nat.le_of_dvd (Nat.factorial_pos _)
      (Int.natCast_dvd_natCast.1 ⟨-k, by rw [h4]; ring⟩)
  have hWbig : 2 * wild L 0 < W := by
    rw [hW, wild.eq_1 L (-h), ← Real.log_lt_iff_lt_exp (mul_pos two_pos (wild_pos _ _))]
    have h5 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h6 : (m.factorial : ℝ) ≤ (level (-h)).factorial := by exact_mod_cast hlev
    have h7 : (m : ℝ) ≤ m.factorial := by exact_mod_cast Nat.self_le_factorial m
    have h8 : (-1 : ℝ) ≤ ((-h : ℚ) : ℝ) := by
      have : h ≤ 1 := by
        rw [hh, div_le_one hm0]; exact_mod_cast Nat.factorial_pos m
      exact_mod_cast neg_le_neg this
    have h9 := le_steep_of_neg_one_le (c := (level (-h)).factorial * L) (by nlinarith) h8
    nlinarith
  have hterm : ∀ i ∈ range (K + 1),
      (-1 : ℝ) ^ (K - i) * K.choose i * wild L (-K * h + i * h) ≤
        (if i = K then wild L 0 else 0) - (if i = K - 1 then W else 0)
          + K.choose i * (Real.exp (-L) * W) := by
    intro i hi
    have hi' : i ≤ K := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hp : 0 ≤ (K.choose i : ℝ) * (Real.exp (-L) * W) := by positivity
    rcases Nat.lt_trichotomy i (K - 1) with h3 | h3 | h3
    · rw [ite_eq_right (by omega), ite_eq_right h3.ne]
      have hlt : -(K : ℚ) * h + i * h < -h := by
        have : (i : ℚ) + 1 < K := by exact_mod_cast (by omega : i + 1 < K)
        nlinarith
      have hg : InGrid (level (-h)) (-(K : ℚ) * h + i * h) := by
        have := hgrid.nat_mul (K - i)
        rwa [Nat.cast_sub hi', show ((K : ℚ) - i) * -h = -K * h + i * h by ring] at this
      have h4 := wild_le (by linarith : (0 : ℝ) ≤ L) hg hlt
      have h5 : (-1 : ℝ) ^ (K - i) * K.choose i ≤ K.choose i := by
        have h6 : (-1 : ℝ) ^ (K - i) ≤ 1 := by
          rcases neg_one_pow_eq_or ℝ (K - i) with h | h <;> simp [h]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) h6
      have h7 := mul_le_mul_of_nonneg_right h5 (wild_pos L (-K * h + i * h)).le
      have h8 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (K.choose i))
      linarith
    · subst h3
      rw [ite_eq_right (by omega), ite_eq_left rfl, show K - (K - 1) = 1 by omega,
        Nat.cast_sub hK, show -(K : ℚ) * h + (K - (1 : ℕ)) * h = -h by push_cast; ring, ← hW]
      have h4 : (1 : ℝ) ≤ K.choose (K - 1) := by
        exact_mod_cast Nat.choose_pos (Nat.sub_le K 1)
      nlinarith [mul_le_mul_of_nonneg_right h4 hWpos.le]
    · obtain rfl : i = K := by omega
      rw [ite_eq_left rfl, ite_eq_right (by omega), show -(i : ℚ) * h + i * h = 0 by ring]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul] at hp ⊢
      linarith
  refine (sum_le_sum hterm).trans_lt ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' (range (K + 1)) K,
    sum_ite_eq' (range (K + 1)) (K - 1), ite_eq_left (by simp), ite_eq_left (by simp),
    ← sum_mul]
  have h3 : ∑ i ∈ range (K + 1), (K.choose i : ℝ) = 2 ^ K := by
    exact_mod_cast Nat.sum_range_choose K
  have h4 : (2 : ℝ) ^ (K + 1) * Real.exp (-L) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-L)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  rw [h3]
  have h5 := mul_le_mul_of_nonneg_right h4 hWpos.le
  rw [pow_succ] at h5
  nlinarith

/-- For even `K ≥ 2` there is a function that satisfies the inequality of order `K` for all
`x`, `y`, although one of its differences of order `K` is negative. -/
theorem exists_wild_solution {K : ℕ} (hK : Even K) (hK0 : K ≠ 0) : ∃ f : ℝ → ℝ,
    (∀ x y, Holds (fun j : Fin (2 * K + 2) ↦ coeff K j) (fun j ↦ (weight K j : ℝ)) f x y) ∧
    ∃ x h, 0 < h ∧ (Δ_[h])^[K] f x < 0 := by
  obtain ⟨p, hp⟩ := exists_projection
  have hS : 0 ≤ ∑ j ∈ range (2 * K + 2), |coeff K j| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  set L : ℝ := 8 + ∑ j ∈ range (2 * K + 2), |coeff K j| + 2 ^ (K + 1) with hL
  have hexp := Real.add_one_le_exp L
  refine ⟨fun x ↦ wild L (p x), fun x y ↦ ?_, ?_⟩
  · rw [holds_iff, ← sum_coeff]
    have := sum_coeff_wild_nonneg hK hK0 (by linarith : 0 ≤ L) (by linarith) (p x)
      (p ((y - x) / (2 * K + 1)))
    refine this.trans_eq (sum_congr rfl fun j _ ↦ ?_)
    rw [map_add, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  · obtain ⟨h, hh, hneg⟩ := exists_wild_diff_neg (Nat.one_le_iff_ne_zero.2 hK0)
      (by linarith : 8 ≤ L) (by linarith)
    refine ⟨((-K * h : ℚ) : ℝ), (h : ℝ), by exact_mod_cast hh, ?_⟩
    rw [fwdDiff_iter_eq_sum_shift]
    refine lt_of_eq_of_lt (sum_congr rfl fun i _ ↦ ?_) hneg
    rw [map_add, map_nsmul, hp, hp, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

/-! ### Headline statements -/

/-- Convexity of order `k` for continuous functions: all differences `Δ_h^{k+1} f` with `h ≥ 0`
are nonnegative. -/
def KConvex (k : ℕ) (f : ℝ → ℝ) : Prop := ∀ x h, 0 ≤ h → 0 ≤ (Δ_[h])^[k + 1] f x

/-- The continuous solutions of the inequality of even order `K = k + 1` are the continuous
`k`-convex functions. -/
theorem continuous_solutions {k : ℕ} (hk : Odd k) {f : ℝ → ℝ} (hf : Continuous f) :
    (∀ x y, Holds (fun j : Fin (2 * (k + 1) + 2) ↦ coeff (k + 1) j)
      (fun j ↦ (weight (k + 1) j : ℝ)) f x y) ↔ KConvex k f := by
  constructor
  · intro H x h _
    refine fwdDiff_nonneg_of_continuous hf (fun n z ↦ ?_) x
    have h1 := (holds_iff (k + 1) f z
      (z + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (h / (2 * (n + 1))))).1 (H _ _)
    rwa [show (z + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (h / (2 * (n + 1))) - z)
      / (2 * ((k + 1 : ℕ) : ℝ) + 1) = h / (2 * (n + 1)) by field_simp; ring] at h1
  · intro H x y
    rw [holds_iff]
    have hall : ∀ h z, 0 ≤ (Δ_[h])^[k + 1] f z := by
      intro h z
      rcases le_total 0 h with hh | hh
      · exact H z h hh
      · have h1 := H (z + (k + 1 : ℕ) * h) (-h) (neg_nonneg.2 hh)
        rw [fwdDiff_iter_eq_sum_shift, ← sum_range_reflect] at h1
        rw [fwdDiff_iter_eq_sum_shift]
        refine h1.trans_eq (sum_congr rfl fun i hi ↦ ?_)
        have hi' : i ≤ k + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have h2 : (-1 : ℤ) ^ (k + 1 - (k + 1 - i)) = (-1) ^ (k + 1 - i) := by
          obtain ⟨m, hm⟩ := hk
          rw [Nat.sub_sub_self hi']
          rcases Nat.even_or_odd i with h | h
          · have : Even (k + 1 - i) := by obtain ⟨l, hl⟩ := h; exact ⟨m + 1 - l, by omega⟩
            rw [h.neg_one_pow, this.neg_one_pow]
          · have : Odd (k + 1 - i) := by obtain ⟨l, hl⟩ := h; exact ⟨m - l, by omega⟩
            rw [h.neg_one_pow, this.neg_one_pow]
        rw [show k + 1 + 1 - 1 - i = k + 1 - i by omega, h2, Nat.choose_symm hi']
        congr 2
        rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hi']
        ring
    exact add_nonneg (hall _ _) (hall _ _)

/-- **Szostok's conjecture is false for every odd `k`.** -/
theorem szostok_conjecture_false {k : ℕ} (hk : Odd k) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (α : Fin n → ℚ), (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
      (∀ f : ℝ → ℝ, Continuous f →
        ((∀ x y, Holds a (fun i ↦ (α i : ℝ)) f x y) ↔ KConvex k f)) ∧
      ∃ f : ℝ → ℝ, (∀ x y, Holds a (fun i ↦ (α i : ℝ)) f x y) ∧ ∃ x h, 0 < h ∧ (Δ_[h])^[k + 1] f x < 0 :=
  ⟨_, _, _, weight_mem (k + 1), fun _ hf ↦ continuous_solutions hk hf,
    exists_wild_solution hk.add_one (Nat.succ_ne_zero k)⟩

/-- For even `k` the hypothesis of the conjecture is never satisfied, even with real weights. -/
theorem no_inequality_of_even {k : ℕ} (hk : Even k) {n : ℕ} (a α : Fin n → ℝ) :
    ¬ ∀ f : ℝ → ℝ, Continuous f → ((∀ x y, Holds a α f x y) ↔ KConvex k f) := by
  intro H
  have hodd : Odd (k + 1) := hk.add_one
  have h1 : ∀ x : ℝ, (Δ_[(1 : ℝ)])^[k + 1] (fun x : ℝ ↦ x ^ (k + 1)) x = (k + 1).factorial := by
    intro x
    rw [fwdDiff_iter_eq_factorial]
    rfl
  have hpow : KConvex k fun x : ℝ ↦ x ^ (k + 1) := by
    intro x h hh
    rcases hh.eq_or_lt with rfl | hpos
    · rw [Function.iterate_succ_apply']
      simp [fwdDiff]
    · have h2 : (Δ_[h])^[k + 1] (fun x : ℝ ↦ x ^ (k + 1)) x
          = h ^ (k + 1) * (Δ_[(1 : ℝ)])^[k + 1] (fun x : ℝ ↦ x ^ (k + 1)) (x / h) := by
        rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [nsmul_eq_mul, zsmul_eq_mul]
        rw [show x + i * h = h * (x / h + i * 1) by field_simp, mul_pow]
        ring
      rw [h2, h1]
      positivity
  have hholds := (H _ (by fun_prop)).2 hpow
  have hneg : KConvex k fun x : ℝ ↦ -x ^ (k + 1) := by
    refine (H _ (by fun_prop)).1 fun x y ↦ ?_
    have h3 := hholds (-x) (-y)
    rw [Holds] at h3 ⊢
    refine h3.trans_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [show α i * -x + (1 - α i) * -y = -(α i * x + (1 - α i) * y) by ring, hodd.neg_pow]
  have h4 := hneg 0 1 zero_le_one
  have h5 : (fun x : ℝ ↦ -x ^ (k + 1)) = (-1 : ℝ) • fun x : ℝ ↦ x ^ (k + 1) := by
    funext x; simp
  rw [h5, fwdDiff_iter_const_smul, Pi.smul_apply, h1, smul_eq_mul] at h4
  have h6 : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  linarith

/-! ### The case `k = 1` -/

lemma kConvex_one_iff {f : ℝ → ℝ} (hf : Continuous f) : KConvex 1 f ↔ ConvexOn ℝ Set.univ f := by
  have hd : ∀ x h, (Δ_[h])^[1 + 1] f x = f (x + h + h) - 2 * f (x + h) + f x := by
    intro x h
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, fwdDiff]
    ring
  constructor
  · intro H
    refine LinearOrder.convexOn_of_lt convex_univ fun x _ y _ hxy a b ha hb hab ↦ ?_
    -- subtract the chord and look at the leftmost maximum
    set s := (f y - f x) / (y - x) with hs
    have hyx : y - x ≠ 0 := (sub_pos.2 hxy).ne'
    set g : ℝ → ℝ := fun z ↦ f z - (f x + s * (z - x)) with hg
    have hgc : Continuous g := by fun_prop
    have hgx : g x = 0 := by simp [hg]
    have hgy : g y = 0 := by simp only [hg, hs]; field_simp; ring
    have hmid : ∀ c h, 0 ≤ h → 2 * g c ≤ g (c - h) + g (c + h) := by
      intro c h hh
      have := H (c - h) h hh
      rw [hd, sub_add_cancel] at this
      simp only [hg]
      linarith
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hxy.le)
      hgc.continuousOn
    have hm0 : g m ≤ 0 := by
      by_contra! hpos
      have hcomp : IsCompact (Set.Icc x y ∩ g ⁻¹' {g m}) :=
        isCompact_Icc.inter_right (isClosed_singleton.preimage hgc)
      obtain ⟨c, ⟨hc, hcm⟩, hleast⟩ := hcomp.exists_isLeast ⟨m, hm, rfl⟩
      have hcm' : g c = g m := hcm
      have hcx : x < c := lt_of_le_of_ne hc.1 fun h ↦ by rw [← h, hgx] at hcm'; linarith
      have hcy : c < y := lt_of_le_of_ne hc.2 fun h ↦ by rw [h, hgy] at hcm'; linarith
      set δ := min (c - x) (y - c) with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
      have h1 : c - δ ∈ Set.Icc x y := ⟨by linarith [min_le_left (c - x) (y - c)], by linarith⟩
      have h2 : c + δ ∈ Set.Icc x y := ⟨by linarith, by linarith [min_le_right (c - x) (y - c)]⟩
      have h3 : g (c - δ) ≤ g m := hmax h1
      have h4 : g (c + δ) ≤ g m := hmax h2
      have h5 := hmid c δ hδ0.le
      have h6 : g (c - δ) = g m := by linarith
      have h7 := hleast ⟨h1, h6⟩
      linarith
    have hz : a * x + b * y ∈ Set.Icc x y := by
      obtain rfl : a = 1 - b := by linarith
      constructor <;> nlinarith
    have h8 : g (a * x + b * y) ≤ 0 := (hmax hz).trans hm0
    simp only [hg] at h8
    have h9 : s * (a * x + b * y - x) = b * (f y - f x) := by
      rw [show a * x + b * y - x = b * (y - x) by rw [show a = 1 - b by linarith]; ring, hs]
      field_simp
    simp only [smul_eq_mul]
    rw [h9] at h8
    rw [show a = 1 - b by linarith] at h8 ⊢
    linarith
  · intro H x h _
    rw [hd]
    have := H.2 (Set.mem_univ x) (Set.mem_univ (x + h + h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * x + 1 / 2 * (x + h + h) = x + h by ring] at this
    linarith

/-- The inequality of the case `k = 1`. -/
def SixPoint (f : ℝ → ℝ) : Prop := ∀ x y,
  2 * f ((3 * x + 2 * y) / 5) + 2 * f ((2 * x + 3 * y) / 5) ≤
    f x + f ((4 * x + y) / 5) + f ((x + 4 * y) / 5) + f y

/-- A continuous function satisfies the inequality `SixPoint` if and only if it is convex, but
there is a function that satisfies it and is not Jensen convex. -/
theorem six_point_inequality :
    (∀ f : ℝ → ℝ, Continuous f → (SixPoint f ↔ ConvexOn ℝ Set.univ f)) ∧
      ∃ f : ℝ → ℝ, SixPoint f ∧ ¬ ∀ x y, f ((x + y) / 2) ≤ (f x + f y) / 2 := by
  have key : ∀ f : ℝ → ℝ, SixPoint f ↔ ∀ x y, Holds (fun j : Fin (2 * (1 + 1) + 2) ↦
      coeff (1 + 1) j) (fun j ↦ (weight (1 + 1) j : ℝ)) f x y := by
    intro f
    refine forall₂_congr fun x y ↦ ?_
    have h : ∑ j : Fin (2 * (1 + 1) + 2), coeff (1 + 1) j *
        f ((weight (1 + 1) j : ℝ) * x + (1 - (weight (1 + 1) j : ℝ)) * y) =
        f x + f ((4 * x + y) / 5) + f ((x + 4 * y) / 5) + f y
          - (2 * f ((3 * x + 2 * y) / 5) + 2 * f ((2 * x + 3 * y) / 5)) := by
      have e : ∀ j : ℕ, (weight (1 + 1) j : ℝ) * x + (1 - (weight (1 + 1) j : ℝ)) * y
          = ((5 - j) * x + j * y) / 5 := by
        intro j; rw [weight]; push_cast; ring
      simp only [e]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ coeff (1 + 1) j * f (((5 - j) * x + j * y) / 5))]
      simp only [sum_range_succ, sum_range_zero, coeff]
      norm_num
      ring
    rw [Holds, h, sub_nonneg]
  constructor
  · intro f hf
    rw [key, continuous_solutions odd_one hf, kConvex_one_iff hf]
  · obtain ⟨f, hf, x, h, hh, hneg⟩ := exists_wild_solution (K := 1 + 1) (by decide) (by decide)
    refine ⟨f, (key f).2 hf, fun H ↦ ?_⟩
    have := H x (x + h + h)
    rw [show (x + (x + h + h)) / 2 = x + h by ring] at this
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, fwdDiff] at hneg
    linarith

end SzostokInequality
