module

public import problems.komornik_loreti_bernstein.lean.Rows
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Truncated powers of the cosine with eliminated nodes

`ker α C x l` is `cos (x - l) ^ (α - m) * ∏ sin (l - c)` for `|x - l| < π / 2`, where `c` runs over
the `m` points of `C` with `x - π / 2 < c`, and zero otherwise.  For `C = ∅` this is the
truncated power of the cosine.  The derivative of the quotient of two such functions is a
multiple of the function with one more eliminated node.
-/

@[expose] public section

namespace KomornikLoreti

open Set Real Filter
open scoped Topology

/-- The eliminated nodes that are not yet passed at `x`. -/
noncomputable def ahead (C : Finset ℝ) (x : ℝ) : Finset ℝ := C.filter fun c => x - π / 2 < c

/-- The truncated power of the cosine with eliminated nodes `C`. -/
noncomputable def ker (α : ℝ) (C : Finset ℝ) (x l : ℝ) : ℝ :=
  if |x - l| < π / 2 then
    cos (x - l) ^ (α - (ahead C x).card) * ∏ c ∈ ahead C x, sin (l - c) else 0

variable {α : ℝ} {C : Finset ℝ} {x l k : ℝ}

lemma ker_of_active (h : |x - l| < π / 2) :
    ker α C x l = cos (x - l) ^ (α - (ahead C x).card) * ∏ c ∈ ahead C x, sin (l - c) := ite_eq_left h

lemma ker_of_not_active (h : ¬ |x - l| < π / 2) : ker α C x l = 0 := ite_eq_right h

lemma cos_pos_of_active (h : |x - l| < π / 2) : 0 < cos (x - l) :=
  cos_pos_of_mem_Ioo (abs_lt.1 h)

lemma sin_pos_of_ahead (hC : ∀ c ∈ C, c < l) (h : |x - l| < π / 2) {c : ℝ} (hc : c ∈ ahead C x) :
    0 < sin (l - c) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
  have := (abs_lt.1 h).1
  exact sin_pos_of_pos_of_lt_pi (by linarith [hC c h1]) (by linarith)

lemma ker_pos (hC : ∀ c ∈ C, c < l) (h : |x - l| < π / 2) : 0 < ker α C x l := by
  rw [ker_of_active h]
  exact mul_pos (rpow_pos_of_pos (cos_pos_of_active h) _)
    (Finset.prod_pos fun c hc => sin_pos_of_ahead hC h hc)

lemma ker_nonneg (hC : ∀ c ∈ C, c < l) : 0 ≤ ker α C x l := by
  by_cases h : |x - l| < π / 2
  · exact (ker_pos hC h).le
  · exact (ker_of_not_active h).ge

/-- On the support, the kernel is a product of continuous factors. -/
lemma ker_eq_prod (h : |x - l| < π / 2) :
    ker α C x l = cos (x - l) ^ α *
      ∏ c ∈ C, if x - π / 2 < c then sin (l - c) / cos (x - l) else 1 := by
  have hc := cos_pos_of_active h
  rw [ker_of_active h, ← Finset.prod_filter, Finset.prod_div_distrib, Finset.prod_const,
    rpow_sub hc, rpow_natCast]
  simp only [ahead]
  ring

lemma continuousAt_ker_of_active (h : |x - l| < π / 2) : ContinuousAt (fun y => ker α C y l) x := by
  have hc := cos_pos_of_active h
  have hev : ∀ᶠ y in 𝓝 x, |y - l| < π / 2 :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
      continuousAt_const h
  refine ContinuousAt.congr ?_ (hev.mono fun y hy => (ker_eq_prod hy).symm)
  have hcos : ContinuousAt (fun y => cos (y - l)) x := by fun_prop
  refine (hcos.rpow_const (Or.inl hc.ne')).mul (tendsto_finsetProd _ fun c _ => ?_)
  have hq : ContinuousAt (fun y => sin (l - c) / cos (y - l)) x :=
    continuousAt_const.div hcos hc.ne'
  rcases lt_trichotomy (x - π / 2) c with h1 | h1 | h1
  · rw [ite_eq_left h1]
    refine Tendsto.congr' ?_ hq
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_lt
      (f := fun y : ℝ => y - π / 2) continuousAt_const h1] with y hy
    rw [ite_eq_left hy]
  · rw [ite_eq_right h1.not_lt]
    refine Tendsto.if' ?_ tendsto_const_nhds
    have : sin (l - c) / cos (x - l) = 1 := by
      rw [← h1, show l - (x - π / 2) = π / 2 - (x - l) by ring, sin_pi_div_two_sub,
        div_self hc.ne']
    rw [← this]
    exact hq
  · rw [ite_eq_right h1.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [continuousAt_const.eventually_lt
      (g := fun y : ℝ => y - π / 2) (by fun_prop) h1] with y hy
    rw [ite_eq_right hy.not_gt]

/-- Continuity also holds at points where the kernel vanishes, if the exponents are bounded below
by a positive number on the support near that point. -/
lemma continuousAt_ker_of_not_active (hC : ∀ c ∈ C, c < l) {ε : ℝ} (hε : 0 < ε)
    (h : ¬ |x - l| < π / 2)
    (hev : ∀ᶠ y in 𝓝 x, |y - l| < π / 2 → ε ≤ α - (ahead C y).card) :
    ContinuousAt (fun y => ker α C y l) x := by
  rw [ContinuousAt, ker_of_not_active h]
  rw [not_lt] at h
  rcases h.lt_or_eq with h1 | h1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [continuousAt_const.eventually_lt
      (g := fun y : ℝ => |y - l|) (by fun_prop) h1] with y hy
    rw [ker_of_not_active hy.not_gt]
  · have h0 : |cos (x - l)| ^ ε = 0 := by
      rw [← cos_abs, ← h1, cos_pi_div_two, abs_zero, zero_rpow hε.ne']
    have ht : Tendsto (fun y => |cos (y - l)| ^ ε) (𝓝 x) (𝓝 0) := by
      rw [← h0]
      exact ((by fun_prop : Continuous fun y => |cos (y - l)|).rpow_const
        fun _ => Or.inr hε.le).tendsto x
    refine squeeze_zero' (Eventually.of_forall fun y => ker_nonneg hC) ?_ ht
    filter_upwards [hev] with y hy
    by_cases ha : |y - l| < π / 2
    · have hc := cos_pos_of_active ha
      rw [ker_of_active ha, abs_of_pos hc]
      calc _ ≤ cos (y - l) ^ (α - (ahead C y).card) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hc.le _)
            exact Finset.prod_le_one₀ (fun c hc => (sin_pos_of_ahead hC ha hc).le)
              fun c _ => sin_le_one _
        _ ≤ _ := by
            rw [mul_one]
            exact rpow_le_rpow_of_exponent_ge hc (cos_le_one _) (hy ha)
    · rw [ker_of_not_active ha]
      positivity

/-- The quotient of two kernels has derivative a multiple of the kernel with one more node. -/
lemma hasDerivAt_ker_div (hk : k ∉ C) (hkl : k < l) (hCk : ∀ c ∈ C, c < k)
    (hx : |x - k| < π / 2) (hxC : ∀ c ∈ C, x ≠ c + π / 2) (hxl : x ≠ l - π / 2) :
    HasDerivAt (fun y => ker α C y l / ker α C y k)
      ((α - (ahead C x).card) * cos (x - k) ^ (-(α - (ahead C x).card) - 1) /
        (∏ c ∈ ahead C x, sin (k - c)) * ker α (insert k C) x l) x := by
  have hck := cos_pos_of_active hx
  have hka := abs_lt.1 hx
  have hevk : ∀ᶠ y in 𝓝 x, |y - k| < π / 2 :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
      continuousAt_const hx
  by_cases h : |x - l| < π / 2
  · have hcl := cos_pos_of_active h
    have hevl : ∀ᶠ y in 𝓝 x, |y - l| < π / 2 :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const h
    have hevC : ∀ᶠ y in 𝓝 x, ahead C y = ahead C x := by
      have : ∀ c ∈ C, ∀ᶠ y in 𝓝 x, (y - π / 2 < c ↔ x - π / 2 < c) := fun c hc => by
        rcases (hxC c hc).lt_or_gt with h1 | h1
        · filter_upwards [eventually_lt_nhds h1] with y hy
          constructor <;> intro <;> linarith
        · filter_upwards [eventually_gt_nhds h1] with y hy
          constructor <;> intro <;> linarith
      filter_upwards [(Finset.eventually_all C).2 this] with y hy
      exact Finset.filter_congr hy
    set β : ℝ := α - (ahead C x).card with hβ
    set P := ∏ c ∈ ahead C x, sin (l - c) with hP
    set Q := ∏ c ∈ ahead C x, sin (k - c) with hQ
    have hQ0 : Q ≠ 0 := (Finset.prod_pos fun c hc => sin_pos_of_ahead hCk hx hc).ne'
    have hq : HasDerivAt (fun y => cos (y - l) / cos (y - k))
        (sin (l - k) / cos (x - k) ^ 2) x := by
      have h1 : HasDerivAt (fun y => cos (y - l)) (-sin (x - l)) x := by
        simpa using ((hasDerivAt_id x).sub_const l).cos
      have h2 : HasDerivAt (fun y => cos (y - k)) (-sin (x - k)) x := by
        simpa using ((hasDerivAt_id x).sub_const k).cos
      convert h1.div h2 hck.ne' using 2
      rw [show l - k = (x - k) - (x - l) by ring, sin_sub]
      ring
    have hd := ((hq.rpow_const (p := β) (Or.inl (div_pos hcl hck).ne')).mul_const (P / Q))
    have hins : ahead (insert k C) x = insert k (ahead C x) := by
      rw [ahead, Finset.filter_insert, ite_eq_left (by linarith)]
      rfl
    have hkn : k ∉ ahead C x := fun hh => hk (Finset.mem_filter.1 hh).1
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hevk, hevl, hevC] with y h1 h2 h3
      rw [ker_of_active h1, ker_of_active h2, h3, div_rpow (cos_pos_of_active h2).le
        (cos_pos_of_active h1).le, mul_div_mul_comm]
    · rw [ker_of_active h, hins, Finset.card_insert_of_notMem hkn, Finset.prod_insert hkn, ← hP,
        div_rpow hcl.le hck.le,
        show α - ((ahead C x).card + 1 : ℕ) = β - 1 by push_cast; rw [hβ]; ring,
        rpow_sub_one hck.ne' (-β), rpow_neg hck.le, rpow_sub_one hck.ne' β]
      have := (rpow_pos_of_pos hck β).ne'
      field_simp
  · rw [ker_of_not_active h, mul_zero]
    have h1 : x < l - π / 2 := by
      refine lt_of_le_of_ne ?_ hxl
      by_contra h2
      exact h (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h1] with y hy
    rw [ker_of_not_active, zero_div]
    rw [abs_lt]
    exact fun h3 => by linarith [h3.1]

end KomornikLoreti
