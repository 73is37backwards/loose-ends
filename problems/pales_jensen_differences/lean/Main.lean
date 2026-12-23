module

public import Mathlib

/-!
# Finite second-order rational variation does not characterize differences of Jensen convex functions

An answer to an open problem of Zs. Páles (Report of Meeting, The Thirteenth Katowice–Debrecen
Winter Seminar, Ann. Math. Sil. 27 (2013)).
-/

@[expose] public section

namespace JensenDifferences

open Finset
open scoped ContDiff

/-- `g` is Jensen convex (midpoint convex) on `I`. -/
def JensenConvexOn (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, g ((x + y) / 2) ≤ (g x + g y) / 2

/-- `t 0 < t 1 < ⋯ < t n` is a partition of `[a, b]` that divides it in rational ratios. -/
def IsRatPartition (a b : ℝ) (n : ℕ) (t : ℕ → ℝ) : Prop :=
  t 0 = a ∧ t n = b ∧ (∀ i < n, t i < t (i + 1)) ∧ ∀ i ≤ n, ∃ r : ℚ, (t i - a) / (b - a) = r

/-- The sum of the absolute differences of consecutive slopes of `f` along `t 0, …, t n`. -/
noncomputable def slopeVariation (f : ℝ → ℝ) (n : ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n - 1), |(f (t (i + 1)) - f (t i)) / (t (i + 1) - t i) -
    (f (t (i + 2)) - f (t (i + 1))) / (t (i + 2) - t (i + 1))|

/-- The second-order `ℚ`-variation of `f` on `[a, b]` is finite. -/
def FiniteSecondRatVariation (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ K : ℝ, ∀ (n : ℕ) (t : ℕ → ℝ), IsRatPartition a b n t → slopeVariation f n t ≤ K

/-- The planar function `x² y / (x⁴ + y²)`, with value `0` at the origin. -/
noncomputable def F (x y : ℝ) : ℝ := x ^ 2 * y / (x ^ 4 + y ^ 2)

lemma abs_F_le (x y : ℝ) : |F x y| ≤ 1 / 2 := by
  rw [F, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4 + y ^ 2)]
  refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x ^ 2 - y), sq_nonneg (x ^ 2 + y)]

/-- `F` is real analytic along every line. -/
lemma F_line (A B C D : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ω φ ∧ ∀ r : ℝ, F (A + r * B) (C + r * D) = φ r := by
  by_cases h : ∃ s : ℝ, A + s * B = 0 ∧ C + s * D = 0
  · obtain ⟨s, h1, h2⟩ := h
    have e1 : ∀ r, A + r * B = (r - s) * B := fun r => by linear_combination h1
    have e2 : ∀ r, C + r * D = (r - s) * D := fun r => by linear_combination h2
    by_cases hD : D = 0
    · exact ⟨fun _ => 0, contDiff_const, fun r => by rw [e2, hD]; simp [F]⟩
    · have hpos : ∀ r : ℝ, B ^ 4 * (r - s) ^ 2 + D ^ 2 ≠ 0 := fun r => by positivity
      refine ⟨fun r => B ^ 2 * D * (r - s) / (B ^ 4 * (r - s) ^ 2 + D ^ 2),
        ContDiff.div (by fun_prop) (by fun_prop) hpos, fun r => ?_⟩
      rw [e1, e2, F]
      by_cases hr : r - s = 0
      · simp [hr]
      · have h3 : ((r - s) * B) ^ 4 + ((r - s) * D) ^ 2 ≠ 0 := by positivity
        rw [div_eq_div_iff h3 (hpos r)]
        ring
  · push Not at h
    refine ⟨fun r => (A + r * B) ^ 2 * (C + r * D) / ((A + r * B) ^ 4 + (C + r * D) ^ 2),
      ContDiff.div (by fun_prop) (by fun_prop) fun r => ?_, fun r => rfl⟩
    by_cases h1 : A + r * B = 0
    · have := h r h1
      positivity
    · positivity

/-- A function that is `C²` along the rational points of a segment has finite variation there. -/
lemma finite_of_smooth {f φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ContDiff ℝ 2 φ)
    (h : ∀ r : ℚ, f (a + r * (b - a)) = φ r) : FiniteSecondRatVariation f a b := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv φ) := by
    have : ContDiff ℝ (1 + 1) φ := by simpa [one_add_one_eq_two] using hφ
    exact (contDiff_succ_iff_deriv.1 this).2.2
  obtain ⟨L, hL⟩ := (hd1.contDiffOn (s := Set.Icc (0 : ℝ) 1)).exists_lipschitzOnWith
    (by norm_num) (convex_Icc 0 1) isCompact_Icc
  refine ⟨2 * L / (b - a), fun n t ht => ?_⟩
  obtain ⟨h0, hn, hlt, hr⟩ := ht
  choose! r hr using hr
  have ht : ∀ i ≤ n, t i = a + r i * (b - a) := fun i hi => by
    rw [← hr i hi]; field_simp; ring
  have hr0 : (r 0 : ℝ) = 0 := by rw [← hr 0 (Nat.zero_le _), h0]; simp
  have hrn : (r n : ℝ) = 1 := by rw [← hr n le_rfl, hn]; exact div_self hba.ne'
  have hrlt : ∀ i < n, (r i : ℝ) < r (i + 1) := fun i hi => by
    rw [← hr i hi.le, ← hr (i + 1) hi]
    exact div_lt_div_of_pos_right (by linarith [hlt i hi]) hba
  have hr_nonneg : ∀ i ≤ n, (0 : ℝ) ≤ r i := fun i hi => by
    induction i with
    | zero => exact hr0.ge
    | succ k ih => exact (ih (by omega)).trans (hrlt k (by omega)).le
  have hr_le : ∀ j ≤ n, (r (n - j) : ℝ) ≤ 1 := fun j hj => by
    induction j with
    | zero => simpa using hrn.le
    | succ k ih =>
      have := hrlt (n - (k + 1)) (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega] at this
      exact this.le.trans (ih (by omega))
  have hr_le' : ∀ i ≤ n, (r i : ℝ) ≤ 1 := fun i hi => by
    simpa [Nat.sub_sub_self hi] using hr_le (n - i) (Nat.sub_le _ _)
  have slope : ∀ i < n, ∃ c ∈ Set.Ioo (r i : ℝ) (r (i + 1)),
      (f (t (i + 1)) - f (t i)) / (t (i + 1) - t i) = deriv φ c / (b - a) := fun i hi => by
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope φ (hrlt i hi) hd.continuous.continuousOn
      hd.differentiableOn
    refine ⟨c, hc, ?_⟩
    rw [he, ht i hi.le, ht (i + 1) hi, h, h, div_div]
    congr 1
    ring
  have term : ∀ i ∈ range (n - 1), |(f (t (i + 1)) - f (t i)) / (t (i + 1) - t i) -
      (f (t (i + 2)) - f (t (i + 1))) / (t (i + 2) - t (i + 1))| ≤
      L / (b - a) * ((r (i + 2) - r (i + 1)) + (r (i + 1) - r i)) := fun i hi => by
    have hi : i + 1 < n := by have := mem_range.1 hi; omega
    obtain ⟨c, hc, h1⟩ := slope i (by omega)
    obtain ⟨d, hd, h2⟩ := slope (i + 1) hi
    have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hr_nonneg i (by omega)).trans hc.1.le, hc.2.le.trans (hr_le' (i + 1) (by omega))⟩
    have hd' : d ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hr_nonneg (i + 1) (by omega)).trans hd.1.le, hd.2.le.trans (hr_le' (i + 2) (by omega))⟩
    have h3 := hL.dist_le_mul c hc' d hd'
    rw [Real.dist_eq, Real.dist_eq] at h3
    have h4 : |c - d| ≤ (r (i + 2) - r (i + 1)) + (r (i + 1) - r i) := by
      have h5 := hc.1
      have h6 := hc.2
      have h7 := hd.1
      have h8 : d < r (i + 2) := hd.2
      rw [abs_le]
      constructor <;> linarith
    rw [h1, show f (t (i + 2)) - f (t (i + 1)) = f (t (i + 1 + 1)) - f (t (i + 1)) from rfl,
      show t (i + 2) = t (i + 1 + 1) from rfl, h2, ← sub_div, abs_div, abs_of_pos hba,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (h3.trans (mul_le_mul_of_nonneg_left h4 L.coe_nonneg)) hba.le
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_range_sub (fun i => (r i : ℝ)),
    sum_range_sub (fun i => (r (i + 1) : ℝ)), mul_comm (2 : ℝ), mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg L.coe_nonneg hba.le)
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    norm_num
  · have h1 := hr_le' (n - 1 + 1) (by omega)
    have h2 := hr_le' (n - 1) (by omega)
    have h3 := hr_nonneg (0 + 1) (by omega)
    linarith

/-- A Jensen convex function grows at most linearly along dyadic contractions towards `x`. -/
lemma JensenConvexOn.sub_le {I : Set ℝ} {g : ℝ → ℝ} (hg : JensenConvexOn I g) {x δ d : ℝ}
    (hI : ∀ e, |e| < δ → x + e ∈ I) (hd : |d| < δ) (n : ℕ) :
    g (x + d / 2 ^ n) - g x ≤ (g (x + d) - g x) / 2 ^ n := by
  have hδ : 0 < δ := (abs_nonneg d).trans_lt hd
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : |d / 2 ^ k| < δ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      exact (div_le_self (abs_nonneg d) (one_le_pow₀ (by norm_num))).trans_lt hd
    have h1 := hg x (by simpa using hI 0 (by simpa using hδ)) _ (hI _ hk)
    rw [show (x + (x + d / 2 ^ k)) / 2 = x + d / 2 ^ (k + 1) by rw [pow_succ]; field_simp; ring]
      at h1
    have h2 : (g (x + d) - g x) / 2 ^ (k + 1) = (g (x + d) - g x) / 2 ^ k / 2 := by
      rw [pow_succ, div_div]
    linarith

lemma JensenConvexOn.exists_bound {I : Set ℝ} {g : ℝ → ℝ} (hg : JensenConvexOn I g) {x δ d e : ℝ}
    (hI : ∀ e, |e| < δ → x + e ∈ I) (hd : |d| < δ) (he : |e| < δ) :
    ∃ C, ∀ n : ℕ, g (x + (d / 2 ^ n + e / 2 ^ (2 * n)) / 2) ≤ g x + C / 2 ^ n := by
  have small : ∀ (c : ℝ) (k : ℕ), |c| < δ → |c / 2 ^ k| < δ := fun c k hc => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    exact (div_le_self (abs_nonneg c) (one_le_pow₀ (by norm_num))).trans_lt hc
  refine ⟨|g (x + d) - g x| + |g (x + e) - g x|, fun n => ?_⟩
  have h1 := hg _ (hI _ (small d n hd)) _ (hI _ (small e (2 * n) he))
  rw [show (x + d / 2 ^ n + (x + e / 2 ^ (2 * n))) / 2 =
    x + (d / 2 ^ n + e / 2 ^ (2 * n)) / 2 by ring] at h1
  have h2 := hg.sub_le hI hd n
  have h3 := hg.sub_le hI he (2 * n)
  have h4 : (g (x + d) - g x) / 2 ^ n ≤ |g (x + d) - g x| / 2 ^ n :=
    div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have h5 : (g (x + e) - g x) / 2 ^ (2 * n) ≤ |g (x + e) - g x| / 2 ^ n :=
    div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h6 : 0 ≤ |g (x + d) - g x| / 2 ^ n := by positivity
  have h7 : 0 ≤ |g (x + e) - g x| / 2 ^ n := by positivity
  have h8 := add_div |g (x + d) - g x| |g (x + e) - g x| (2 ^ n)
  linarith

/-- Two rational coordinates on `ℝ`, dual to `1` and `√2`. -/
lemma exists_coordinates : ∃ p q : ℝ →ₗ[ℚ] ℚ,
    p 1 = 1 ∧ q 1 = 0 ∧ p (√2) = 0 ∧ q (√2) = 1 := by
  have hli : LinearIndependent ℚ ![(1 : ℝ), √2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Rat.smul_def, Rat.smul_def, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      simpa using hst
    · exfalso
      refine irrational_sqrt_two ⟨-s / t, ?_⟩
      have : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linarith
  let b := Module.Basis.extend (hli.linearIndepOn_id)
  have h1 : (1 : ℝ) ∈ (hli.linearIndepOn_id).extend (Set.subset_univ _) :=
    (hli.linearIndepOn_id).subset_extend _ ⟨0, rfl⟩
  have h2 : √2 ∈ (hli.linearIndepOn_id).extend (Set.subset_univ _) :=
    (hli.linearIndepOn_id).subset_extend _ ⟨1, rfl⟩
  have b1 : b ⟨1, h1⟩ = 1 := Module.Basis.extend_apply_self _ _
  have b2 : b ⟨√2, h2⟩ = √2 := Module.Basis.extend_apply_self _ _
  have hne : (⟨1, h1⟩ : (hli.linearIndepOn_id).extend (Set.subset_univ _)) ≠ ⟨√2, h2⟩ := by
    intro h
    have := congrArg Subtype.val h
    exact irrational_sqrt_two.ne_one this.symm
  have key : ∀ i j, b.coord i (b j) = if j = i then 1 else 0 := fun i j => by
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  refine ⟨b.coord ⟨1, h1⟩, b.coord ⟨√2, h2⟩, ?_, ?_, ?_, ?_⟩
  · exact (congrArg _ b1).symm.trans (by rw [key, ite_eq_left rfl])
  · exact (congrArg _ b1).symm.trans (by rw [key, ite_eq_right hne])
  · exact (congrArg _ b2).symm.trans (by rw [key, ite_eq_right hne.symm])
  · exact (congrArg _ b2).symm.trans (by rw [key, ite_eq_left rfl])

/-- There is a bounded function that is real analytic along every rational line, so that its second-order
`ℚ`-variation is finite on every interval, and that is not a difference of two Jensen convex
functions on any nonempty open interval. (For a general open set `I`, `JensenConvexOn I` asks for the
inequality at every midpoint, also at those outside `I`.) -/
theorem exists_not_jensen_difference : ∃ f : ℝ → ℝ, (∀ x, |f x| ≤ 1 / 2) ∧
    (∀ a d : ℝ, ∃ φ : ℝ → ℝ, ContDiff ℝ ω φ ∧ ∀ r : ℚ, f (a + r * d) = φ r) ∧
    (∀ a b : ℝ, a < b → FiniteSecondRatVariation f a b) ∧
    ∀ I : Set ℝ, IsOpen I → I.Nonempty →
      ¬ ∃ g h : ℝ → ℝ, JensenConvexOn I g ∧ JensenConvexOn I h ∧ ∀ x ∈ I, f x = g x - h x := by
  obtain ⟨p, q, p1, q1, p2, q2⟩ := exists_coordinates
  have lin : ∀ (l : ℝ →ₗ[ℚ] ℚ) (a d : ℝ) (r : ℚ), l (a + r * d) = l a + r * l d := fun l a d r => by
    rw [map_add, ← Rat.smul_def, map_smul, smul_eq_mul]
  have an : ∀ a d : ℝ, ∃ φ : ℝ → ℝ, ContDiff ℝ ω φ ∧
      ∀ r : ℚ, F (p (a + r * d)) (q (a + r * d)) = φ r := fun a d => by
    obtain ⟨φ, hφ, h⟩ := F_line (p a) (p d) (q a) (q d)
    refine ⟨φ, hφ, fun r => ?_⟩
    rw [← h r, lin, lin]
    push_cast
    rfl
  refine ⟨fun x => F (p x) (q x), fun x => abs_F_le _ _, an, fun a b hab => ?_, ?_⟩
  · obtain ⟨φ, hφ, h⟩ := an a (b - a)
    exact finite_of_smooth hab (hφ.of_le le_top) h
  rintro I hIo ⟨y, hy⟩ ⟨g, h, hg, hh, hf⟩
  -- a point of `I` where both coordinates vanish
  obtain ⟨w, hw, pw, qw⟩ : ∃ w : ℝ, w ≠ 0 ∧ p w = 0 ∧ q w = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun x : ℝ => (p x, q x) := fun x z hxz => by
      by_contra hne
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxz
      exact hcon (x - z) (sub_ne_zero.2 hne) (by rw [map_sub, h1, sub_self])
        (by rw [map_sub, h2, sub_self])
    exact not_countable hinj.countable
  obtain ⟨x, hx, px, qx⟩ : ∃ x ∈ I, p x = 0 ∧ q x = 0 := by
    have hopen : IsOpen ((fun s : ℝ => s * w) ⁻¹' I) := hIo.preimage (by fun_prop)
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open hopen
      ⟨y / w, by simpa [div_mul_cancel₀ _ hw] using hy⟩
    refine ⟨r * w, hr, ?_, ?_⟩
    · simpa [pw] using lin p 0 w r
    · simpa [qw] using lin q 0 w r
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hIo x hx
  have hI : ∀ e, |e| < δ → x + e ∈ I := fun e he => hball (by simpa [Real.dist_eq] using he)
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have hε0' : (0 : ℚ) < ε := by exact_mod_cast hε0
  have s2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : (0 : ℝ) < √2 := by positivity
  have hd : |(ε : ℝ)| < δ := by rw [abs_of_pos hε0]; linarith
  have he : |(ε : ℝ) * √2| < δ := by
    rw [abs_of_pos (by positivity)]
    nlinarith
  obtain ⟨M, hM⟩ := hg.exists_bound hI hd he
  obtain ⟨N, hN⟩ := hh.exists_bound hI (d := -ε) (e := -(ε * √2)) (by rwa [abs_neg])
    (by rwa [abs_neg])
  have mem : ∀ (σ : ℝ), |σ| = 1 → ∀ n : ℕ,
      x + σ * ((ε / 2 ^ n + ε * √2 / 2 ^ (2 * n)) / 2) ∈ I := fun σ hσ n => by
    apply hI
    have h1 : (ε : ℝ) / 2 ^ n ≤ ε := div_le_self hε0.le (one_le_pow₀ (by norm_num))
    have h2 : (ε : ℝ) * √2 / 2 ^ (2 * n) ≤ ε * √2 :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
    nlinarith
  have hx0 : g x = h x := by
    have h1 := hf x hx
    simp only [px, qx] at h1
    norm_num [F] at h1
    linarith
  have upper : ∀ n : ℕ, F (ε / 2 ^ n / 2) (ε / 2 ^ (2 * n) / 2) ≤ (M + N) / 2 ^ n := fun n => by
    set z := (ε / 2 ^ n + ε * √2 / 2 ^ (2 * n)) / 2 with hz
    have m1 : x + z ∈ I := by simpa using mem 1 (by norm_num) n
    have m2 : x - z ∈ I := by simpa [← sub_eq_add_neg] using mem (-1) (by norm_num) n
    have h1 := hh _ m1 _ m2
    rw [show (x + z + (x - z)) / 2 = x by ring] at h1
    have h2 := hN n
    rw [show x + (-(ε : ℝ) / 2 ^ n + -(ε * √2) / 2 ^ (2 * n)) / 2 = x - z by rw [hz]; ring] at h2
    have h3 := hM n
    have h4 := hf _ m1
    have hzr : x + z = x + ((ε / 2 ^ n / 2 : ℚ) : ℝ) * 1 + ((ε / 2 ^ (2 * n) / 2 : ℚ) : ℝ) * √2 := by
      rw [hz]; push_cast; ring
    have h5 : p (x + z) = ε / 2 ^ n / 2 := by rw [hzr, lin, lin, px, p1, p2]; ring
    have h6 : q (x + z) = ε / 2 ^ (2 * n) / 2 := by rw [hzr, lin, lin, qx, q1, q2]; ring
    simp only [h5, h6] at h4
    push_cast at h4
    rw [add_div]
    linarith
  have value : ∀ n : ℕ, F (ε / 2 ^ n / 2) (ε / 2 ^ (2 * n) / 2) = 2 * ε / (ε ^ 2 + 4) := fun n => by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h3 : (ε : ℝ) ≠ 0 := hε0.ne'
    have h4 : (ε : ℝ) ^ 2 + 4 ≠ 0 := by positivity
    rw [F, pow_mul']
    set u := (2 : ℝ) ^ n
    rw [show ((ε : ℝ) / u / 2) ^ 4 + (ε / u ^ 2 / 2) ^ 2 = ε ^ 2 * (ε ^ 2 + 4) / (16 * u ^ 4) by
      field_simp; ring]
    field_simp
    ring
  have hC : (0 : ℝ) < 2 * ε / (ε ^ 2 + 4) := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((M + N) / (2 * ε / (ε ^ 2 + 4)))
    (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hC, mul_comm, ← div_lt_iff₀ (by positivity)] at hn
  have := upper n
  rw [value] at this
  linarith

end JensenDifferences
