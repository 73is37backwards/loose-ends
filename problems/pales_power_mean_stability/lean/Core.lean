module

public import Mathlib

/-!
# Approximately additive certainty equivalents

Finitely supported probability measures on `ℝ` are elements of the group algebra `ℝ[ℝ]`:
convolution is multiplication and mixtures are convex combinations.
-/

@[expose] public section

namespace PowerMeanStability

open Set Filter Topology

/-- Finitely supported signed measures on `ℝ`, with convolution as product. -/
abbrev A := AddMonoidAlgebra ℝ ℝ

/-- The point mass at `x`. -/
noncomputable def pt (x : ℝ) : A := AddMonoidAlgebra.single x 1

/-- Integration of `u`. -/
noncomputable def integ (u : ℝ → ℝ) : A →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ u).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

@[simp] lemma integ_pt (u : ℝ → ℝ) (x : ℝ) : integ u (pt x) = u x := by
  simp [integ, pt]

lemma pt_mul (x y : ℝ) : pt x * pt y = pt (x + y) := by
  simp [pt, AddMonoidAlgebra.single_mul_single]

lemma pt_zero : pt 0 = 1 := by simp [pt, AddMonoidAlgebra.one_def]

/-- Finitely supported probability measures. -/
noncomputable def Prob : Set A := convexHull ℝ (range pt)

lemma pt_mem (x : ℝ) : pt x ∈ Prob := subset_convexHull ℝ _ ⟨x, rfl⟩

lemma prob_convex : Convex ℝ Prob := convex_convexHull ℝ _

/-- Induction principle: a convex set that contains the point masses contains `Prob`. -/
lemma prob_induction {S : Set A} (hS : Convex ℝ S) (h : ∀ x, pt x ∈ S) {μ : A} (hμ : μ ∈ Prob) :
    μ ∈ S := convexHull_min (by rintro _ ⟨x, rfl⟩; exact h x) hS hμ

lemma mul_mem {μ ν : A} (hμ : μ ∈ Prob) (hν : ν ∈ Prob) : μ * ν ∈ Prob := by
  have h1 : Convex ℝ {μ : A | μ * ν ∈ Prob} := fun a ha b hb s t hs ht hst => by
    simp only [mem_ofPred_eq, add_mul, smul_mul_assoc]
    exact prob_convex ha hb hs ht hst
  refine prob_induction h1 (fun x => ?_) hμ
  have h2 : Convex ℝ {ν : A | pt x * ν ∈ Prob} := fun a ha b hb s t hs ht hst => by
    simp only [mem_ofPred_eq, mul_add, mul_smul_comm]
    exact prob_convex ha hb hs ht hst
  exact prob_induction h2 (fun y => by simpa [pt_mul] using pt_mem (x + y)) hν

lemma one_mem : (1 : A) ∈ Prob := pt_zero ▸ pt_mem 0

lemma pow_mem {μ : A} (hμ : μ ∈ Prob) (n : ℕ) : μ ^ n ∈ Prob := by
  induction n with
  | zero => simpa using one_mem
  | succ k ih => rw [pow_succ]; exact mul_mem ih hμ

lemma integ_affine (u : ℝ → ℝ) (a b : ℝ) {μ : A} (hμ : μ ∈ Prob) :
    integ (fun x => a * u x + b) μ = a * integ u μ + b := by
  refine prob_induction (S := {μ | integ (fun x => a * u x + b) μ = a * integ u μ + b})
    (fun x hx y hy s t hs ht hst => ?_) (fun x => by simp) hμ
  simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]
  linear_combination b * hst

lemma integ_shift (u : ℝ → ℝ) (a : ℝ) {μ : A} (hμ : μ ∈ Prob) :
    integ u (pt a * μ) = integ (fun x => u (x + a)) μ := by
  refine prob_induction (S := {μ | integ u (pt a * μ) = integ (fun x => u (x + a)) μ})
    (fun x hx y hy s t hs ht hst => ?_) (fun x => by simp [pt_mul, add_comm]) hμ
  simp only [mem_ofPred_eq, mul_add, mul_smul_comm, map_add, map_smul] at hx hy ⊢
  rw [hx, hy]

/-- The mixture `(1 - θ) μ + θ ν`. -/
noncomputable def mix (θ : ℝ) (μ ν : A) : A := (1 - θ) • μ + θ • ν

lemma mix_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {μ ν : A} (hμ : μ ∈ Prob) (hν : ν ∈ Prob) :
    mix θ μ ν ∈ Prob :=
  prob_convex hμ hν (by linarith [hθ.2]) hθ.1 (by ring)

lemma mix_zero (μ ν : A) : mix 0 μ ν = μ := by simp [mix]
lemma mix_one (μ ν : A) : mix 1 μ ν = ν := by simp [mix]

/-! ### The functional `E` and its limit `L` -/

/-- `E` is a strict certainty equivalent for the utility `ψ`, additive up to `δ` on products. -/
structure Approx (ψ : ℝ → ℝ) (E : A → ℝ) (δ : ℝ) : Prop where
  cont : Continuous ψ
  mono : StrictMono ψ
  eq : ∀ μ ∈ Prob, ψ (E μ) = integ ψ μ
  add : ∀ μ ∈ Prob, ∀ ν ∈ Prob, |E (μ * ν) - E μ - E ν| ≤ δ

/-- What is needed from the limit functional. -/
structure Limit (E L : A → ℝ) (δ : ℝ) : Prop where
  close : ∀ μ ∈ Prob, |E μ - L μ| ≤ δ
  mul : ∀ μ ∈ Prob, ∀ ν ∈ Prob, L (μ * ν) = L μ + L ν
  point : ∀ x, L (pt x) = x

variable {ψ : ℝ → ℝ} {E L : A → ℝ} {δ : ℝ}

lemma Approx.point (h : Approx ψ E δ) (x : ℝ) : E (pt x) = x :=
  h.mono.injective (by rw [h.eq _ (pt_mem x), integ_pt])

lemma Approx.le_iff (h : Approx ψ E δ) {μ ν : A} (hμ : μ ∈ Prob) (hν : ν ∈ Prob) :
    E μ ≤ E ν ↔ integ ψ μ ≤ integ ψ ν := by
  rw [← h.eq μ hμ, ← h.eq ν hν, h.mono.le_iff_le]

theorem Approx.exists_limit (h : Approx ψ E δ) : ∃ L, Limit E L δ := by
  have step : ∀ μ ∈ Prob, ∀ k : ℕ,
      dist (E (μ ^ 2 ^ k) / 2 ^ k) (E (μ ^ 2 ^ (k + 1)) / 2 ^ (k + 1)) ≤ δ / 2 / 2 ^ k :=
    fun μ hμ k => by
      have h1 := h.add _ (pow_mem hμ (2 ^ k)) _ (pow_mem hμ (2 ^ k))
      rw [← pow_add, ← two_mul, ← pow_succ'] at h1
      have h2 : E (μ ^ 2 ^ k) / 2 ^ k - E (μ ^ 2 ^ (k + 1)) / 2 ^ (k + 1) =
          -(E (μ ^ 2 ^ (k + 1)) - E (μ ^ 2 ^ k) - E (μ ^ 2 ^ k)) / 2 ^ (k + 1) := by
        rw [pow_succ (2 : ℝ)]; field_simp; ring
      rw [Real.dist_eq, h2, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1)),
        div_div, ← pow_succ']
      exact div_le_div_of_nonneg_right h1 (by positivity)
  have conv : ∀ μ ∈ Prob, ∃ l, Tendsto (fun k : ℕ => E (μ ^ 2 ^ k) / 2 ^ k) atTop (𝓝 l) :=
    fun μ hμ => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (step μ hμ))
  choose! L hL using conv
  refine ⟨L, fun μ hμ => ?_, fun μ hμ ν hν => ?_, fun x => ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step μ hμ) (hL μ hμ)
    simpa [Real.dist_eq] using this
  · have h1 := hL _ (mul_mem hμ hν)
    have h2 := (hL μ hμ).add (hL ν hν)
    have h3 : Tendsto (fun k : ℕ => E ((μ * ν) ^ 2 ^ k) / 2 ^ k -
        (E (μ ^ 2 ^ k) / 2 ^ k + E (ν ^ 2 ^ k) / 2 ^ k)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun k : ℕ => δ / (2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      refine squeeze_zero_norm (fun k => ?_) h4
      have h5 := h.add _ (pow_mem hμ (2 ^ k)) _ (pow_mem hν (2 ^ k))
      rw [← mul_pow] at h5
      rw [Real.norm_eq_abs, ← add_div, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), ← sub_sub]
      exact div_le_div_of_nonneg_right h5 (by positivity)
    have := tendsto_nhds_unique (h1.sub h2) h3
    linarith
  · refine tendsto_nhds_unique (hL _ (pt_mem x)) ?_
    have : ∀ n : ℕ, (pt x) ^ n = pt (n * x) := fun n => by
      induction n with
      | zero => simp [pt_zero]
      | succ k ih => rw [pow_succ, ih, pt_mul]; congr 1; push_cast; ring
    simp only [this, h.point]
    refine tendsto_const_nhds.congr fun k => ?_
    push_cast
    field_simp

lemma Limit.one (hL : Limit E L δ) : L 1 = 0 := by rw [← pt_zero, hL.point]

lemma Limit.pow (hL : Limit E L δ) {μ : A} (hμ : μ ∈ Prob) (n : ℕ) : L (μ ^ n) = n * L μ := by
  induction n with
  | zero => simp [hL.one]
  | succ k ih => rw [pow_succ, hL.mul _ (pow_mem hμ k) _ hμ, ih]; push_cast; ring

/-- Independence: mixing with a common measure preserves the order given by `L`. -/
theorem Limit.mix_le (h : Approx ψ E δ) (hL : Limit E L δ) {μ μ' ν : A} (hμ : μ ∈ Prob)
    (hμ' : μ' ∈ Prob) (hν : ν ∈ Prob) (hle : L μ ≤ L μ') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    L (mix θ μ ν) ≤ L (mix θ μ' ν) := by
  have hm := mix_mem hθ hμ hν
  have hm' := mix_mem hθ hμ' hν
  have key : ∀ n : ℕ, n * L (mix θ μ ν) ≤ n * L (mix θ μ' ν) + 4 * δ := fun n => by
    have hcomp : ∀ k, integ ψ (μ ^ k * ν ^ (n - k)) ≤ integ ψ (pt (2 * δ) * (μ' ^ k * ν ^ (n - k))) :=
      fun k => by
        have m1 := mul_mem (pow_mem hμ k) (pow_mem hν (n - k))
        have m2 := mul_mem (pow_mem hμ' k) (pow_mem hν (n - k))
        have m3 := mul_mem (pt_mem (2 * δ)) m2
        rw [← h.le_iff m1 m3]
        have h1 := (abs_le.1 (hL.close _ m1)).2
        have h2 := (abs_le.1 (hL.close _ m3)).1
        rw [hL.mul _ (pow_mem hμ k) _ (pow_mem hν _), hL.pow hμ] at h1
        rw [hL.mul _ (pt_mem _) _ m2, hL.mul _ (pow_mem hμ' k) _ (pow_mem hν _), hL.pow hμ',
          hL.point] at h2
        have h3 : (k : ℝ) * L μ ≤ k * L μ' := mul_le_mul_of_nonneg_left hle k.cast_nonneg
        linarith
    have hexp : ∀ κ : A, mix θ κ ν ^ n = ∑ k ∈ Finset.range (n + 1),
        ((1 - θ) ^ k * θ ^ (n - k) * n.choose k) • (κ ^ k * ν ^ (n - k)) := fun κ => by
      rw [mix, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow, smul_pow, smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_comm (n.choose k : ℝ)]
    have hint : integ ψ (mix θ μ ν ^ n) ≤ integ ψ (pt (2 * δ) * mix θ μ' ν ^ n) := by
      rw [hexp, hexp, Finset.mul_sum, map_sum, map_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_smul_comm, map_smul, map_smul]
      refine mul_le_mul_of_nonneg_left (hcomp k) ?_
      have := hθ.1
      have : 0 ≤ 1 - θ := by linarith [hθ.2]
      positivity
    have m4 := mul_mem (pt_mem (2 * δ)) (pow_mem hm' n)
    rw [← h.le_iff (pow_mem hm n) m4] at hint
    have h1 := (abs_le.1 (hL.close _ (pow_mem hm n))).1
    have h2 := (abs_le.1 (hL.close _ m4)).2
    rw [hL.pow hm] at h1
    rw [hL.mul _ (pt_mem _) _ (pow_mem hm' n), hL.pow hm', hL.point] at h2
    linarith
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * δ / (L (mix θ μ ν) - L (mix θ μ' ν)))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
  linarith [key n]

lemma Limit.mix_congr (h : Approx ψ E δ) (hL : Limit E L δ) {μ μ' ν ν' : A} (hμ : μ ∈ Prob)
    (hμ' : μ' ∈ Prob) (hν : ν ∈ Prob) (hν' : ν' ∈ Prob) (e : L μ = L μ') (e' : L ν = L ν') {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : L (mix θ μ ν) = L (mix θ μ' ν') := by
  have swap : ∀ a b : A, mix θ a b = mix (1 - θ) b a := fun a b => by
    simp [mix, add_comm]
  have hθ' : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  calc L (mix θ μ ν) = L (mix θ μ' ν) :=
        le_antisymm (hL.mix_le h hμ hμ' hν e.le hθ) (hL.mix_le h hμ' hμ hν e.ge hθ)
    _ = L (mix θ μ' ν') := by
        rw [swap, swap μ']
        exact le_antisymm (hL.mix_le h hν hν' hμ' e'.le hθ') (hL.mix_le h hν' hν hμ' e'.ge hθ')

/-- `L` is continuous along mixtures. -/
theorem Limit.continuousOn_mix (h : Approx ψ E δ) (hL : Limit E L δ) {μ ν : A} (hμ : μ ∈ Prob)
    (hν : ν ∈ Prob) : ContinuousOn (fun θ => L (mix θ μ ν)) (Icc 0 1) := by
  have hemb : IsEmbedding ψ :=
    h.mono.isEmbedding_of_ordConnected (isPreconnected_range h.cont).ordConnected
  have hE : ∀ n : ℕ, ContinuousOn (fun θ => E (mix θ μ ν ^ n)) (Icc 0 1) := fun n => by
    rw [hemb.isInducing.continuousOn_iff]
    have : ContinuousOn (fun θ : ℝ => ∑ k ∈ Finset.range (n + 1),
        ((1 - θ) ^ k * θ ^ (n - k) * n.choose k) * integ ψ (μ ^ k * ν ^ (n - k))) (Icc 0 1) := by
      fun_prop
    refine this.congr fun θ hθ => ?_
    simp only [Function.comp]
    rw [h.eq _ (pow_mem (mix_mem hθ hμ hν) n), mix, add_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_pow, smul_pow, smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, map_smul, smul_eq_mul, mul_comm (n.choose k : ℝ)]
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / ε)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hL.close _ hμ)
  have hn0 : (0 : ℝ) < n := (div_nonneg hδ hε.le).trans_lt hn
  refine ⟨fun θ => E (mix θ μ ν ^ n) / n, (hE n).div_const _, fun θ hθ => hu ?_⟩
  have hm := mix_mem hθ hμ hν
  have h1 := hL.close _ (pow_mem hm n)
  rw [hL.pow hm] at h1
  rw [dist_comm, Real.dist_eq, show E (mix θ μ ν ^ n) / n - L (mix θ μ ν) =
    (E (mix θ μ ν ^ n) - n * L (mix θ μ ν)) / n by field_simp, abs_div, abs_of_pos hn0,
    div_lt_iff₀ hn0]
  rw [div_lt_iff₀ hε] at hn
  linarith

/-- A nontrivial mixture of two different points is not equivalent to one of them. -/
lemma Limit.point_strict (h : Approx ψ E δ) (hL : Limit E L δ) {x y s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (e : L (mix s (pt x) (pt y)) = x) : x = y := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have h0 : 0 ≤ 1 - s := by linarith [hs.2]
  have hmem : ∀ n : ℕ, 1 - (1 - s) ^ n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨by linarith [pow_le_one₀ (n := n) h0 (by linarith [hs.1])], by linarith [pow_nonneg h0 n]⟩
  have it : ∀ n : ℕ, L (mix (1 - (1 - s) ^ n) (pt x) (pt y)) = x := fun n => by
    induction n with
    | zero => simp [mix_zero, hL.point]
    | succ k ih =>
      have : mix (1 - (1 - s) ^ (k + 1)) (pt x) (pt y) =
          mix s (mix (1 - (1 - s) ^ k) (pt x) (pt y)) (pt y) := by
        simp only [mix, pow_succ]; module
      rw [this, hL.mix_congr h (mix_mem (hmem k) (pt_mem x) (pt_mem y)) (pt_mem x) (pt_mem y)
        (pt_mem y) (by rw [ih, hL.point]) rfl hs', e]
  have lim : Tendsto (fun n : ℕ => 1 - (1 - s) ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 (by linarith [hs.1])).const_sub 1
  have h1 := (hL.continuousOn_mix h (pt_mem x) (pt_mem y)) 1 (by simp)
  have h2 := h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim, Eventually.of_forall hmem⟩)
  simp only [mix_one, hL.point] at h2
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h2
  exact (it n).symm

/-! ### Representation of `L` by a utility function -/

lemma L_mix_mem (h : Approx ψ E δ) (hL : Limit E L δ) {a b θ : ℝ} (hab : a ≤ b)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : L (mix θ (pt a) (pt b)) ∈ Icc a b := by
  have self : ∀ x, mix θ (pt x) (pt x) = pt x := fun x => by simp only [mix]; module
  have swap : ∀ μ ν : A, mix θ μ ν = mix (1 - θ) ν μ := fun μ ν => by simp [mix, add_comm]
  have hθ' : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hp : L (pt a) ≤ L (pt b) := by rwa [hL.point, hL.point]
  constructor
  · have := hL.mix_le h (pt_mem a) (pt_mem b) (pt_mem a) hp hθ'
    rwa [← swap, ← swap, self, hL.point] at this
  · have := hL.mix_le h (pt_mem a) (pt_mem b) (pt_mem b) hp hθ
    rwa [self, hL.point] at this

lemma exists_mix (h : Approx ψ E δ) (hL : Limit E L δ) {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ θ ∈ Icc (0 : ℝ) 1, L (mix θ (pt a) (pt b)) = x := by
  have := intermediate_value_Icc (zero_le_one' ℝ) (hL.continuousOn_mix h (pt_mem a) (pt_mem b))
  simp only [mix_zero, mix_one, hL.point] at this
  exact this hx

lemma L_mix_strictMono (h : Approx ψ E δ) (hL : Limit E L δ) {a b θ θ' : ℝ} (hab : a < b)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) (hlt : θ < θ') :
    L (mix θ (pt a) (pt b)) < L (mix θ' (pt a) (pt b)) := by
  have h1 : 0 < 1 - θ := by linarith [hθ'.2]
  set s := (θ' - θ) / (1 - θ) with hs
  have hs1 : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) h1, (div_le_one h1).2 (by linarith [hθ'.2])⟩
  have hs2 : s ∈ Icc (0 : ℝ) 1 := ⟨hs1.1.le, hs1.2⟩
  have hs3 : s * (1 - θ) = θ' - θ := div_mul_cancel₀ _ h1.ne'
  have hm := mix_mem hθ (pt_mem a) (pt_mem b)
  have e : mix θ' (pt a) (pt b) = mix s (mix θ (pt a) (pt b)) (pt b) := by
    have h2 : 1 - θ' = (1 - s) * (1 - θ) := by linear_combination hs3
    have h3 : θ' = (1 - s) * θ + s := by linear_combination -hs3
    simp only [mix]
    rw [h2]
    nth_rewrite 1 [h3]
    module
  set x := L (mix θ (pt a) (pt b)) with hx
  have hxb := L_mix_mem h hL hab.le hθ
  have e2 : L (mix θ' (pt a) (pt b)) = L (mix s (pt x) (pt b)) := by
    rw [e]
    exact hL.mix_congr h hm (pt_mem x) (pt_mem b) (pt_mem b) (by rw [hL.point]) rfl hs2
  refine lt_of_le_of_ne ?_ fun he => ?_
  · rw [e2]
    exact (L_mix_mem h hL hxb.2 hs2).1
  · have h4 : x = b := hL.point_strict h hs1 (by rw [← e2, ← he])
    have h5 : mix θ (pt a) (pt b) = mix (1 - θ) (pt b) (pt a) := by simp [mix, add_comm]
    have h6 : b = a := hL.point_strict h ⟨h1, by linarith [hθ.1]⟩ (by rw [← h5, ← hx, h4])
    exact hab.ne' h6

/-- Probability measures supported in `[a, b]`. -/
noncomputable def ProbIcc (a b : ℝ) : Set A := convexHull ℝ (pt '' Icc a b)

lemma probIcc_subset (a b : ℝ) : ProbIcc a b ⊆ Prob :=
  convexHull_mono (image_subset_range _ _)

lemma pt_mem_Icc {a b x : ℝ} (hx : x ∈ Icc a b) : pt x ∈ ProbIcc a b :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

lemma integ_congr {u w : ℝ → ℝ} {a b : ℝ} (huw : ∀ x ∈ Icc a b, u x = w x) {μ : A}
    (hμ : μ ∈ ProbIcc a b) : integ u μ = integ w μ := by
  have hS : Convex ℝ {μ : A | integ u μ = integ w μ} := fun x hx y hy s t hs ht hst => by
    simp only [mem_ofPred_eq, map_add, map_smul] at hx hy ⊢
    rw [hx, hy]
  refine convexHull_min (s := pt '' Icc a b) ?_ hS hμ
  rintro _ ⟨x, hx, rfl⟩
  simpa using huw x hx

lemma exists_local (h : Approx ψ E δ) (hL : Limit E L δ) {a b : ℝ} (hab : a < b) :
    ∃ v : ℝ → ℝ, StrictMonoOn v (Icc a b) ∧
      ∀ μ ∈ ProbIcc a b, L μ ∈ Icc a b ∧ integ v μ = v (L μ) := by
  choose! v hv hLv using fun x (hx : x ∈ Icc a b) => exists_mix h hL hx
  have inj : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1,
      L (mix θ (pt a) (pt b)) = L (mix θ' (pt a) (pt b)) → θ = θ' := fun θ hθ θ' hθ' he => by
    rcases lt_trichotomy θ θ' with hlt | heq | hlt
    · exact absurd he (L_mix_strictMono h hL hab hθ hθ' hlt).ne
    · exact heq
    · exact absurd he (L_mix_strictMono h hL hab hθ' hθ hlt).ne'
  refine ⟨v, fun x hx y hy hxy => ?_, fun μ hμ => ?_⟩
  · by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := L_mix_strictMono h hL hab (hv y hy) (hv x hx) hlt
      rw [hLv x hx, hLv y hy] at this
      exact absurd this hxy.not_gt
    · have := hLv x hx
      rw [← heq, hLv y hy] at this
      exact hxy.ne' this
  · have hS : Convex ℝ {μ : A | μ ∈ Prob ∧ integ v μ ∈ Icc (0 : ℝ) 1 ∧
        L μ = L (mix (integ v μ) (pt a) (pt b))} := by
      rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ s t hs ht hst
      obtain rfl : s = 1 - t := by linarith
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
      refine ⟨prob_convex hx1 hy1 hs ht hst, ?_, ?_⟩
      · simpa using (convex_Icc (0 : ℝ) 1) hx2 hy2 hs ht hst
      · have h1 := hL.mix_congr h hx1 (mix_mem hx2 (pt_mem a) (pt_mem b)) hy1
          (mix_mem hy2 (pt_mem a) (pt_mem b)) hx3 hy3 ht1
        have h2 : mix t (mix (integ v x) (pt a) (pt b)) (mix (integ v y) (pt a) (pt b)) =
            mix (integ v ((1 - t) • x + t • y)) (pt a) (pt b) := by
          simp only [mix, map_add, map_smul, smul_eq_mul]; module
        rw [← h2, ← h1, mix]
    obtain ⟨-, h2, h3⟩ := convexHull_min (s := pt '' Icc a b) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨pt_mem x, by simpa using hv x hx, by rw [integ_pt, hL.point, hLv x hx]⟩) hS hμ
    have h4 : L μ ∈ Icc a b := h3 ▸ L_mix_mem h hL hab.le h2
    exact ⟨h4, inj _ h2 _ (hv _ h4) (by rw [← h3, hLv _ h4])⟩

/-- The utility is determined by its values at `0` and `1`. -/
lemma utility_unique (h : Approx ψ E δ) (hL : Limit E L δ) {a b a' b' : ℝ} {u w : ℝ → ℝ}
    (hu : ∀ μ ∈ ProbIcc a b, integ u μ = u (L μ)) (hw : ∀ μ ∈ ProbIcc a' b', integ w μ = w (L μ))
    (u0 : u 0 = 0) (u1 : u 1 = 1) (w0 : w 0 = 0) (w1 : w 1 = 1) {x : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b ∩ Icc a' b') (h1 : (1 : ℝ) ∈ Icc a b ∩ Icc a' b')
    (hx : x ∈ Icc a b ∩ Icc a' b') : u x = w x := by
  have key : ∀ y ∈ Icc a b ∩ Icc a' b', ∀ z ∈ Icc a b ∩ Icc a' b', ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * u y + θ * u z = u (L (mix θ (pt y) (pt z))) ∧
      (1 - θ) * w y + θ * w z = w (L (mix θ (pt y) (pt z))) := fun y hy z hz θ hθ => by
    have m1 : mix θ (pt y) (pt z) ∈ ProbIcc a b := (convex_convexHull ℝ _) (pt_mem_Icc hy.1)
      (pt_mem_Icc hz.1) (by linarith [hθ.2]) hθ.1 (by ring)
    have m2 : mix θ (pt y) (pt z) ∈ ProbIcc a' b' := (convex_convexHull ℝ _) (pt_mem_Icc hy.2)
      (pt_mem_Icc hz.2) (by linarith [hθ.2]) hθ.1 (by ring)
    exact ⟨by rw [← hu _ m1]; simp [mix], by rw [← hw _ m2]; simp [mix]⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · obtain ⟨θ, hθ, he⟩ := exists_mix h hL (a := x) (b := 1) (x := 0) ⟨hx0.le, zero_le_one⟩
    obtain ⟨k1, k2⟩ := key x hx 1 h1 θ hθ
    rw [he, u0, u1] at k1
    rw [he, w0, w1] at k2
    have : 1 - θ ≠ 0 := fun h' => by
      rw [h'] at k1
      linarith
    exact mul_left_cancel₀ this (by linarith)
  rcases le_or_gt x 1 with hx1 | hx1
  · obtain ⟨θ, hθ, he⟩ := exists_mix h hL (a := 0) (b := 1) (x := x) ⟨hx0, hx1⟩
    obtain ⟨k1, k2⟩ := key 0 h0 1 h1 θ hθ
    rw [he, u0, u1] at k1
    rw [he, w0, w1] at k2
    linarith
  · obtain ⟨θ, hθ, he⟩ := exists_mix h hL (a := 0) (b := x) (x := 1) ⟨zero_le_one, hx1.le⟩
    obtain ⟨k1, k2⟩ := key 0 h0 x hx θ hθ
    rw [he, u0, u1] at k1
    rw [he, w0, w1] at k2
    have : θ ≠ 0 := fun h' => by
      rw [h'] at k1
      linarith
    exact mul_left_cancel₀ this (by linarith)

lemma exists_probIcc {μ : A} (hμ : μ ∈ Prob) : ∃ N : ℕ, μ ∈ ProbIcc (-(N + 1)) (N + 1) := by
  have mono : ∀ {M N : ℕ}, M ≤ N → ProbIcc (-(M + 1)) (M + 1) ⊆ ProbIcc (-(N + 1)) (N + 1) :=
    fun {M N} hMN => convexHull_mono (image_mono (Icc_subset_Icc (by gcongr) (by gcongr)))
  refine prob_induction (S := {μ | ∃ N : ℕ, μ ∈ ProbIcc (-(N + 1)) (N + 1)}) ?_ (fun x => ?_) hμ
  · rintro x ⟨M, hx⟩ y ⟨N, hy⟩ s t hs ht hst
    exact ⟨max M N, (convex_convexHull ℝ _) (mono (le_max_left _ _) hx) (mono (le_max_right _ _) hy)
      hs ht hst⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge |x|
    have := abs_le.1 hN
    exact ⟨N, pt_mem_Icc ⟨by linarith, by linarith⟩⟩

theorem exists_utility (h : Approx ψ E δ) (hL : Limit E L δ) :
    ∃ u : ℝ → ℝ, StrictMono u ∧ u 0 = 0 ∧ u 1 = 1 ∧ ∀ μ ∈ Prob, integ u μ = u (L μ) := by
  have mem01 : ∀ N : ℕ, (0 : ℝ) ∈ Icc (-(N + 1 : ℝ)) (N + 1) ∧ (1 : ℝ) ∈ Icc (-(N + 1 : ℝ)) (N + 1) :=
    fun N => by
      have : (0 : ℝ) ≤ N := N.cast_nonneg
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have loc : ∀ N : ℕ, ∃ u : ℝ → ℝ, StrictMonoOn u (Icc (-(N + 1 : ℝ)) (N + 1)) ∧ u 0 = 0 ∧ u 1 = 1 ∧
      ∀ μ ∈ ProbIcc (-(N + 1 : ℝ)) (N + 1), L μ ∈ Icc (-(N + 1 : ℝ)) (N + 1) ∧
        integ u μ = u (L μ) := fun N => by
    obtain ⟨v, hv, hrep⟩ := exists_local h hL (a := -(N + 1 : ℝ)) (b := N + 1)
      (by have : (0 : ℝ) ≤ N := N.cast_nonneg
          linarith)
    have hc : 0 < v 1 - v 0 := sub_pos.2 (hv (mem01 N).1 (mem01 N).2 one_pos)
    refine ⟨fun x => (v 1 - v 0)⁻¹ * v x + -(v 1 - v 0)⁻¹ * v 0, fun x hx y hy hxy => ?_, by ring, ?_,
      fun μ hμ => ⟨(hrep μ hμ).1, ?_⟩⟩
    · have := mul_lt_mul_of_pos_left (hv hx hy hxy) (inv_pos.2 hc)
      simpa using this
    · field_simp
      ring
    · rw [integ_affine _ _ _ (probIcc_subset _ _ hμ), (hrep μ hμ).2]
  choose w wmono w0 w1 wrep using loc
  have agree : ∀ M N : ℕ, ∀ x, x ∈ Icc (-(M + 1 : ℝ)) (M + 1) → x ∈ Icc (-(N + 1 : ℝ)) (N + 1) →
      w M x = w N x := fun M N x hM hN =>
    utility_unique h hL (fun μ hμ => (wrep M μ hμ).2) (fun μ hμ => (wrep N μ hμ).2) (w0 M) (w1 M)
      (w0 N) (w1 N) ⟨(mem01 M).1, (mem01 N).1⟩ ⟨(mem01 M).2, (mem01 N).2⟩ ⟨hM, hN⟩
  have self : ∀ x : ℝ, x ∈ Icc (-((⌈|x|⌉₊ : ℕ) + 1 : ℝ)) ((⌈|x|⌉₊ : ℕ) + 1) := fun x => by
    have := abs_le.1 (Nat.le_ceil |x|)
    exact ⟨by linarith, by linarith⟩
  have eqN : ∀ N : ℕ, ∀ x ∈ Icc (-(N + 1 : ℝ)) (N + 1), w ⌈|x|⌉₊ x = w N x := fun N x hx =>
    agree _ _ x (self x) hx
  refine ⟨fun x => w ⌈|x|⌉₊ x, fun x y hxy => ?_, w0 _, w1 _, fun μ hμ => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (max |x| |y|)
    have h1 := abs_le.1 ((le_max_left _ _).trans hN)
    have h2 := abs_le.1 ((le_max_right _ _).trans hN)
    have m1 : x ∈ Icc (-(N + 1 : ℝ)) (N + 1) := ⟨by linarith, by linarith⟩
    have m2 : y ∈ Icc (-(N + 1 : ℝ)) (N + 1) := ⟨by linarith, by linarith⟩
    simp only [eqN N x m1, eqN N y m2]
    exact wmono N m1 m2 hxy
  · obtain ⟨N, hN⟩ := exists_probIcc hμ
    obtain ⟨h1, h2⟩ := wrep N μ hN
    simp only [eqN N _ h1]
    rw [← h2]
    exact integ_congr (eqN N) hN

/-- The logarithm of the power mean of exponent `p`: `log (∫ exp (p x)) / p`, or the mean. -/
noncomputable def K (p : ℝ) (μ : A) : ℝ :=
  if p = 0 then integ id μ else Real.log (integ (fun x => Real.exp (p * x)) μ) / p

theorem exists_exponent (h : Approx ψ E δ) (hL : Limit E L δ) :
    ∃ p : ℝ, ∀ μ ∈ Prob, L μ = K p μ := by
  obtain ⟨u, umono, u0, u1, urep⟩ := exists_utility h hL
  -- translation
  have shift : ∀ a x : ℝ, u (x + a) = u a + (u (a + 1) - u a) * u x := fun a x => by
    have hc : 0 < u (a + 1) - u a := sub_pos.2 (umono (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    have h1 := abs_le.1 hN
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have := utility_unique h hL (a := -(N + 1 : ℝ)) (b := N + 1) (a' := -(N + 1 : ℝ)) (b' := N + 1)
      (u := u) (w := fun x => (u (a + 1) - u a)⁻¹ * u (x + a) + -(u (a + 1) - u a)⁻¹ * u a) (x := x)
      (fun μ hμ => urep μ (probIcc_subset _ _ hμ)) (fun μ hμ => by
        have hμ' := probIcc_subset _ _ hμ
        rw [integ_affine (fun x => u (x + a)) _ _ hμ', ← integ_shift u a hμ',
          urep _ (mul_mem (pt_mem a) hμ'), hL.mul _ (pt_mem a) _ hμ', hL.point, add_comm a (L μ)])
      u0 u1 (by simp) (by rw [add_comm (1 : ℝ) a]; field_simp; ring)
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [this]
    field_simp
    ring
  have cont : Continuous u := by
    have hconv : Convex ℝ (range u) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ s t hs ht hst
      have hm := prob_convex (pt_mem x) (pt_mem y) hs ht hst
      exact ⟨L (s • pt x + t • pt y), by rw [← urep _ hm]; simp⟩
    exact (umono.isEmbedding_of_ordConnected hconv.ordConnected).continuous
  set k := u 2 - 2 with hk
  have hβ : ∀ a, u (a + 1) - u a = 1 + k * u a := fun a => by
    have h1 := shift a 1
    have h2 := shift 1 a
    rw [show (1 : ℝ) + 1 = 2 by norm_num, u1] at h2
    rw [h2, hk]
    ring
  have hpos : ∀ a, 0 < 1 + k * u a := fun a => by
    rw [← hβ]; exact sub_pos.2 (umono (by linarith))
  let f : ℝ →+ ℝ :=
    { toFun := fun x => Real.log (1 + k * u x)
      map_zero' := by simp [u0]
      map_add' := fun x y => by
        rw [← Real.log_mul (hpos x).ne' (hpos y).ne', add_comm x y, shift x y, hβ]
        congr 1
        ring }
  have fcont : Continuous f :=
    Continuous.log (by fun_prop) fun x => (hpos x).ne'
  have hexp : ∀ x, 1 + k * u x = Real.exp (f 1 * x) := fun x => by
    have h1 : f x = f 1 * x := by
      have := map_real_smul f fcont x 1
      simpa [mul_comm] using this
    rw [← h1]
    exact (Real.exp_log (hpos x)).symm
  refine ⟨f 1, fun μ hμ => ?_⟩
  by_cases hp : f 1 = 0
  · have hk0 : k = 0 := by
      have := hexp 1
      rw [hp, u1] at this
      simpa using this
    have add : ∀ x y, u (x + y) = u x + u y := fun x y => by
      rw [shift y x, hβ, hk0]; ring
    have hid : ∀ x, u x = x := fun x => by
      have := map_real_smul (AddMonoidHom.mk' u add) cont x 1
      simpa [u1] using this
    have h1 := urep μ hμ
    rw [show u = id from funext hid] at h1
    rw [K, ite_eq_left hp, h1, id]
  · have h1 : integ (fun x => Real.exp (f 1 * x)) μ = Real.exp (f 1 * L μ) := by
      rw [show (fun x => Real.exp (f 1 * x)) = fun x => k * u x + 1 from
        funext fun x => by rw [← hexp]; ring, integ_affine _ _ _ hμ, urep μ hμ, ← hexp]
      ring
    rw [K, ite_eq_right hp, h1, Real.log_exp]
    field_simp

/-- A strict certainty equivalent that is additive up to `δ` on products is within `δ` of an
entropic certainty equivalent. -/
theorem Approx.close (h : Approx ψ E δ) : ∃ p : ℝ, ∀ μ ∈ Prob, |E μ - K p μ| ≤ δ := by
  obtain ⟨L, hL⟩ := h.exists_limit
  obtain ⟨p, hp⟩ := exists_exponent h hL
  exact ⟨p, fun μ hμ => hp μ hμ ▸ hL.close μ hμ⟩

end PowerMeanStability
