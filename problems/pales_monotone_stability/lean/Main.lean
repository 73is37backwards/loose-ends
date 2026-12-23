module

public import problems.pales_monotone_stability.lean.Block

/-!
# Monotone maps are not Hyers–Ulam stable in dimension at least two

An answer to an open problem of Zs. Páles (Report of Meeting, The Nineteenth Katowice–Debrecen
Winter Seminar, Ann. Math. Sil. 33 (2019)).
-/

@[expose] public section

namespace MonotoneStability

open Real Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` is `ε`-nondecreasing on `D` in the sense of Páles. -/
def EpsMonotoneOn (ε : ℝ) (D : Set E) (p : E → E) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, -ε * ‖x - y‖ ≤ ⟪p x - p y, x - y⟫

/-- `q` is nondecreasing (monotone) on `D`. -/
def MonoOn (D : Set E) (q : E → E) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ⟪q x - q y, x - y⟫

/-- `f` is convex on `D` up to the error `ε t (1 - t) ‖x - y‖`. -/
def EpsConvexOn (ε : ℝ) (D : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + ε * t * (1 - t) * ‖x - y‖

lemma ApproxSub.epsMonotoneOn {K : ℝ} {D : Set E} {f : E → ℝ} {p : E → E}
    (h : ApproxSub K D f p) : EpsMonotoneOn (2 * K) D p := fun x hx y hy => by
  have h1 := h x hx y hy
  have h2 := h y hy x hx
  rw [← neg_sub x y, inner_neg_right, norm_neg] at h1
  rw [inner_sub_left]
  linarith

lemma ApproxSub.epsConvexOn {K : ℝ} {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} {p : E → E}
    (h : ApproxSub K D f p) : EpsConvexOn (2 * K) D f := fun x hx y hy t h0 h1 => by
  have hz : t • x + (1 - t) • y ∈ D := hD hx hy h0 (by linarith) (by ring)
  set z := t • x + (1 - t) • y with hzdef
  have h2 := h z hz x hx
  have h3 := h z hz y hy
  have hx' : x - z = (1 - t) • (x - y) := by rw [hzdef]; module
  have hy' : y - z = (-t) • (x - y) := by rw [hzdef]; module
  rw [hx', real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by linarith)] at h2
  rw [hy', real_inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg h0] at h3
  nlinarith [mul_le_mul_of_nonneg_left h2 h0,
    mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - t)]

/-- Points of `D` whose heights increase and are cofinal in the heights of `D`. -/
lemma exists_heights {D : Set E} (hD : IsOpen D) (hne : D.Nonempty) {e : E} (he : ‖e‖ = 1) :
    ∃ y : ℕ → E, (∀ n, y n ∈ D) ∧ (∀ n, ⟪e, y n⟫ < ⟪e, y (n + 1)⟫) ∧
      ∀ x ∈ D, ∃ n, ⟪e, x⟫ < ⟪e, y n⟫ := by
  have hup : ∀ x ∈ D, ∃ z ∈ D, ⟪e, x⟫ < ⟪e, z⟫ := fun x hx => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hD x hx
    refine ⟨x + (r / 2) • e, hb ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      linarith
  obtain ⟨a, ha⟩ := hne
  obtain ⟨u, hu⟩ := exists_surjective_nat ℚ
  have hnext : ∀ (n : ℕ) (x : D), ∃ z : D, ⟪e, (x : E)⟫ < ⟪e, (z : E)⟫ ∧
      ((∃ w ∈ D, (u n : ℝ) < ⟪e, w⟫) → (u n : ℝ) < ⟪e, (z : E)⟫) := fun n x => by
    obtain ⟨z, hz, hxz⟩ := hup x x.2
    by_cases hw : ∃ w ∈ D, (u n : ℝ) < ⟪e, w⟫
    · obtain ⟨w, hwD, huw⟩ := hw
      rcases le_total ⟪e, z⟫ ⟪e, w⟫ with h | h
      · exact ⟨⟨w, hwD⟩, hxz.trans_le h, fun _ => huw⟩
      · exact ⟨⟨z, hz⟩, hxz, fun _ => huw.trans_le h⟩
    · exact ⟨⟨z, hz⟩, hxz, fun h => (hw h).elim⟩
  choose F hF1 hF2 using hnext
  let y : ℕ → D := fun n => Nat.rec (motive := fun _ => D) ⟨a, ha⟩ (fun n x => F n x) n
  refine ⟨fun n => y n, fun n => (y n).2, fun n => ?_, fun x hx => ?_⟩
  · exact hF1 n (y n)
  · obtain ⟨z, hz, hxz⟩ := hup x hx
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hxz
    obtain ⟨n, rfl⟩ := hu c
    exact ⟨n + 1, hc1.trans (hF2 n (y n) ⟨z, hz, hc2⟩)⟩

/-- Gluing. Countably many functions with approximate subgradients are glued along an increasing
sequence of balls. -/
lemma glue {D : Set E} {e : E} (he : ‖e‖ = 1) {y : ℕ → E}
    (hy : ∀ n, ⟪e, y n⟫ < ⟪e, y (n + 1)⟫) (hcof : ∀ x ∈ D, ∃ n, ⟪e, x⟫ < ⟪e, y n⟫)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : ∀ n, ρ n ≤ (⟪e, y (n + 1)⟫ - ⟪e, y n⟫) / 4)
    (hρ' : ∀ n, ρ (n + 1) ≤ (⟪e, y (n + 1)⟫ - ⟪e, y n⟫) / 4)
    {K : ℝ} {F : ℕ → E → ℝ} {P : ℕ → E → E} {B : ℕ → ℝ} (hB0 : ∀ n, 0 ≤ B n)
    (hsub : ∀ n, ApproxSub K Set.univ (F n) (P n)) (hB : ∀ n x, |F n x| ≤ B n * (1 + ‖x‖)) :
    ∃ (f : E → ℝ) (p : E → E) (w : ℕ → E), ApproxSub K D f p ∧
      ∀ n, ∀ x ∈ D, ‖x - y n‖ ≤ ρ n → p x = P n x + w n := by
  classical
  set h : ℕ → ℝ := fun n => ⟪e, y n⟫ with hh
  have hmono : StrictMono h := strictMono_nat_of_lt_succ hy
  set g : ℕ → ℝ := fun n => (h (n + 1) - h n) / 4 with hg
  have hg0 : ∀ n, 0 < g n := fun n => by have := hy n; simp only [hg, hh]; linarith
  set τ : ℕ → ℝ := fun n => (h n + h (n + 1)) / 2 with hτ
  set R : ℕ → ℝ := fun n => n + 1 + ∑ i ∈ range (n + 2), (ρ i + ‖y i‖) with hR
  have hR0 : ∀ n, 0 ≤ R n := fun n =>
    add_nonneg (by positivity) (sum_nonneg fun i _ => add_nonneg (hρ0 i) (norm_nonneg _))
  set G : ℕ → ℝ := fun n => ∑ i ∈ range (n + 2), B i * (1 + R n) with hG
  have hFG : ∀ n i x, i ≤ n + 1 → ‖x‖ ≤ R n → |F i x| ≤ G n := fun n i x hi hx => by
    have h1 : B i * (1 + ‖x‖) ≤ B i * (1 + R n) :=
      mul_le_mul_of_nonneg_left (by linarith) (hB0 i)
    refine (hB i x).trans (h1.trans ?_)
    exact single_le_sum (f := fun i => B i * (1 + R n))
      (fun j _ => mul_nonneg (hB0 j) (by linarith [hR0 n])) (mem_range.2 (by omega))
  have hG0 : ∀ n, 0 ≤ G n := fun n =>
    sum_nonneg fun j _ => mul_nonneg (hB0 j) (by linarith [hR0 n])
  set lam : ℕ → ℝ := fun n => 2 * G n / g n with hlam
  have hlam0 : ∀ n, 0 ≤ lam n := fun n => div_nonneg (by linarith [hG0 n]) (hg0 n).le
  have hlamg : ∀ n, lam n * g n = 2 * G n := fun n => div_mul_cancel₀ _ (hg0 n).ne'
  set A : ℕ → E → ℝ := fun n x => ∑ m ∈ range n, lam m * (⟪e, x⟫ - τ m) with hA
  set σ : ℕ → ℝ := fun n => ∑ m ∈ range n, lam m with hσ
  have hAσ : ∀ n x z, A n z = A n x + ⟪σ n • e, z - x⟫ := fun n x z => by
    rw [real_inner_smul_left, inner_sub_right]
    simp only [hA, hσ, sum_mul]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  set Φ : ℕ → E → ℝ := fun n x => F n x + A n x with hΦ
  -- going down: above the height of `x` the values decrease
  have hdown : ∀ n x, ⟪e, x⟫ ≤ τ n - g n → ‖x‖ ≤ R n → Φ (n + 1) x ≤ Φ n x := fun n x h1 h2 => by
    have h3 := abs_le.1 (hFG n n x (by omega) h2)
    have h4 := abs_le.1 (hFG n (n + 1) x le_rfl h2)
    have h5 : A (n + 1) x = A n x + lam n * (⟪e, x⟫ - τ n) := by simp only [hA, sum_range_succ]
    have h6 : lam n * (⟪e, x⟫ - τ n) ≤ lam n * (-g n) :=
      mul_le_mul_of_nonneg_left (by linarith) (hlam0 n)
    simp only [hΦ]
    linarith [hlamg n]
  have hup : ∀ n x, τ n + g n ≤ ⟪e, x⟫ → ‖x‖ ≤ R n → ∀ j ≤ n, Φ j x ≤ Φ (n + 1) x := by
    intro n x h1 h2 j hj
    have h3 := abs_le.1 (hFG n j x (by omega) h2)
    have h4 := abs_le.1 (hFG n (n + 1) x le_rfl h2)
    have h5 : A (n + 1) x = A n x + lam n * (⟪e, x⟫ - τ n) := by simp only [hA, sum_range_succ]
    have h6 : lam n * g n ≤ lam n * (⟪e, x⟫ - τ n) :=
      mul_le_mul_of_nonneg_left (by linarith) (hlam0 n)
    have h7 : A j x ≤ A n x := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono hj) fun m hm _ => ?_
      refine mul_nonneg (hlam0 m) ?_
      have h8 : h m ≤ h n := hmono.monotone (mem_range.1 hm).le
      have h9 : h (m + 1) ≤ h (n + 1) := hmono.monotone (by have := mem_range.1 hm; omega)
      have := hg0 n
      simp only [hτ] at h1 ⊢
      linarith
    simp only [hΦ]
    linarith [hlamg n]
  have hτg : ∀ n, τ n - g n = h n + g n := fun n => by simp only [hτ, hg]; ring
  have hτg' : ∀ n, τ n + g n = h (n + 1) - g n := fun n => by simp only [hτ, hg]; ring
  have hyR : ∀ n i, i ≤ n + 1 → ρ i + ‖y i‖ ≤ R n := fun n i hi => by
    have h1 := single_le_sum (f := fun i => ρ i + ‖y i‖)
      (fun j _ => add_nonneg (hρ0 j) (norm_nonneg _))
      (mem_range.2 (show i < n + 2 by omega))
    simp only [hR]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- the maximal index on the `n`-th ball is `n`
  have hball : ∀ n x, ‖x - y n‖ ≤ ρ n → ∀ j, Φ j x ≤ Φ n x := by
    intro n x hx
    have h1 : ‖x‖ ≤ ρ n + ‖y n‖ := by
      have := norm_le_norm_add_norm_sub' x (y n)
      linarith
    have h2 : |⟪e, x⟫ - h n| ≤ ρ n := by
      have := abs_real_inner_le_norm e (x - y n)
      rw [he, one_mul, inner_sub_right] at this
      exact this.trans hx
    have h2 := abs_le.1 h2
    have hge : ∀ k, Φ (n + k) x ≤ Φ n x := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine (hdown (n + k) x ?_ (h1.trans (hyR _ _ (by omega)))).trans ih
        rw [hτg]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have := hρ n
          simp only [add_zero, hg]
          linarith
        · have h3 : h (n + 1) ≤ h (n + k) := hmono.monotone (by omega)
          have h4 := hρ n
          have h5 := hg0 (n + k)
          have h6 := hg0 n
          simp only [hg] at h6
          linarith
    intro j
    rcases le_total n j with hj | hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hge k
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact le_rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        refine hup m x ?_ (h1.trans (hyR _ _ le_rfl)) j (by omega)
        rw [hτg']
        have := hρ' m
        simp only [hg]
        linarith
  have hsel : ∀ x, ∃ i, x ∈ D → (∀ j, Φ j x ≤ Φ i x) ∧ ∀ n, ‖x - y n‖ ≤ ρ n → i = n := by
    intro x
    by_cases hx : x ∈ D
    swap
    · exact ⟨0, fun h => (hx h).elim⟩
    by_cases hn : ∃ n, ‖x - y n‖ ≤ ρ n
    · obtain ⟨n, hn⟩ := hn
      refine ⟨n, fun _ => ⟨hball n x hn, fun k hk => ?_⟩⟩
      have hd : ∀ a b : ℕ, a < b → ‖x - y a‖ ≤ ρ a → ‖x - y b‖ ≤ ρ b → False := by
        intro a b hab h1 h2
        obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
        have h3 := abs_real_inner_le_norm e (x - y a)
        have h4 := abs_real_inner_le_norm e (x - y (m + 1))
        rw [he, one_mul, inner_sub_right] at h3 h4
        have h3 := abs_le.1 (h3.trans h1)
        have h4 := abs_le.1 (h4.trans h2)
        have h5 : h (a + 1) ≤ h (m + 1) := hmono.monotone (by omega)
        have h6 : h a ≤ h m := hmono.monotone (by omega)
        have h7 := hρ a
        have h8 := hρ' m
        have h9 := hy a
        have h10 := hy m
        simp only [hh] at h5 h6
        linarith
      rcases lt_trichotomy n k with h | h | h
      · exact (hd n k h hn hk).elim
      · exact h
      · exact (hd k n h hk hn).elim
    · obtain ⟨m, hm⟩ := hcof x hx
      obtain ⟨l, hl⟩ := exists_nat_ge ‖x‖
      obtain ⟨i, _, hi⟩ := exists_max_image (range (m + l + 1)) (fun j => Φ j x) ⟨0, by simp⟩
      refine ⟨i, fun _ => ⟨fun j => ?_, fun n h => (hn ⟨n, h⟩).elim⟩⟩
      rcases Nat.lt_or_ge j (m + l + 1) with hj | hj
      · exact hi j (mem_range.2 hj)
      · refine le_trans ?_ (hi (m + l) (mem_range.2 (by omega)))
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m + l ≤ j by omega)
        clear hj
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          refine (hdown (m + l + k) x ?_ ?_).trans ih
          · rw [hτg]
            have h1 : h m ≤ h (m + l + k) := hmono.monotone (by omega)
            have h2 := hg0 (m + l + k)
            simp only [hh] at h1 ⊢
            linarith
          · have h1 : 0 ≤ ∑ i ∈ range (m + l + k + 2), (ρ i + ‖y i‖) :=
              sum_nonneg fun i _ => add_nonneg (hρ0 i) (norm_nonneg _)
            simp only [hR]
            push_cast
            have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            linarith
  choose i hi using hsel
  refine ⟨fun x => Φ (i x) x, fun x => P (i x) x + σ (i x) • e, fun n => σ n • e,
    fun x hx z hz => ?_, fun n x hx hn => ?_⟩
  · refine le_trans ?_ ((hi z hz).1 (i x))
    have h1 := hsub (i x) x trivial z trivial
    have h2 := hAσ (i x) x z
    simp only [hΦ]
    rw [inner_add_left]
    linarith
  · simp only
    rw [(hi x hx).2 n hn]

lemma exists_orthonormal_pair (hE : 1 < Module.rank ℝ E) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hE)
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  obtain ⟨b, hb⟩ := exists_linearIndependent_pair_of_one_lt_rank hE ha
  have hc : b - (⟪a, b⟫ / ⟪a, a⟫) • a ≠ 0 := fun h => by
    have h1 := LinearIndependent.pair_iff.1 hb (-(⟪a, b⟫ / ⟪a, a⟫)) 1 (by rw [← h]; module)
    exact one_ne_zero h1.2
  refine ⟨(‖a‖⁻¹ : ℝ) • a, (‖b - (⟪a, b⟫ / ⟪a, a⟫) • a‖⁻¹ : ℝ) • (b - (⟪a, b⟫ / ⟪a, a⟫) • a),
    norm_smul_inv_norm ha, norm_smul_inv_norm hc, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    div_mul_cancel₀ _ (inner_self_ne_zero.2 ha), sub_self, mul_zero, mul_zero]

/-- The number of points of the `n`-th block. -/
def size (n : ℕ) : ℕ := 3 ^ (n + 1)

lemma three_le_size (n : ℕ) : 3 ≤ size n := Nat.le_self_pow (by omega) 3

lemma three_le_size' (n : ℕ) : (3 : ℝ) ≤ size n := by exact_mod_cast three_le_size n

lemma le_log_size (n : ℕ) : (n : ℝ) + 1 ≤ log (size n) := by
  have h3 : (1 : ℝ) ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_one_lt_d9.trans (by norm_num)).le
  rw [size]
  push_cast
  rw [log_pow]
  push_cast
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The points of the `n`-th block, which lies in the ball of radius `r` about `y`. -/
noncomputable def node (e₁ e₂ y : E) (r : ℝ) (n k : ℕ) : E :=
  pt e₁ e₂ y (r / (size n + 1)) (1 / (size n : ℝ) ^ 2) k

lemma beta_mul (n : ℕ) : 1 / (size n : ℝ) ^ 2 * (size n : ℝ) ^ 2 = 1 := by
  have := three_le_size' n
  field_simp

lemma beta_pos (n : ℕ) : 0 < 1 / (size n : ℝ) ^ 2 := by
  have := three_le_size' n
  positivity

lemma scale_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < r / (size n + 1) := by positivity

lemma norm_node_sub_le {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (y : E) {r : ℝ} (hr : 0 < r)
    {n k : ℕ} (hk : k ≤ size n) : ‖node e₁ e₂ y r n k - y‖ ≤ r := by
  have h3 : (k : ℝ) ≤ size n := by exact_mod_cast hk
  have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := three_le_size' n
  have h5 : 1 / (size n : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by gcongr) (beta_pos n).le).trans_eq (beta_mul n)
  have h6 : r / (size n + 1) * (size n + 1) = r := div_mul_cancel₀ _ (by linarith)
  rw [node, pt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (scale_pos hr n).le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (scale_pos hr n).le).trans_eq h6
  rw [norm_smul, norm_smul, h₁, h₂, Real.norm_of_nonneg h4,
    Real.norm_of_nonneg (mul_nonneg (beta_pos n).le (by positivity))]
  linarith

/-- A function and a map that contain a translate of every block. -/
structure IsFamily (D : Set E) (e₁ e₂ : E) (y : ℕ → E) (ρ : ℕ → ℝ) (f : E → ℝ) (p : E → E)
    (w : ℕ → E) : Prop where
  sub : ApproxSub 2 D f p
  mem : ∀ n k, k ≤ size n → node e₁ e₂ (y n) (ρ n) n k ∈ D
  eq : ∀ n k, 1 ≤ k → k ≤ size n →
    p (node e₁ e₂ (y n) (ρ n) n k) = val e₁ e₂ (1 / (size n : ℝ) ^ 2) k + w n

lemma exists_family {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : ⟪e₁, e₂⟫ = 0) {D : Set E}
    {y : ℕ → E} (hy : ∀ n, ⟪e₁, y n⟫ < ⟪e₁, y (n + 1)⟫)
    (hcof : ∀ x ∈ D, ∃ n, ⟪e₁, x⟫ < ⟪e₁, y n⟫) {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n)
    (hρ : ∀ n, ρ n ≤ (⟪e₁, y (n + 1)⟫ - ⟪e₁, y n⟫) / 4)
    (hρ' : ∀ n, ρ (n + 1) ≤ (⟪e₁, y (n + 1)⟫ - ⟪e₁, y n⟫) / 4)
    (hρD : ∀ n, ∀ x, ‖x - y n‖ ≤ ρ n → x ∈ D) :
    ∃ f p w, IsFamily D e₁ e₂ y ρ f p w := by
  have hblock := fun n => exists_block h₁ h₂ h (y n) (scale_pos (hρ0 n) n) (beta_pos n)
    (show 1 ≤ size n by have := three_le_size n; omega)
  choose F P B hB0 hsub hP hB using hblock
  obtain ⟨f, p, w, hfp, hpw⟩ := glue h₁ hy hcof (fun n => (hρ0 n).le) hρ hρ' hB0 hsub hB
  have hball := fun n k (hk : k ≤ size n) => norm_node_sub_le h₁ h₂ (y n) (hρ0 n) hk
  refine ⟨f, p, w, hfp, fun n k hk => hρD n _ (hball n k hk), fun n k h1 hk => ?_⟩
  rw [hpw n _ (hρD n _ (hball n k hk)) (hball n k hk), node, hP n k h1 hk]

lemma IsFamily.scale {D : Set E} {e₁ e₂ : E} {y : ℕ → E} {ρ : ℕ → ℝ} {f : E → ℝ} {p : E → E}
    {w : ℕ → E} (hF : IsFamily D e₁ e₂ y ρ f p w) {ε : ℝ} (hε : 0 < ε) :
    ApproxSub (ε / 2) D (fun x => ε / 4 * f x) (fun x => (ε / 4) • p x) := fun x hx z hz => by
  have := mul_le_mul_of_nonneg_left (hF.sub x hx z hz) (by linarith : 0 ≤ ε / 4)
  simp only [real_inner_smul_left]
  linarith

/-- No monotone map is at finite distance from the map of a family. -/
lemma IsFamily.monotone_far {D : Set E} {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : ⟪e₁, e₂⟫ = 0) {y : ℕ → E} {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) {f : E → ℝ} {p : E → E}
    {w : ℕ → E} (hF : IsFamily D e₁ e₂ y ρ f p w) {ε : ℝ} (hε : 0 < ε) {q : E → E}
    (hq : MonoOn D q) (C : ℝ) : ∃ x ∈ D, C < ‖(ε / 4) • p x - q x‖ := by
  have hc : 0 < ε / 4 := by linarith
  by_contra! hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * (C / (ε / 4)))
  have h3 := log_le_of_monotone h₁ h₂ h (y n) (w n) (scale_pos (hρ0 n) n) (beta_pos n)
    (show 1 ≤ size n by have := three_le_size n; omega) (beta_mul n).le
    (q := fun x => (ε / 4)⁻¹ • q x) (C := C / (ε / 4)) (fun k h1 hk => ?_) (fun k h1 hk => ?_)
  · linarith [le_log_size n]
  · rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hc.le) (hq _ (hF.mem n _ hk) _ (hF.mem n _ hk.le))
  · have h4 := hcon _ (hF.mem n k hk)
    rw [hF.eq n k h1 hk] at h4
    rw [node] at h4
    set x := pt e₁ e₂ (y n) (ρ n / (size n + 1)) (1 / (size n : ℝ) ^ 2) k
    set v := val e₁ e₂ (1 / (size n : ℝ) ^ 2) k + w n
    rw [show v - (ε / 4)⁻¹ • q x = (ε / 4)⁻¹ • ((ε / 4) • v - q x) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul],
      norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h4 hc.le

/-- If a convex function approximates the function of a family up to a Lipschitz and a bounded
error, then only finitely many blocks are large compared with the bounded error. -/
lemma IsFamily.convex_far {D : Set E} {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : ⟪e₁, e₂⟫ = 0) {y : ℕ → E} {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) {f : E → ℝ} {p : E → E}
    {w : ℕ → E} (hF : IsFamily D e₁ e₂ y ρ f p w) {ε : ℝ} (hε : 0 < ε) {g : E → ℝ}
    (hg : ConvexOn ℝ D g) {L m : ℝ} (hm : 0 ≤ m)
    (hcon : ∀ x ∈ D, ∀ z ∈ D,
      |(ε / 4 * f x - g x) - (ε / 4 * f z - g z)| ≤ L * ‖x - z‖ + m) {n : ℕ}
    (hn : 2 * size n * (m / (ε / 4)) ≤ ρ n / (size n + 1)) :
    (n : ℝ) + 1 ≤ 7 + 12 * (2 + |L| / (ε / 4)) := by
  have hc : 0 < ε / 4 := by linarith
  have hg' : ConvexOn ℝ D (fun x => (ε / 4)⁻¹ * g x + ⟪-w n, x⟫) := by
    refine (hg.smul (inv_nonneg.2 hc.le)).add ⟨hg.1, fun x _ z _ a b _ _ _ => le_of_eq ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  refine (le_log_size n).trans (log_le_of_convex h₁ h₂ h (y n) (scale_pos (hρ0 n) n) (beta_pos n)
    (show 2 ≤ size n by have := three_le_size n; omega) (beta_mul n).le hg' (by positivity)
    (by positivity) hn (fun k _ hk => hF.mem n k hk) (fun k h1 hk z hz => ?_))
  have h4 := hF.sub _ (hF.mem n k hk) z hz
  rw [hF.eq n k h1 hk, inner_add_left] at h4
  have h5 := (abs_le.1 (hcon z hz _ (hF.mem n k hk))).2
  rw [node] at h4 h5
  set x := pt e₁ e₂ (y n) (ρ n / (size n + 1)) (1 / (size n : ℝ) ^ 2) k
  have h6 : ⟪-w n, z⟫ = ⟪-w n, x⟫ - ⟪w n, z - x⟫ := by
    rw [inner_neg_left, inner_neg_left, inner_sub_right]
    ring
  have h7 : (ε / 4)⁻¹ * (ε / 4 * f z - g z - (ε / 4 * f x - g x))
      ≤ (ε / 4)⁻¹ * (|L| * ‖z - x‖ + m) := by
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) (inv_nonneg.2 hc.le)
    have := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg (z - x))
    linarith
  have h8 : (ε / 4)⁻¹ * (ε / 4 * f z - g z - (ε / 4 * f x - g x))
      = f z - f x - (ε / 4)⁻¹ * g z + (ε / 4)⁻¹ * g x := by
    field_simp
    ring
  have h9 : (ε / 4)⁻¹ * (|L| * ‖z - x‖ + m) = |L| / (ε / 4) * ‖z - x‖ + m / (ε / 4) := by
    rw [div_eq_inv_mul, div_eq_inv_mul]
    ring
  rw [h8, h9] at h7
  rw [h6]
  linarith

/-- **Main theorem.** On every nonempty open subset `D` of a real inner product space of dimension
at least two there are a function `f` and a map `p` such that `p` is a selection of approximate
subgradients of `f`, no monotone map is at finite uniform distance from `p`, and, when `D` is
convex, `f` is not the sum of a convex function and a Lipschitz function. -/
theorem exists_unstable (hE : 1 < Module.rank ℝ E) {D : Set E} (hD : IsOpen D)
    (hne : D.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : E → ℝ) (p : E → E), ApproxSub (ε / 2) D f p ∧ EpsMonotoneOn ε D p ∧
      (Convex ℝ D → EpsConvexOn ε D f) ∧
      (∀ q : E → E, MonoOn D q → ∀ C : ℝ, ∃ x ∈ D, C < ‖p x - q x‖) ∧
      (∀ g : E → ℝ, ConvexOn ℝ D g → ∀ L : ℝ,
        ∃ x ∈ D, ∃ z ∈ D, L * ‖x - z‖ < |(f x - g x) - (f z - g z)|) := by
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := exists_orthonormal_pair hE
  obtain ⟨y, hyD, hy, hcof⟩ := exists_heights hD hne h₁
  have hρ : ∀ n, ∃ r, 0 < r ∧ r ≤ (⟪e₁, y (n + 1)⟫ - ⟪e₁, y n⟫) / 4 ∧
      (∀ m, n = m + 1 → r ≤ (⟪e₁, y (m + 1)⟫ - ⟪e₁, y m⟫) / 4) ∧
      ∀ x, ‖x - y n‖ ≤ r → x ∈ D := fun n => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hD (y n) (hyD n)
    have h3 := hy n
    have h4 : 0 < (⟪e₁, y (n - 1 + 1)⟫ - ⟪e₁, y (n - 1)⟫) / 4 := by
      have := hy (n - 1)
      linarith
    refine ⟨min (r / 2) (min ((⟪e₁, y (n + 1)⟫ - ⟪e₁, y n⟫) / 4)
      ((⟪e₁, y (n - 1 + 1)⟫ - ⟪e₁, y (n - 1)⟫) / 4)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) h4)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · rintro m rfl
      exact (min_le_right _ _).trans (min_le_right _ _)
    · intro x hx
      refine hb ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have := hx.trans (min_le_left _ _)
      linarith
  choose ρ hρ0 hρ2 hρ3 hρD using hρ
  obtain ⟨f, p, w, hF⟩ :=
    exists_family h₁ h₂ h hy hcof hρ0 hρ2 (fun n => hρ3 (n + 1) n rfl) hρD
  have hfp := hF.scale hε
  have h2 : 2 * (ε / 2) = ε := by ring
  refine ⟨fun x => ε / 4 * f x, fun x => (ε / 4) • p x, hfp, by simpa only [h2] using hfp.epsMonotoneOn,
    fun hcv => by simpa only [h2] using hfp.epsConvexOn hcv, fun q hq C => hF.monotone_far h₁ h₂ h hρ0 hε hq C, ?_⟩
  intro g hg L
  by_contra! hcon
  obtain ⟨n, hn⟩ := exists_nat_ge (7 + 12 * (2 + |L| / (ε / 4)))
  have h3 := hF.convex_far h₁ h₂ h hρ0 hε hg (L := L) (m := 0) le_rfl
    (fun x hx z hz => by simpa using hcon x hx z hz) (n := n)
    (by simpa using (scale_pos (hρ0 n) n).le)
  linarith

/-- On the whole space the function can be chosen so that it is not the sum of a convex, a
Lipschitz and a bounded function. -/
theorem exists_not_convex_add_lipschitz_add_bounded (hE : 1 < Module.rank ℝ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : E → ℝ, EpsConvexOn ε Set.univ f ∧
      ¬ ∃ g l b : E → ℝ, ConvexOn ℝ Set.univ g ∧ (∃ L : ℝ, ∀ x z, |l x - l z| ≤ L * ‖x - z‖) ∧
        (∃ M : ℝ, ∀ x, |b x| ≤ M) ∧ ∀ x, f x = g x + l x + b x := by
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := exists_orthonormal_pair hE
  set ρ : ℕ → ℝ := fun n => (n + 1) * (2 * size n * (size n + 1)) with hρ
  have hsize : ∀ n, (size n : ℝ) ≤ size (n + 1) := fun n => by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => by
    have h3 := three_le_size' n
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h5 : 1 ≤ 2 * (size n : ℝ) * (size n + 1) := by nlinarith
    simp only [hρ]
    nlinarith
  have hρ0 : ∀ n, 0 < ρ n := fun n => one_pos.trans_le (hρ1 n)
  have hρm : ∀ n, ρ n ≤ ρ (n + 1) := fun n => by
    have h3 := three_le_size' n
    have h4 := hsize n
    simp only [hρ]
    push_cast
    gcongr
    linarith
  set t : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), 4 * ρ i with ht
  have htn : ∀ n : ℕ, (n : ℝ) + 1 ≤ t n := fun n => by
    have : ∑ i ∈ range (n + 1), (1 : ℝ) ≤ t n :=
      sum_le_sum fun i _ => by linarith [hρ1 i]
    simpa using this
  have hin : ∀ n, ⟪e₁, t n • e₁⟫ = t n := fun n => by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, h₁]
    ring
  have hts : ∀ n, t (n + 1) - t n = 4 * ρ (n + 1) := fun n => by
    simp only [ht]
    rw [sum_range_succ _ (n + 1)]
    ring
  obtain ⟨f, p, w, hF⟩ := exists_family h₁ h₂ h (D := Set.univ) (y := fun n => t n • e₁) (ρ := ρ)
    (fun n => by rw [hin, hin]; linarith [hts n, hρ0 (n + 1)])
    (fun x _ => by
      obtain ⟨n, hn⟩ := exists_nat_ge ⟪e₁, x⟫
      exact ⟨n, by rw [hin]; linarith [htn n]⟩)
    hρ0 (fun n => by rw [hin, hin, hts]; linarith [hρm n])
    (fun n => by rw [hin, hin, hts]; linarith) (fun n x _ => trivial)
  have h2 : 2 * (ε / 2) = ε := by ring
  refine ⟨fun x => ε / 4 * f x, by simpa only [h2] using (hF.scale hε).epsConvexOn convex_univ, ?_⟩
  rintro ⟨g, l, b, hg, ⟨L, hL⟩, ⟨M, hM⟩, hsum⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hc : 0 < ε / 4 := by linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (7 + 12 * (2 + |L| / (ε / 4)))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * M / (ε / 4))
  have h3 := hF.convex_far h₁ h₂ h hρ0 hε hg (L := L) (m := 2 * M) (by positivity)
    (fun x _ z _ => ?_) (n := n₁ + n₂) ?_
  · push_cast at h3
    have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
    linarith
  · have h4 := abs_le.1 (hL x z)
    have h5 := abs_le.1 (hM x)
    have h6 := abs_le.1 (hM z)
    have h7 := hsum x
    have h8 := hsum z
    simp only at h7 h8
    rw [h7, h8, abs_le]
    constructor <;> linarith
  · have h4 := three_le_size' (n₁ + n₂)
    have h5 : ρ (n₁ + n₂) / (size (n₁ + n₂) + 1)
        = 2 * size (n₁ + n₂) * (((n₁ + n₂ : ℕ) : ℝ) + 1) := by
      simp only [hρ]
      field_simp
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    have : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    linarith

/-- **The answer to the problem of Páles.** For `n ≥ 2` and a nonempty open convex set
`D ⊆ ℝⁿ`, no constant `c` has the stated property. -/
theorem not_stable {n : ℕ} (hn : 2 ≤ n) {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (_hcv : Convex ℝ D) (hne : D.Nonempty) :
    ¬ ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      EpsMonotoneOn ε D p → ∃ q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        MonoOn D q ∧ ∀ x ∈ D, ‖p x - q x‖ ≤ c * ε := by
  rintro ⟨c, _, hc⟩
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  obtain ⟨f, p, -, hp, -, hq, -⟩ := exists_unstable hE hD hne one_pos
  obtain ⟨q, hq1, hq2⟩ := hc 1 zero_le_one p hp
  obtain ⟨x, hx, hlt⟩ := hq q hq1 (c * 1)
  exact absurd (hq2 x hx) hlt.not_ge

end MonotoneStability
