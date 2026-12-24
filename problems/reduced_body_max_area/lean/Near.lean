module

public import problems.reduced_body_max_area.lean.NearPot

@[expose] public section

/-! Area bound in the near case, from two polynomial potentials whose inequalities have been checked. -/

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody
open Pack

/-- Polynomials which are nonpositive for every gap. -/
def consN (σ : Int) : List E :=
  let m : E → E := fun x => .mul (.c (-1)) x
  let t : E → E := fun x => .mul (.c 3) x
  let A := AH σ; let B := BH σ
  [.add A (m (.mul .a sN)), .add B (m (.mul .b sN)), .add (t (.mul .a A)) (m sN),
   .add (t (.mul .b B)) (m sN), .add (m A) (m (.mul .a sN)), .add (m B) (m (.mul .b sN)),
   .add (t (.mul .a (m A))) (m sN), .add (t (.mul .b (m B))) (m sN),
   .add (.mul (.c 10000) eE) (.mul (.c (-3553)) sN), m eE]

/-- Polynomials which are nonnegative for the second gap. -/
def consG : List E :=
  let m : E → E := fun x => .mul (.c (-1)) x
  let t : E → E := fun x => .mul (.c (-3)) x
  let A := AH 1; let B := BH 1
  [.add sN (t (.mul .a eE)), .add (.mul .b sN) (m B), .add sN (t (.mul .a A)),
   .add (.mul .b sN) B, .add (.mul .a sN) (m A), .add (.mul .a sN) A, .add sN (t (.mul .b B)),
   .add (.mul (.c 10000) eE) (.mul (.c (-2886)) sN), .add (.mul (.c 1000) .a) (.c (-829)),
   .add (.c 1047) (.mul (.c (-1000)) .a), .add (.c 400) (.mul (.c (-1000)) .b)]

/-- The inequalities to be checked for the potentials `v` (up to the second gap) and `v'`. -/
structure NearCert (v v' : VP) : Prop where
  kk : v'.k = v.k
  k0 : 0 ≤ v.k
  v0 : v'.q0.getD 0 0 = 0
  g2 : ∀ a b ζ : ℝ, 3 / 4 ≤ a → a ≤ 5 / 4 → 1 / 6 ≤ b → b ≤ 1 / 2 → |ζ| ≤ 1 →
    (∀ c ∈ consG, 0 ≤ c.ev a b ζ) → 0 ≤ (g2E v v').ev a b ζ
  tail : ∀ σ : Int, σ = 1 ∨ σ = -1 → ∀ a b ζ : ℝ, 0 ≤ b → b ≤ a → a ≤ 13 / 32 → |ζ| ≤ 1 →
    (∀ q ∈ consN σ, q.ev a b ζ ≤ 0) → 0 ≤ (v'.gapN σ).ev a b ζ
  mid : ∀ σ : Int, σ = 1 ∨ σ = -1 → ∀ a b ζ : ℝ, 53 / 64 ≤ b → b ≤ a → a ≤ 17 / 16 → |ζ| ≤ 1 →
    (∀ q ∈ consN σ, q.ev a b ζ ≤ 0) → 0 ≤ (v.gapN σ).ev a b ζ
  hjb' : ∀ r : Int, r = 2 ∨ r = -2 → ∀ y ζ : ℝ, 0 ≤ y → y ≤ 13 / 32 → |ζ| ≤ 1 →
    |ζ| * (3 * y ^ 2) ≤ 1 → 0 ≤ (v'.hjbN r).ev y 0 ζ
  hjb : ∀ r : Int, r = 2 ∨ r = -2 → ∀ y ζ : ℝ, 53 / 64 ≤ y → y ≤ 17 / 16 → |ζ| ≤ 1 →
    |ζ| * (3 * y ^ 2) ≤ 1 → 0 ≤ (v.hjbN r).ev y 0 ζ
  start : ∀ y : ℝ, 15 / 16 ≤ y → y ≤ 17 / 16 → 0 ≤ (startN v).ev y 0 0

theorem s3_lo : (1.732 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
theorem s3_hi : √3 ≤ 1.73205081 := (sqrt_le_left (by norm_num)).2 (by norm_num)

theorem near_dom {x s A w : ℝ} (hs : 0 < s) (hw : w = √3 * A / s) (h : Dom (√3 * x) w) :
    |A| ≤ x * s ∧ 3 * (x * |A|) ≤ s := by
  have hp := s3_pos
  obtain ⟨h1, h2⟩ := h
  rw [hw, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hp] at h1 h2
  rw [div_le_iff₀ hs] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hs, one_mul] at h2
  constructor
  · refine le_of_mul_le_mul_left ?_ hp
    linarith
  · have e : √3 * |A| * (√3 * x) = 3 * (x * |A|) := by linear_combination (x * |A|) * sq3
    linarith

theorem consN_le {σ : Int} {a b ζ s A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hs : s = 1 + 3 * (a * b)) (hA : A = σ * (a - b) + ζ * b * (1 + 3 * (a * a)))
    (hB : B = σ * (a - b) + ζ * a * (1 + 3 * (b * b))) (h1 : |A| ≤ a * s) (h2 : 3 * (a * |A|) ≤ s)
    (h3 : |B| ≤ b * s) (h4 : 3 * (b * |B|) ≤ s) (h5 : 10000 * (a - b) ≤ 3553 * s) :
    ∀ q ∈ consN σ, q.ev a b ζ ≤ 0 := by
  have g1 := (le_abs_self A).trans h1; have g2 := (neg_le_abs A).trans h1
  have g3 := (le_abs_self B).trans h3; have g4 := (neg_le_abs B).trans h3
  have g5 := mul_le_mul_of_nonneg_left (le_abs_self A) ha
  have g6 := mul_le_mul_of_nonneg_left (neg_le_abs A) ha
  have g7 := mul_le_mul_of_nonneg_left (le_abs_self B) hb
  have g8 := mul_le_mul_of_nonneg_left (neg_le_abs B) hb
  have eA : (AH σ).ev a b ζ = A := by rw [hA]; simp only [AH, eE, E.ev]; push_cast; ring
  have eB : (BH σ).ev a b ζ = B := by rw [hB]; simp only [BH, eE, E.ev]; push_cast; ring
  have eS : sN.ev a b ζ = s := by rw [hs]; simp only [sN, E.ev]; push_cast; ring
  simp only [consN, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, E.ev,
    eA, eB, eE, eS]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem consG_ge {a b ζ s A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s = 1 + 3 * (a * b)) (hA : A = (a - b) + ζ * b * (1 + 3 * (a * a)))
    (hB : B = (a - b) + ζ * a * (1 + 3 * (b * b))) (h1 : |A| ≤ a * s) (h2 : 3 * (a * |A|) ≤ s)
    (h3 : |B| ≤ b * s) (h4 : 3 * (b * |B|) ≤ s) (h5 : 2886 * s ≤ 10000 * (a - b))
    (h6 : 3 * (a * (a - b)) ≤ s) (h7 : 829 ≤ 1000 * a) (h8 : 1000 * a ≤ 1047)
    (h9 : 1000 * b ≤ 400) : ∀ q ∈ consG, 0 ≤ q.ev a b ζ := by
  have g1 := (le_abs_self A).trans h1; have g2 := (neg_le_abs A).trans h1
  have g3 := (le_abs_self B).trans h3; have g4 := (neg_le_abs B).trans h3
  have g5 := mul_le_mul_of_nonneg_left (le_abs_self A) ha
  have g7 := mul_le_mul_of_nonneg_left (le_abs_self B) hb
  have eA : (AH 1).ev a b ζ = A := by rw [hA]; simp only [AH, eE, E.ev]; push_cast; ring
  have eB : (BH 1).ev a b ζ = B := by rw [hB]; simp only [BH, eE, E.ev]; push_cast; ring
  have eS : sN.ev a b ζ = s := by rw [hs]; simp only [sN, E.ev]; push_cast; ring
  simp only [consG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, E.ev,
    eA, eB, eE, eS]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Change to the variables of the certificate. -/
theorem near_state {σ : Int} (hσ : σ = 1 ∨ σ = -1) {x y z wa wb s : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hs : s = 1 + 3 * (x * y))
    (e1 : wa = σ * ((√3 * x - √3 * y) / (1 + √3 * x * (√3 * y))) + z * (√3 * y) * (1 + (√3 * x) ^ 2))
    (e2 : wb = σ * ((√3 * x - √3 * y) / (1 + √3 * x * (√3 * y))) + z * (√3 * x) * (1 + (√3 * y) ^ 2))
    (d1 : Dom (√3 * x) wa) (d2 : Dom (√3 * y) wb) : ∃ A B ζ,
    A = σ * (x - y) + ζ * y * (1 + 3 * (x * x)) ∧ B = σ * (x - y) + ζ * x * (1 + 3 * (y * y)) ∧
    z = ζ / s ∧ √3 * wa = 3 * A / s ∧ √3 * wb = 3 * B / s ∧ |ζ| ≤ 1 ∧
    |A| ≤ x * s ∧ 3 * (x * |A|) ≤ s ∧ |B| ≤ y * s ∧ 3 * (y * |B|) ≤ s := by
  have hp := s3_pos; have h3 := sq3
  have hs0 : 0 < s := by rw [hs]; positivity
  have es : 1 + √3 * x * (√3 * y) = s := by rw [hs]; linear_combination (x * y) * h3
  have ex : (√3 * x) ^ 2 = 3 * (x * x) := by linear_combination (x * x) * h3
  have ey : (√3 * y) ^ 2 = 3 * (y * y) := by linear_combination (y * y) * h3
  rw [es, ex] at e1
  rw [es, ey] at e2
  have f1 : wa = √3 * (σ * (x - y) + z * s * y * (1 + 3 * (x * x))) / s := by rw [e1]; field_simp
  have f2 : wb = √3 * (σ * (x - y) + z * s * x * (1 + 3 * (y * y))) / s := by rw [e2]; field_simp
  obtain ⟨a1, a2⟩ := near_dom hs0 f1 d1
  obtain ⟨a3, a4⟩ := near_dom hs0 f2 d2
  refine ⟨_, _, z * s, rfl, rfl, by field_simp, ?_, ?_, ?_, a1, a2, a3, a4⟩
  · rw [f1]; field_simp; linear_combination (σ * (x - y) + z * s * y * (1 + 3 * (x * x))) * h3
  · rw [f2]; field_simp; linear_combination (σ * (x - y) + z * s * x * (1 + 3 * (y * y))) * h3
  · have hq : 0 < x * (1 + 3 * (y * y)) := by positivity
    obtain ⟨h1, h2⟩ := abs_le.1 a3
    rw [abs_le]
    constructor
    · by_contra hn
      have : z * s * (x * (1 + 3 * (y * y))) < -1 * (x * (1 + 3 * (y * y))) :=
        mul_lt_mul_of_pos_right (not_le.1 hn) hq
      rcases hσ with rfl | rfl <;> push_cast at h1 <;> nlinarith
    · by_contra hn
      have : 1 * (x * (1 + 3 * (y * y))) < z * s * (x * (1 + 3 * (y * y))) :=
        mul_lt_mul_of_pos_right (not_le.1 hn) hq
      rcases hσ with rfl | rfl <;> push_cast at h2 <;> nlinarith

theorem cst_near {k x y ζ s : ℝ} (hs : s = 1 + 3 * (x * y)) (hs0 : s ≠ 0) :
    cst k (√3 * x) (√3 * y) (ζ / s) = √3 * (2 * ((x - y) / s) + 2 * (x - y) * k * ζ -
      6 * (x - y) * (x * y) * ζ ^ 2 / s) := by
  have h3 := sq3
  have es : 1 + √3 * x * (√3 * y) = s := by rw [hs]; linear_combination (x * y) * h3
  have ep : √3 * x * (√3 * y) = 3 * (x * y) := by linear_combination (x * y) * h3
  rw [cst, es, ep]
  field_simp
  ring

theorem atan_diff {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : s = 1 + 3 * (x * y)) :
    arctan (√3 * x) - arctan (√3 * y) = arctan (√3 * ((x - y) / s)) := by
  rw [atan_sub (by positivity) (by positivity)]
  congr 1
  rw [show 1 + √3 * x * (√3 * y) = s by rw [hs]; linear_combination (x * y) * sq3]
  ring

theorem near_gap {v : VP} {c : ℝ} {σ : Int} (hσ : σ = 1 ∨ σ = -1) {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x)
    (hT : 10000 * (x - y) ≤ 3553 * (1 + 3 * (x * y)))
    (H : ∀ ζ, |ζ| ≤ 1 → (∀ q ∈ consN σ, q.ev x y ζ ≤ 0) → 0 ≤ (v.gapN σ).ev x y ζ) :
    GapOK (v.W c) (v.W c) (v.k / Q) (√3 * x) (√3 * y) σ 0 := by
  intro z wa wb e1 e2 d1 d2
  have hx : 0 < x := hy.trans_lt hyx
  have hp := s3_pos; have h3 := sq3
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + 3 * (x * y) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs] at hT
  obtain ⟨A, B, ζ, hA, hB, rfl, e3, e4, hζ, a1, a2, a3, a4⟩ :=
    near_state hσ hx hy hyx.le hs e1 e2 d1 d2
  have key := H ζ hζ (consN_le hx.le hy hyx.le hs hA hB a1 a2 a3 a4 hT)
  have e := v.gapN_ev σ (z := ζ) hs hs0.ne'
  rw [← hA, ← hB, ← e3, ← e4] at e
  have h1 := mul_nonneg (sub_nonneg.2 hyx.le) key
  rw [e] at h1
  replace h1 := nonneg_of_mul_nonneg_right h1 (by positivity)
  have hτ : 0 ≤ (x - y) / s := div_nonneg (by linarith) hs0.le
  have h2 := atan_cubic (t := √3 * ((x - y) / s)) (by positivity)
  rw [← atan_diff hx.le hy hs] at h2
  rw [cst_near hs hs0.ne', VP.W, VP.W, mul_div_cancel_left₀ _ hp.ne', mul_div_cancel_left₀ _ hp.ne']
  generalize v.V x (√3 * wa) = p at *
  generalize v.V y (√3 * wb) = q at *
  generalize (x - y) / s = τ at *
  have h4 : ∀ t : ℝ, t / √3 = √3 / 3 * t := fun t => by field_simp; linear_combination (-t) * h3
  have h5 : (√3 * τ) ^ 3 = 3 * √3 * τ ^ 3 := by linear_combination (√3 * τ ^ 3) * h3
  rw [h4, h4]
  rw [h5] at h2
  have h6 := mul_nonneg (by positivity : 0 ≤ √3 / 3) h1
  linarith

theorem near_g2 {v v' : VP} {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x)
    (h5 : 2886 * (1 + 3 * (x * y)) ≤ 10000 * (x - y)) (h6 : 3 * (x * (x - y)) ≤ 1 + 3 * (x * y))
    (h7 : 829 ≤ 1000 * x) (h8 : 1000 * x ≤ 1047) (h9 : 1000 * y ≤ 400)
    (H : ∀ ζ, |ζ| ≤ 1 → (∀ q ∈ consG, 0 ≤ q.ev x y ζ) → 0 ≤ (g2E v v').ev x y ζ) :
    GapOK (v.W (-(2 * π / 3))) (v'.W 0) (v.k / Q) (√3 * x) (√3 * y) 1
      (√3 / 1024 * (1 - 3 * x * ((x - y) / (1 + 3 * (x * y))))) := by
  intro z wa wb e1 e2 d1 d2
  have hx : 0 < x := hy.trans_lt hyx
  have hp := s3_pos; have h3 := sq3
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + 3 * (x * y) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs] at h5 h6 ⊢
  obtain ⟨A, B, ζ, hA, hB, rfl, e3, e4, hζ, a1, a2, a3, a4⟩ :=
    near_state (σ := 1) (Or.inl rfl) hx hy hyx.le hs (by simpa using e1) (by simpa using e2) d1 d2
  rw [Int.cast_one, one_mul] at hA hB
  have key := H ζ hζ (consG_ge hx.le hy hs hA hB a1 a2 a3 a4 h5 h6 h7 h8 h9)
  have e := g2E_ev v v' (z := ζ) hs hs0.ne'
  rw [← hA, ← hB, ← e3, ← e4] at e
  rw [e] at key
  have h1 := nonneg_of_mul_nonneg_right key (by positivity)
  have hτ : 0 ≤ (x - y) / s := div_nonneg (by linarith) hs0.le
  have h2 := atan_near (√3 * ((x - y) / s)) (by positivity)
  rw [← atan_diff hx.le hy hs] at h2
  rw [cst_near hs hs0.ne', VP.W, VP.W, mul_div_cancel_left₀ _ hp.ne', mul_div_cancel_left₀ _ hp.ne']
  generalize v.V x (√3 * wa) = p at *
  generalize v'.V y (√3 * wb) = q at *
  generalize (x - y) / s = τ at *
  have h4 : ∀ t : ℝ, t / √3 = √3 / 3 * t := fun t => by field_simp; linear_combination (-t) * h3
  have h7 : 3 * √3 / 4 * (√3 * τ - √3 / 3) ^ 2 = 9 * √3 / 4 * (τ - 1 / 3) ^ 2 := by
    linear_combination (3 * √3 / 4 * (τ - 1 / 3) ^ 2) * h3
  rw [h4, h4]
  rw [h7] at h2
  have h6 := mul_nonneg (by positivity : 0 ≤ √3 / 3) h1
  linarith

theorem hjb_of_two {Vy Vw : ℝ → ℝ → ℝ} {k y z : ℝ}
    (a1 : 0 ≤ (1 + y ^ 2) * Vy y (z * y * (1 + y ^ 2)) - 2 -
      2 * (1 + y ^ 2) ^ 2 * (k * z - y ^ 2 * z ^ 2) -
      (2 + z * (1 - y ^ 2) * (1 + y ^ 2)) * Vw y (z * y * (1 + y ^ 2)))
    (a2 : 0 ≤ (1 + y ^ 2) * Vy y (z * y * (1 + y ^ 2)) - 2 -
      2 * (1 + y ^ 2) ^ 2 * (k * z - y ^ 2 * z ^ 2) -
      (-2 + z * (1 - y ^ 2) * (1 + y ^ 2)) * Vw y (z * y * (1 + y ^ 2))) : hjb Vy Vw k y z ≤ 0 := by
  have hu : 0 < 1 + y ^ 2 := by positivity
  have key : (1 + y ^ 2) * hjb Vy Vw k y z ≤ 0 := by
    unfold hjb
    set W := Vw y (z * y * (1 + y ^ 2))
    have e : (1 + y ^ 2) * (2 / (1 + y ^ 2) + 2 * (1 + y ^ 2) * (k * z - y ^ 2 * z ^ 2) +
        2 * |W| / (1 + y ^ 2) + W * (z * (1 - y ^ 2)) - Vy y (z * y * (1 + y ^ 2))) =
        2 + 2 * (1 + y ^ 2) ^ 2 * (k * z - y ^ 2 * z ^ 2) + 2 * |W| +
        W * (z * (1 - y ^ 2)) * (1 + y ^ 2) - (1 + y ^ 2) * Vy y (z * y * (1 + y ^ 2)) := by
      field_simp
    rw [e]
    rcases abs_cases W with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  by_contra hn
  exact absurd key (not_le.2 (mul_pos hu (not_le.1 hn)))

theorem VP.HJB_near (v : VP) {Y₀ Y : ℝ} (h : ∀ r : Int, r = 2 ∨ r = -2 → ∀ x ζ : ℝ, 0 ≤ x →
    Y₀ ≤ √3 * x → √3 * x ≤ Y → |ζ| ≤ 1 → |ζ| * (3 * x ^ 2) ≤ 1 → 0 ≤ (v.hjbN r).ev x 0 ζ) :
    HJB v.Wy v.Ww (v.k / Q) Y₀ Y := by
  intro y z h0 h0' h1 h2 h3
  have hp := s3_pos
  have hu : 0 < 1 + y ^ 2 := by positivity
  have hQ : (0 : ℝ) < 3 * Q := by norm_num [Q]
  have e0 : √3 * (y / √3) = y := by field_simp
  have e3 : 3 * (y / √3) ^ 2 = y ^ 2 := by
    rw [div_pow, sq_sqrt (by norm_num)]; ring
  have e1 : |z * (1 + y ^ 2)| ≤ 1 := by rwa [abs_mul, abs_of_pos hu]
  have e2 : |z * (1 + y ^ 2)| * (3 * (y / √3) ^ 2) ≤ 1 := by rwa [e3, abs_mul, abs_of_pos hu]
  have a1 := h 2 (Or.inl rfl) (y / √3) _ (by positivity) (by rwa [e0]) (by rwa [e0]) e1 e2
  have a2 := h (-2) (Or.inr rfl) (y / √3) _ (by positivity) (by rwa [e0]) (by rwa [e0]) e1 e2
  rw [VP.hjbN_ev] at a1 a2
  replace a1 := nonneg_of_mul_nonneg_right a1 hQ
  replace a2 := nonneg_of_mul_nonneg_right a2 hQ
  push_cast at a1 a2
  exact hjb_of_two a1 a2

theorem VP.W_zero (v : VP) (h : v.q0.getD 0 0 = 0) : v.W 0 0 0 = 0 := by
  simp [VP.W, v.zero h]

set_option maxHeartbeats 1600000 in
/-- Area bound when the largest gap is close to `π / 3` and a second gap of the same sign and almost
the same length starts close to it. -/
theorem NearCert.bound {v v' : VP} (H : NearCert v v')
    {K : Set Plane} {o : Plane} {a g : ℝ} {mm : ℝ → Plane} (F : Frame K o a g mm)
    (hint : (interior K).Nonempty) (h1 : 52 / 32 ≤ yy g) (h2 : yy g ≤ 58 / 32)
    (hg : ∀ x x' σ, g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ → x' - x ≤ g)
    {α β : ℝ} (hα : g < α) (hβ : β ≤ π) (G : IsGap K (a + α) (a + β) 1)
    (hUα : Unit1 K (a + α)) (hUβ : Unit1 K (a + β))
    (ha : 23 / 16 ≤ yy α) (hT : 1 / 2 * (1 + yy α * yy β) ≤ yy α - yy β) :
    ∃ s > 0, ∀ ε > 0, volume K ≤ ENNReal.ofReal (1 / 4 * (2 * π / 3 + 2 * √3 / 3 - s + ε)) := by
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  have hp := s3_pos; have h3 := sq3; have hlo := s3_lo; have hhi := s3_hi
  have cap : ∀ x x' σ, g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ →
      0 < x ∧ x < x' ∧ 0 ≤ yy x' ∧ yy x' < yy x ∧ yy x ≤ yy g ∧
      yy g * (yy x - yy x') ≤ 1 + yy x * yy x' := by
    intro x x' σ a1 a2 G
    have a3 : x < x' := by linarith [G.1]
    have a0 : 0 < x := F.g_pos.trans_le a1
    have b1 := yy_nonneg (a0.trans a3) a2
    have b2 := yy_lt' a0 a3 a2
    have hgp := yy_pos F.g_pos F.g_lt
    refine ⟨a0, a3, b1, b2, yy_le F.g_pos a1 (by linarith), ?_⟩
    have h := (tan_mono' (by linarith) (hg x x' σ a1 a2 G) F.g_lt)
    rw [← tan_yy' a0 a3 a2, tan_half_yy, div_le_div_iff₀ (by nlinarith) hgp] at h
    linarith
  have ex : ∀ t : ℝ, √3 * (t / √3) = t := fun t => by field_simp
  -- small gaps in the variables of the certificate
  have small : ∀ x x' σ, g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ →
      10000 * (yy x / √3 - yy x' / √3) ≤ 3553 * (1 + 3 * (yy x / √3 * (yy x' / √3))) := by
    intro x x' σ a1 a2 G
    obtain ⟨a0, a3, b1, b2, b3, b4⟩ := cap x x' σ a1 a2 G
    have e := ex (yy x); have e' := ex (yy x')
    generalize yy x / √3 = p at *
    generalize yy x' / √3 = q at *
    have hpq : 3 * (p * q) = yy x * yy x' := by
      rw [← e, ← e']; linear_combination (-(p * q)) * h3
    have hd : √3 * (p - q) = yy x - yy x' := by rw [← e, ← e']; ring
    have hd0 : 0 < p - q := by
      by_contra hn; nlinarith
    rw [hpq]
    have h5 : 13 * (yy x - yy x') ≤ 8 * (1 + yy x * yy x') := by nlinarith
    have h6 : 1.732 * (p - q) ≤ yy x - yy x' := by rw [← hd]; gcongr
    have h7 : 0 ≤ yy x * yy x' := mul_nonneg (b1.trans b2.le) b1
    have h8 : 13 * (√3 * (p - q)) ≤ 8 * (1 + yy x * yy x') := by rw [hd]; exact h5
    have h9 : (1.73205 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
    have : 1.73205 * (p - q) ≤ √3 * (p - q) := by gcongr
    linarith
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cap α β 1 hα.le hβ G
  have c4' : yy α < yy g := yy_lt F.g_pos hα (by linarith [G.1])
  have hαg : yy α * (yy α - yy β) < 1 + yy α * yy β :=
    (mul_lt_mul_of_pos_right c4' (by linarith)).trans_le c5
  have hβ1 : yy β ≤ 0.6924 := by by_contra hn; nlinarith
  have hβ0 : 0.4 ≤ yy β := by by_contra hn; nlinarith
  have hβπ : β < π := by
    rcases hβ.eq_or_lt with rfl | h
    · rw [yy_pi] at hβ0; norm_num at hβ0
    · exact h
  -- the first potential
  have P : Pot K a g g α (v.k / Q) (√3 * (53 / 64)) (√3 * (17 / 16))
      (v.W (-(2 * π / 3))) v.Wy v.Ww := by
    refine ⟨v.w1 _, v.HJB_near fun r hr x ζ b1 b2 b3 b4 b5 => H.hjb r hr x ζ
      (le_of_mul_le_mul_left b2 hp) (le_of_mul_le_mul_left b3 hp) b4 b5, ?_⟩
    intro x x' σ a1 a2 a3 G'
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := cap x x' σ a1 (by linarith) G'
    have hs := small x x' σ a1 (by linarith) G'
    have l1 : yy α ≤ yy x' := yy_le (d0.trans d1) a2 (by linarith)
    have l2 : 53 / 64 ≤ yy x' / √3 := by rw [le_div_iff₀ hp]; nlinarith
    have l3 : yy x / √3 ≤ 17 / 16 := by rw [div_le_iff₀ hp]; nlinarith
    have l4 : yy x' / √3 < yy x / √3 := by gcongr
    rw [← ex (yy x), ← ex (yy x')]
    rcases G'.sq with rfl | rfl
    · simpa using near_gap (v := v) (c := -(2 * π / 3)) (σ := 1) (Or.inl rfl) (by positivity) l4 hs
        (fun ζ => H.mid 1 (Or.inl rfl) _ _ ζ l2 l4.le l3)
    · simpa using near_gap (v := v) (c := -(2 * π / 3)) (σ := -1) (Or.inr rfl) (by positivity) l4 hs
        (fun ζ => H.mid (-1) (Or.inr rfl) _ _ ζ l2 l4.le l3)
  -- the second one
  have tl : ∀ x x' σ, β ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ →
      GapOK (v'.W 0) (v'.W 0) (v.k / Q) (yy x) (yy x') σ 0 := by
    intro x x' σ a1 a2 G'
    have a1' : g ≤ x := by linarith
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := cap x x' σ a1' a2 G'
    have hs := small x x' σ a1' a2 G'
    have l1 : yy x ≤ yy β := yy_le (by linarith) a1 (by linarith)
    have l2 : 0 ≤ yy x' / √3 := by positivity
    have l3 : yy x / √3 ≤ 13 / 32 := by rw [div_le_iff₀ hp]; nlinarith
    have l4 : yy x' / √3 < yy x / √3 := by gcongr
    rw [← ex (yy x), ← ex (yy x'), ← H.kk]
    rcases G'.sq with rfl | rfl
    · simpa using near_gap (v := v') (c := 0) (σ := 1) (Or.inl rfl) l2 l4 hs
        (fun ζ => H.tail 1 (Or.inl rfl) _ _ ζ l2 l4.le l3)
    · simpa using near_gap (v := v') (c := 0) (σ := -1) (Or.inr rfl) l2 l4 hs
        (fun ζ => H.tail (-1) (Or.inr rfl) _ _ ζ l2 l4.le l3)
  have hV0 := v'.W_zero H.v0
  have P' : Pot K a g β π (v.k / Q) 0 (√3 * (13 / 32)) (v'.W 0) v'.Wy v'.Ww := by
    refine ⟨v'.w1 _, ?_, fun x x' σ a1 a2 _ G' => tl x x' σ a1 a2 G'⟩
    rw [← H.kk]
    exact v'.HJB_near fun r hr x ζ b1 _ b3 b4 b5 => H.hjb' r hr x ζ b1
      (le_of_mul_le_mul_left b3 hp) b4 b5
  have EE : EndOK K a β (v.k / Q) (v'.W 0) := by
    intro x σ a1 G'
    have h4 := tl x π σ a1 le_rfl G'
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := cap x π σ (by linarith) le_rfl G'
    have l1 : yy x ≤ yy β := yy_le (by linarith) a1 (by linarith)
    rw [yy_pi] at h4 d3
    have h6 := h4 (-σ) (σ * yy x) 0 (by ring) (by ring)
      (by rcases G'.sq with rfl | rfl <;> simp only [Dom, abs_mul, abs_neg, abs_one, one_mul,
            abs_of_pos d3] <;> exact ⟨le_rfl, by nlinarith⟩)
      (by simp [Dom])
    rw [hV0] at h6
    unfold cst at h6
    simp only [mul_zero, add_zero, sub_zero, div_one, mul_one, zero_mul] at h6
    linarith
  -- the second gap
  set x := yy α / √3 with hx
  set y := yy β / √3 with hy
  have exa : √3 * x = yy α := ex _
  have exb : √3 * y = yy β := ex _
  have hxy : 3 * (x * y) = yy α * yy β := by rw [← exa, ← exb]; linear_combination (-(x * y)) * h3
  have hxx : 3 * (x * (x - y)) = yy α * (yy α - yy β) := by
    rw [← exa, ← exb]; linear_combination (-(x * (x - y))) * h3
  have hy0 : 0 ≤ y := by positivity
  have hyx : y < x := by rw [hx, hy]; gcongr
  have gg : GapOK (v.W (-(2 * π / 3))) (v'.W 0) (v.k / Q) (√3 * x) (√3 * y) 1
      (√3 / 1024 * (1 - 3 * x * ((x - y) / (1 + 3 * (x * y))))) := by
    have m1 : √3 * x ≤ 1.73205081 * x := by gcongr
    have m2 : 1.732 * x ≤ √3 * x := by gcongr
    have m3 : 1.732 * y ≤ √3 * y := by gcongr
    have m4 : √3 * (x - y) ≤ 1.73205081 * (x - y) := by gcongr
    have m5 : √3 * y ≤ 1.73205081 * y := by gcongr
    refine near_g2 hy0 hyx ?_ (by rw [hxy, hxx]; exact hαg.le) (by linarith) (by linarith)
      (by linarith) (fun ζ hζ => H.g2 x y ζ (by linarith) (by linarith) (by linarith) (by linarith) hζ)
    have : √3 * (x - y) = yy α - yy β := by rw [← exa, ← exb]; ring
    have h8 : 0 ≤ yy α * yy β := by positivity
    rw [hxy]; linarith
  rw [exa, exb] at gg
  have hs0 : 0 < 1 + 3 * (x * y) := by positivity
  have hpos : 0 < √3 / 1024 * (1 - 3 * x * ((x - y) / (1 + 3 * (x * y)))) := by
    refine mul_pos (by positivity) ?_
    rw [sub_pos, mul_div_assoc', div_lt_one hs0, hxy]
    calc 3 * x * (x - y) = 3 * (x * (x - y)) := by ring
      _ < _ := by rw [hxx]; exact hαg
  refine ⟨_, hpos, fun ε hε => ?_⟩
  have hk : (0 : ℝ) ≤ v.k / Q := div_nonneg (by exact_mod_cast H.k0) hQ.le
  refine (F.two hk (Y := √3 * (17 / 16)) (by nlinarith) (Y' := √3 * (13 / 32)) (by nlinarith)
    hα.le hβπ G hUα hUβ P (by nlinarith) gg P' EE hV0 hint hε).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the start
  have hy1 := yy_pos F.g_pos F.g_lt
  rw [tan_half_yy]
  obtain ⟨t, ht⟩ : ∃ t, t = yy g / √3 := ⟨_, rfl⟩
  have et : √3 * t = yy g := by rw [ht]; exact ex _
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : 15 / 16 ≤ t := by rw [ht, le_div_iff₀ hp]; nlinarith
  have t2 : t ≤ 17 / 16 := by rw [ht, div_le_iff₀ hp]; nlinarith
  have s1 := H.start t t1 t2
  rw [startN_ev v t0.ne'] at s1
  replace s1 := nonneg_of_mul_nonneg_right s1 (by positivity)
  have s2 := atan_tangent (yy g) hy1.le
  have h4 : ∀ t : ℝ, t / √3 = √3 / 3 * t := fun t => by field_simp; linear_combination (-t) * h3
  have e5 : √3 * (1 / yy g) = 1 / t := by rw [← et]; field_simp
  have e6 : 1 / yy g = √3 / 3 * (1 / t) := by
    rw [← et]; field_simp; linear_combination (-1 : ℝ) * h3
  rw [VP.W, e5, ← ht, h4, e6]
  rw [← et] at s2
  have s3 := mul_nonneg (by positivity : 0 ≤ √3 / 3) s1
  rw [← et]
  have e7 : 2 * (1 - (v.k : ℝ) / Q) / t = 2 * (1 - (v.k : ℝ) / Q) * (1 / t) := by ring
  rw [e7] at s3
  nlinarith [s3, s2]

/-! From the test to the certificate -/

theorem slab_pos {ts : List (List T)} {es : ES} {L : Lay} {B : Box} {r s : ℕ}
    (hr : reps ts es = true) (h : SUpto L ts B r s) (hs : 0 < s) (hn : B.na = s * r) {a b z : ℝ}
    (hm : B.Mem a b (z + 1)) : ∃ e ∈ es, ∀ x ∈ e, 0 ≤ x.1.ev a b z ∧ (x.2 = 1 → 0 < x.1.ev a b z) :=
  reps_sound _ _ hr a b z (h.pos hs hn hm)

def gapNS (v : VP) (σ : Int) : ES := [(v.gapN σ, 0)] :: (consN σ).map fun q => [(q, 1)]

def hjbNS (v : VP) (r : Int) : ES :=
  let y : E := .mul (.c 3) (.mul .a .a)
  [[(v.hjbN r, 0)], [(.add (.mul .z y) (.c (-1)), 1)],
   [(.add (.mul (.mul (.c (-1)) .z) y) (.c (-1)), 1)]]

theorem gapN_of {v : VP} {σ : Int} {ts : List (List T)} {L : Lay} {B : Box} {r s : ℕ}
    (hr : reps ts (gapNS v σ) = true) (h : SUpto L ts B r s) (hs : 0 < s) (hn : B.na = s * r)
    {a b ζ : ℝ} (hm : B.Mem a b (ζ + 1)) (hc : ∀ q ∈ consN σ, q.ev a b ζ ≤ 0) :
    0 ≤ (v.gapN σ).ev a b ζ := by
  obtain ⟨e, he, h3⟩ := slab_pos hr h hs hn hm
  simp only [gapNS, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨q, hq, rfl⟩
  · exact (h3 _ (List.mem_singleton.2 rfl)).1
  · exact absurd ((h3 _ (List.mem_singleton.2 rfl)).2 rfl) (not_lt.2 (hc q hq))

theorem hjbN_of {v : VP} {σ : Int} {ts : List (List T)} {L : Lay} {B : Box} {r s : ℕ}
    (hr : reps ts (hjbNS v σ) = true) (h : SUpto L ts B r s) (hs : 0 < s) (hn : B.na = s * r)
    {y ζ : ℝ} (hm : B.Mem y 0 (ζ + 1)) (hc : |ζ| * (3 * y ^ 2) ≤ 1) :
    0 ≤ (v.hjbN σ).ev y 0 ζ := by
  obtain ⟨e, he, h3⟩ := slab_pos hr h hs hn hm
  simp only [hjbNS, List.mem_cons, List.not_mem_nil, or_false] at he
  have a1 : ζ * (3 * y ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self ζ) (by positivity)).trans hc
  have a2 : -ζ * (3 * y ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (neg_le_abs ζ) (by positivity)).trans hc
  rcases he with rfl | rfl | rfl
  · exact (h3 _ (List.mem_singleton.2 rfl)).1
  · have := (h3 _ (List.mem_singleton.2 rfl)).2 rfl
    simp only [E.ev] at this; push_cast at this; nlinarith
  · have := (h3 _ (List.mem_singleton.2 rfl)).2 rfl
    simp only [E.ev] at this; push_cast at this; nlinarith

theorem startN_of {v : VP} {ts : List (List T)} {L : Lay} {B : Box} {r s : ℕ}
    (hr : reps ts [[(startN v, 0)]] = true) (h : SUpto L ts B r s) (hs : 0 < s) (hn : B.na = s * r)
    {y : ℝ} (hm : B.Mem y 0 (0 + 1)) : 0 ≤ (startN v).ev y 0 0 := by
  obtain ⟨e, he, h3⟩ := slab_pos hr h hs hn hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact (h3 _ (List.mem_singleton.2 rfl)).1

def eqs : List P3 → List E → Bool
  | [], _ => true
  | p :: s, e => match e with
    | [] => false
    | e :: r => eq3 p e.poly && eqs s r

theorem eqs_sound (cs : List P3) (es : List E) (h : eqs cs es = true) (a b z : ℝ)
    (H : ∀ e ∈ es, 0 ≤ e.ev a b z) (i : ℕ) : 0 ≤ ev3 (cs.getD i []) a b (z + 1) := by
  induction cs generalizing es i with
  | nil => simp [ev3]
  | cons p s ih =>
    cases es with
    | nil => simp [eqs] at h
    | cons e r =>
    simp only [eqs, Bool.and_eq_true] at h
    cases i with
    | zero => simpa [eq3_ev _ _ h.1, E.sound] using H e (by simp)
    | succ i => simpa using ih r h.2 (fun e he => H e (by simp [he])) i

/-- The eight parts of the box `[3/4, 5/4] × [1/6, 1/2] × [0, 2]`. -/
def chk8 (L : Lay) (p : P3) (cs : List P3) (tr : List Tr) : Bool :=
  allN (fun i => allN (fun j => allN (fun l =>
    chk L p cs (tr.getD (4 * i + 2 * j + l) .pos) ⟨4, 3 + i, 1, 6, 1 + j, 1, 1, l, 1⟩) 2) 2) 2

theorem g2_of {v v' : VP} {L : Lay} {p : P3} {cs : List P3} {tr : List Tr}
    (h1 : eq3 p (g2E v v').poly = true) (h2 : eqs cs consG = true) (h3 : chk8 L p cs tr = true)
    (a b ζ : ℝ) (a0 : 3 / 4 ≤ a) (a1 : a ≤ 5 / 4) (b0 : 1 / 6 ≤ b) (b1 : b ≤ 1 / 2) (hζ : |ζ| ≤ 1)
    (hc : ∀ c ∈ consG, 0 ≤ c.ev a b ζ) : 0 ≤ (g2E v v').ev a b ζ := by
  have hz := abs_le.1 hζ
  obtain ⟨i, hi, i1, i2⟩ : ∃ i : ℕ, i < 2 ∧ (3 + i : ℝ) ≤ 4 * a ∧ 4 * a ≤ 3 + i + 1 := by
    rcases le_total a 1 with h | h
    · exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨j, hj, j1, j2⟩ : ∃ j : ℕ, j < 2 ∧ (1 + j : ℝ) ≤ 6 * b ∧ 6 * b ≤ 1 + j + 1 := by
    rcases le_total b (1 / 3) with h | h
    · exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨l, hl, l1, l2⟩ : ∃ l : ℕ, l < 2 ∧ (l : ℝ) ≤ ζ + 1 ∧ ζ + 1 ≤ l + 1 := by
    rcases le_total ζ 0 with h | h
    · exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  have h := allN_get _ _ (allN_get _ _ (allN_get _ _ h3 i hi) j hj) l hl
  have := chk_sound _ _ _ _ _ h rfl rfl rfl (a := a) (b := b) (z := ζ + 1) (by
    unfold Box.Mem; push_cast
    exact ⟨⟨i1, i2⟩, ⟨j1, j2⟩, ⟨by linarith, by linarith⟩⟩) (eqs_sound _ _ h2 a b ζ hc)
  rwa [eq3_ev _ _ h1, E.sound] at this

end ReducedBody
