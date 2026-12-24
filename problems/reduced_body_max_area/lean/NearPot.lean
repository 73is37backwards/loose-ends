module

public import problems.reduced_body_max_area.lean.Tree
public import problems.reduced_body_max_area.lean.Far

@[expose] public section

/-! Potentials for the near case, where the largest gap and the next one are close to `π / 3`.
They are `4 arctan y` plus a polynomial in `y / √3` and `√3 w`. -/

open Real Set

namespace ReducedBody
open Pack

theorem sq3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
theorem s3_pos : (0 : ℝ) < √3 := by positivity

/-! Estimates for `arctan` -/

theorem min_at {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (c l : ℝ) (hl : l ≤ c)
    (h1 : ∀ x, l < x → x < c → f' x ≤ 0) (h2 : ∀ x, c < x → 0 ≤ f' x) (x : ℝ) (hx : l ≤ x) :
    f c ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  rcases le_total x c with h | h
  · refine antitoneOn_of_deriv_nonpos (convex_Icc l c) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      ⟨hx, h⟩ ⟨hl, le_rfl⟩ h
    rw [interior_Icc] at hy
    rw [(hd y).deriv]; exact h1 y hy.1 hy.2
  · refine monotoneOn_of_deriv_nonneg (convex_Ici c) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
    rw [interior_Ici] at hy
    rw [(hd y).deriv]; exact h2 y hy

theorem atan_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    arctan a - arctan b = arctan ((a - b) / (1 + a * b)) := by
  have h := arctan_add (x := a) (y := -b) (by nlinarith [mul_nonneg ha hb])
  rw [arctan_neg] at h
  rw [sub_eq_add_neg, h]
  congr 1
  ring

theorem atan_cubic {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 3 ≤ arctan t := by
  have h := min_at (f := fun t => arctan t - (t - t ^ 3 / 3))
    (f' := fun t => 1 / (1 + t ^ 2) - (1 - t ^ 2)) (fun x => by
      have := (hasDerivAt_arctan x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3))
      refine this.congr_deriv ?_
      norm_num) 0 0 le_rfl (fun x h1 h2 => by linarith)
    (fun x _ => by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x ^ 2)]) t ht
  simp at h; linarith

theorem atan_near (t : ℝ) (ht : 0 ≤ t) :
    2 * π / 3 + 3 * (t - √3 / 3) - 3 * √3 / 4 * (t - √3 / 3) ^ 2 ≤ 4 * arctan t := by
  have h3 := sq3; have hp := s3_pos
  have key : ∀ x : ℝ, 4 * (1 / (1 + x ^ 2)) - (3 - 3 * √3 / 4 * (2 * (x - √3 / 3))) =
      (√3 * x - 1) ^ 3 / (2 * (1 + x ^ 2)) := by
    intro x
    have : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    have h4 : √3 ^ 2 = 3 := by rw [sq]; exact h3
    have h5 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h4]
    ring_nf
    rw [h4, h5]
    ring
  have h := min_at (f := fun t => 4 * arctan t - (3 * (t - √3 / 3) - 3 * √3 / 4 * (t - √3 / 3) ^ 2))
    (f' := fun x => 4 * (1 / (1 + x ^ 2)) - (3 - 3 * √3 / 4 * (2 * (x - √3 / 3)))) (fun x => by
      have h1 := (hasDerivAt_id x).sub_const (√3 / 3)
      have := ((hasDerivAt_arctan x).const_mul 4).sub
        ((h1.const_mul 3).sub ((h1.pow 2).const_mul (3 * √3 / 4)))
      refine this.congr_deriv ?_
      norm_num) (√3 / 3) 0 (by positivity)
    (fun x h1 h2 => by
      rw [key]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have : √3 * x - 1 ≤ 0 := by nlinarith
      exact Odd.pow_nonpos (by decide) this)
    (fun x h1 => by
      rw [key]
      have : 0 ≤ √3 * x - 1 := by nlinarith
      positivity) t ht
  have e : arctan (√3 / 3) = π / 6 := by
    have : √3 / 3 = 1 / √3 := by field_simp; linarith
    rw [this, ← tan_pi_div_six, arctan_tan] <;> linarith [pi_pos]
  simp only [e, sub_self] at h
  linarith

theorem atan_tangent (y : ℝ) (hy : 0 ≤ y) : arctan y ≤ π / 3 + (y - √3) / 4 := by
  have h3 := sq3; have hp := s3_pos
  have h := min_at (f := fun y => (y - √3) / 4 - arctan y) (f' := fun x => 1 / 4 - 1 / (1 + x ^ 2))
    (fun x => (((hasDerivAt_id x).sub_const _).div_const 4).sub (hasDerivAt_arctan x)) √3 0 hp.le
    (fun x h1 h2 => by
      rw [sub_nonpos]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith))
    (fun x h1 => by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)) y hy
  have e : arctan √3 = π / 3 := by
    rw [← tan_pi_div_three, arctan_tan] <;> linarith [pi_pos]
  simp only [e, sub_self, zero_div] at h
  linarith

/-! The potentials -/

namespace VP

noncomputable def W (v : VP) (c y w : ℝ) : ℝ := 4 * arctan y + c + v.V (y / √3) (√3 * w) / √3
noncomputable def Wy (v : VP) (y w : ℝ) : ℝ := 4 / (1 + y ^ 2) + v.Vy (y / √3) (√3 * w) / 3
noncomputable def Ww (v : VP) (y w : ℝ) : ℝ := v.Vw (y / √3) (√3 * w)

theorem w1 (v : VP) (c : ℝ) : C1 (v.W c) v.Wy v.Ww := by
  have hp := s3_pos.ne'
  have hm : Continuous fun p : ℝ × ℝ => (p.1 / √3, √3 * p.2) := by fun_prop
  refine ⟨fun p => ?_, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 / √3, √3 * p.2))
        (((√3)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (√3 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      refine HasFDerivAt.prodMk ?_ ?_
      · exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul (√3)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [div_eq_inv_mul])
      · exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul √3).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp)
    have h2 := (v.c1.deriv (p.1 / √3, √3 * p.2)).comp p h1
    have h3 := (hasDerivAt_arctan p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have h := ((h3.const_smul (4 : ℝ)).add_const c).add (h2.const_smul (√3)⁻¹)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · have h4 : (√3)⁻¹ * (√3)⁻¹ = 1 / 3 := by rw [← mul_inv, sq3]; norm_num
      ext
      · simp [Wy]
        linear_combination (v.Vy (p.1 / √3) (√3 * p.2)) * h4
      · simp [Ww]
        field_simp
    · simp [W, div_eq_inv_mul]
  · refine ((continuous_const.div (by fun_prop) fun p => ?_).add ((v.c1.cy.comp hm).div_const 3))
    positivity
  · exact v.c1.cw.comp hm

end VP

/-! Expressions: `a`, `b` stand for `y / √3` at the two ends. -/

def sN : E := .add (.c 1) (.mul (.c 3) (.mul .a .b))
/-- `σ (a - b) + z b (1 + 3 a ^ 2)` -/
def AH (σ : Int) : E :=
  .add (.mul (.c σ) eE) (.mul (.mul .z .b) (.add (.c 1) (.mul (.c 3) (.mul .a .a))))
def BH (σ : Int) : E :=
  .add (.mul (.c σ) eE) (.mul (.mul .z .a) (.add (.c 1) (.mul (.c 3) (.mul .b .b))))
def AN (σ : Int) : E := .mul (.c 3) (AH σ)
def BN (σ : Int) : E := .mul (.c 3) (BH σ)
def tN : E := .mul (.c 3) (.mul .z (.add (.c 1) (.mul (.c (-3)) (.mul .a .b))))

def VP.gapN (v : VP) (σ : Int) : E :=
  let A := AN σ; let B := BN σ
  .add (.add (.mul (.mul sN sN)
      (.add (.mul sN (.add (dv v.q0) (.mul (.c (-6 * v.k)) .z)))
        (.add (.c (6 * Q)) (.mul (.c (18 * Q)) (.mul (.mul .a .b) (.mul .z .z))))))
      (.mul (.c (-12 * Q)) (.mul eE eE)))
    (.add (.mul (.mul sN sN) (.add (.mul (dv v.q1) A) (.mul (.c (-1)) (.mul (hor .b v.q1) tN))))
    (.add (.mul sN (.add (.mul (dv v.q2) (.mul A A))
        (.mul (.c (-1)) (.mul (.mul (hor .b v.q2) tN) (.add A B)))))
      (.add (.mul (dv v.q3) (.mul A (.mul A A)))
        (.mul (.c (-1)) (.mul (.mul (hor .b v.q3) tN) (.add (.mul A (.add A B)) (.mul B B)))))))

theorem VP.gapN_ev (v : VP) (σ : Int) {a b z s : ℝ} (hs : s = 1 + 3 * (a * b)) (hs0 : s ≠ 0) :
    (a - b) * (v.gapN σ).ev a b z = Q * s ^ 3 *
      (v.V a (3 * (σ * (a - b) + z * b * (1 + 3 * (a * a))) / s) -
        v.V b (3 * (σ * (a - b) + z * a * (1 + 3 * (b * b))) / s) +
        3 * (2 * ((a - b) / s) - 4 * ((a - b) / s) ^ 3 - 2 * (a - b) * (v.k / Q) * z +
          6 * (a - b) * (a * b) * z ^ 2 / s)) := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  have h0 := dv_ev v.q0 a b z; have h1 := dv_ev v.q1 a b z
  have h2 := dv_ev v.q2 a b z; have h3 := dv_ev v.q3 a b z
  simp only [VP.gapN, E.ev, AN, BN, AH, BH, eE, sN, tN, hor_ev, VP.V]
  push_cast
  rw [show 1 + 3 * (a * b) = s from hs.symm]
  generalize (dv v.q0).ev a b z = d0 at *
  generalize (dv v.q1).ev a b z = d1 at *
  generalize (dv v.q2).ev a b z = d2 at *
  generalize (dv v.q3).ev a b z = d3 at *
  generalize ev1 v.q0 a = a0 at *; generalize ev1 v.q0 b = b0 at *
  generalize ev1 v.q1 a = a1 at *; generalize ev1 v.q1 b = b1 at *
  generalize ev1 v.q2 a = a2 at *; generalize ev1 v.q2 b = b2 at *
  generalize ev1 v.q3 a = a3 at *; generalize ev1 v.q3 b = b3 at *
  generalize (Q : ℝ) = q at *
  obtain rfl : a0 = (a - b) * d0 + b0 := by linarith
  obtain rfl : a1 = (a - b) * d1 + b1 := by linarith
  obtain rfl : a2 = (a - b) * d2 + b2 := by linarith
  obtain rfl : a3 = (a - b) * d3 + b3 := by linarith
  clear h0 h1 h2 h3
  field_simp
  subst hs
  ring

/-- Values of a potential, with denominators cleared by `s`. -/
def VP.num (v : VP) (x A : E) : E :=
  .add (.mul (.mul sN sN) (.add (.mul sN (hor x v.q0)) (.mul (hor x v.q1) A)))
    (.mul (.mul A A) (.add (.mul sN (hor x v.q2)) (.mul (hor x v.q3) A)))

/-- The polynomial for the second gap, between two potentials. -/
def g2E (v v' : VP) : E :=
  let d : E := .add (.mul (.c 3) eE) (.mul (.c (-1)) sN)
  let s2 : E := .mul sN sN
  .add (.mul (.c 1024) (.add (v.num .a (AN 1)) (.mul (.c (-1)) (v'.num .b (BN 1)))))
    (.add (.mul (.c (768 * Q)) (.mul (.mul d sN) (.add (.mul (.c 4) sN) (.mul (.c (-1)) d))))
      (.add (.mul (.c (-6144)) (.mul (.mul eE s2) (.add (.c Q) (.add (.mul (.c v.k) (.mul sN .z))
          (.mul (.c (-3 * Q)) (.mul (.mul .a .b) (.mul .z .z)))))))
        (.mul (.c (-3 * Q)) (.mul s2 (.add sN (.mul (.c (-3)) (.mul .a eE)))))))

theorem g2E_ev (v v' : VP) {a b z s : ℝ} (hs : s = 1 + 3 * (a * b)) (hs0 : s ≠ 0) :
    (g2E v v').ev a b z = 1024 * Q * s ^ 3 *
      (v.V a (3 * ((a - b) + z * b * (1 + 3 * (a * a))) / s) -
        v'.V b (3 * ((a - b) + z * a * (1 + 3 * (b * b))) / s) +
        3 * (3 * ((a - b) / s - 1 / 3) - 9 / 4 * ((a - b) / s - 1 / 3) ^ 2 -
          2 * ((a - b) / s) - 2 * (a - b) * (v.k / Q) * z + 6 * (a - b) * (a * b) * z ^ 2 / s -
          (1 - 3 * a * ((a - b) / s)) / 1024)) := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  simp only [g2E, VP.num, E.ev, AN, BN, AH, BH, eE, sN, hor_ev, VP.V]
  push_cast
  rw [show 1 + 3 * (a * b) = s from hs.symm]
  generalize ev1 v.q0 a = a0 at *; generalize ev1 v'.q0 b = b0 at *
  generalize ev1 v.q1 a = a1 at *; generalize ev1 v'.q1 b = b1 at *
  generalize ev1 v.q2 a = a2 at *; generalize ev1 v'.q2 b = b2 at *
  generalize ev1 v.q3 a = a3 at *; generalize ev1 v'.q3 b = b3 at *
  generalize (Q : ℝ) = q at *
  field_simp
  ring

def VP.hjbN (v : VP) (r : Int) : E :=
  let u : E := .add (.c 1) (.mul (.c 3) (.mul .a .a))
  let w : E := .mul (.c 3) (.mul .z .a)
  let d : P1 → E := fun q => hor .a (der q)
  .add (.mul u (.add (.add (d v.q0) (.mul (d v.q1) w))
      (.add (.mul (d v.q2) (.mul w w)) (.mul (d v.q3) (.mul w (.mul w w))))))
    (.add (.add (.c (6 * Q)) (.add (.mul (.mul (.c (-6 * v.k)) u) .z)
        (.mul (.c (2 * Q)) (.mul w w))))
      (.mul (.mul (.c 3) (.add (.c (-r)) (.mul .z (.add (.c (-1)) (.mul (.c 3) (.mul .a .a))))))
        (.add (hor .a v.q1) (.add (.mul (hor .a v.q2) (.mul (.c 2) w))
          (.mul (hor .a v.q3) (.mul (.c 3) (.mul w w)))))))

theorem VP.hjbN_ev (v : VP) (r : Int) (y b z : ℝ) :
    (v.hjbN r).ev (y / √3) b (z * (1 + y ^ 2)) = 3 * Q * ((1 + y ^ 2) *
      v.Wy y (z * y * (1 + y ^ 2)) - 2 - 2 * (1 + y ^ 2) ^ 2 * (v.k / Q * z - y ^ 2 * z ^ 2) -
      (r + z * (1 - y ^ 2) * (1 + y ^ 2)) * v.Ww y (z * y * (1 + y ^ 2))) := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  have hp := s3_pos.ne'
  have h4 : √3 ^ 2 = 3 := by rw [sq]; exact sq3
  obtain ⟨x, rfl⟩ : ∃ x, y = √3 * x := ⟨y / √3, by field_simp⟩
  have e1 : √3 * x / √3 = x := by field_simp
  have e2 : (√3 * x) ^ 2 = 3 * x ^ 2 := by rw [mul_pow, h4]
  have e3 : √3 * (z * (√3 * x) * (1 + 3 * x ^ 2)) = 3 * (z * (1 + 3 * x ^ 2) * x) := by
    linear_combination (z * x * (1 + 3 * x ^ 2)) * h4
  have hu : 1 + 3 * x ^ 2 ≠ 0 := by positivity
  simp only [VP.hjbN, E.ev, hor_ev, VP.Wy, VP.Ww, VP.Vy, VP.Vw, e1, e2, e3]
  push_cast
  field_simp
  ring

/-- Start condition; `a = y / √3`. -/
def startN (v : VP) : E :=
  .add (.mul (.mul .a .a) (.add (.mul (.c Q) (.mul .a (.add (.c 5) (.mul (.c (-3)) .a))))
      (.c (-2 * (Q - v.k)))))
    (.mul (.c (-1)) (.add (hor .a v.q3) (.mul .a (.add (hor .a v.q2)
      (.mul .a (.add (hor .a v.q1) (.mul .a (hor .a v.q0))))))))

theorem startN_ev (v : VP) {x : ℝ} (hx : x ≠ 0) :
    (startN v).ev x 0 0 = Q * x ^ 3 * (5 - 3 * x - 2 * (1 - v.k / Q) / x - v.V x (1 / x)) := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  simp only [startN, E.ev, hor_ev, VP.V]
  push_cast
  field_simp
  ring

end ReducedBody
