module

public import problems.reduced_body_max_area.lean.Expr
public import problems.reduced_body_max_area.lean.Reduction

@[expose] public section

/-! Polynomial potentials: their inequalities as positivity of explicit polynomials. -/

open Real Set

namespace ReducedBody
open Pack

/-- `V y w = (q0 y + q1 y w + q2 y w ^ 2 + q3 y w ^ 3) / Q`, and the constant `k / Q`. -/
structure VP where
  q0 : P1
  q1 : P1
  q2 : P1
  q3 : P1
  k : Int

/-- common denominator -/
def Q : Int := 16777216

def der : P1 → P1
  | [] => []
  | _ :: s => add1 s (0 :: der s)

theorem ev1_der (q : P1) (y : ℝ) : HasDerivAt (ev1 q) (ev1 (der q) y) y := by
  induction q with
  | nil => simpa [ev1, der] using hasDerivAt_const y (0 : ℝ)
  | cons c s ih =>
    have h := ((hasDerivAt_id y).mul ih).const_add (c : ℝ)
    rw [der, ev1_add, ev1]
    refine h.congr_deriv ?_
    simp

theorem ev1_cont (q : P1) : Continuous (ev1 q) :=
  continuous_iff_continuousAt.2 fun y => (ev1_der q y).continuousAt

namespace VP

noncomputable def V (v : VP) (y w : ℝ) : ℝ :=
  (ev1 v.q0 y + ev1 v.q1 y * w + ev1 v.q2 y * w ^ 2 + ev1 v.q3 y * w ^ 3) / (Q : ℝ)
noncomputable def Vy (v : VP) (y w : ℝ) : ℝ :=
  (ev1 (der v.q0) y + ev1 (der v.q1) y * w + ev1 (der v.q2) y * w ^ 2 + ev1 (der v.q3) y * w ^ 3) /
    (Q : ℝ)
noncomputable def Vw (v : VP) (y w : ℝ) : ℝ :=
  (ev1 v.q1 y + ev1 v.q2 y * (2 * w) + ev1 v.q3 y * (3 * w ^ 2)) / (Q : ℝ)

theorem c1 (v : VP) : C1 v.V v.Vy v.Vw := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · have hf : ∀ q : P1, HasFDerivAt (fun p : ℝ × ℝ => ev1 q p.1)
        (ev1 (der q) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := fun q =>
      (ev1_der q p.1).comp_hasFDerivAt p (hasFDerivAt_fst (p := p))
    have hw : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have h := ((((hf v.q0).add ((hf v.q1).mul hw)).add ((hf v.q2).mul (hw.pow 2))).add
      ((hf v.q3).mul (hw.pow 3))).mul_const ((Q : ℝ)⁻¹)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · ext <;> simp [Vy, Vw] <;> ring
    · simp [V, div_eq_mul_inv]
  · have := fun q => (ev1_cont q).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold Vy
    have h0 := this (der v.q0); have h1 := this (der v.q1)
    have h2 := this (der v.q2); have h3 := this (der v.q3)
    simp only [Function.comp_def] at h0 h1 h2 h3
    fun_prop
  · have := fun q => (ev1_cont q).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold Vw
    have h1 := this v.q1
    have h2 := this v.q2; have h3 := this v.q3
    simp only [Function.comp_def] at h1 h2 h3
    fun_prop

end VP

/-! Expressions -/

def hor (x : E) : P1 → E
  | [] => .c 0
  | c :: s => .add (.c c) (.mul x (hor x s))

/-- divided difference -/
def dv : P1 → E
  | [] => .c 0
  | _ :: s => .add (hor .a s) (.mul .b (dv s))

theorem hor_ev (x : E) (q : P1) (a b z : ℝ) : (hor x q).ev a b z = ev1 q (x.ev a b z) := by
  induction q with
  | nil => simp [hor, E.ev, ev1]
  | cons c s ih => simp [hor, E.ev, ev1, ih]

theorem dv_ev (q : P1) (a b z : ℝ) : (a - b) * (dv q).ev a b z = ev1 q a - ev1 q b := by
  induction q with
  | nil => simp [dv, E.ev, ev1]
  | cons c s ih =>
    simp only [dv, E.ev, ev1, hor_ev]
    linear_combination b * ih

def eE : E := .add .a (.mul (.c (-1)) .b)
def sE : E := .add (.c 1) (.mul .a .b)
def AE (σ : Int) : E := .add (.mul (.c σ) eE) (.mul (.mul .z .b) (.add (.c 1) (.mul .a .a)))
def BE (σ : Int) : E := .add (.mul (.c σ) eE) (.mul (.mul .z .a) (.add (.c 1) (.mul .b .b)))
/-- `z (1 - a b)` -/
def tE : E := .mul .z (.add (.c 1) (.mul (.c (-1)) (.mul .a .b)))

/-- The polynomial of the inequality for a gap. -/
def VP.gapE (v : VP) (σ : Int) : E :=
  let A := AE σ; let B := BE σ
  .add (.mul (.mul sE sE)
      (.add (.mul sE (.add (dv v.q0) (.mul (.c (-2 * v.k)) .z)))
        (.add (.c (-2 * Q)) (.mul (.c (2 * Q)) (.mul (.mul .a .b) (.mul .z .z))))))
    (.add (.mul (.mul sE sE) (.add (.mul (dv v.q1) A) (.mul (.c (-1)) (.mul (hor .b v.q1) tE))))
    (.add (.mul sE (.add (.mul (dv v.q2) (.mul A A))
        (.mul (.c (-1)) (.mul (.mul (hor .b v.q2) tE) (.add A B)))))
      (.add (.mul (dv v.q3) (.mul A (.mul A A)))
        (.mul (.c (-1)) (.mul (.mul (hor .b v.q3) tE) (.add (.mul A (.add A B)) (.mul B B)))))))

theorem VP.gapE_ev (v : VP) (σ : Int) {a b z s : ℝ} (hs : s = 1 + a * b) (hs0 : s ≠ 0) :
    (a - b) * (v.gapE σ).ev a b z = s ^ 3 * Q * (v.V a ((σ * (a - b) + z * b * (1 + a * a)) / s) -
      v.V b ((σ * (a - b) + z * a * (1 + b * b)) / s) - cst (v.k / Q) a b (z / s)) := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  have h0 := dv_ev v.q0 a b z; have h1 := dv_ev v.q1 a b z
  have h2 := dv_ev v.q2 a b z; have h3 := dv_ev v.q3 a b z
  simp only [VP.gapE, E.ev, AE, BE, eE, sE, tE, hor_ev, VP.V, cst]
  rw [show 1 + a * b = s from hs.symm]
  push_cast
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

/-- The polynomial of the infinitesimal inequality, `r = ±2`; `a` is `y`. -/
def VP.hjbE (v : VP) (r : Int) : E :=
  let u : E := .add (.c 1) (.mul .a .a)
  let w : E := .mul .z .a
  let d : P1 → E := fun q => hor .a (der q)
  .add (.mul u (.add (.add (d v.q0) (.mul (d v.q1) w))
      (.add (.mul (d v.q2) (.mul w w)) (.mul (d v.q3) (.mul w (.mul w w))))))
    (.add (.add (.c (-2 * Q)) (.add (.mul (.mul (.c (-2 * v.k)) u) .z)
        (.mul (.c (2 * Q)) (.mul w w))))
      (.mul (.add (.c (-r)) (.mul .z (.add (.c (-1)) (.mul .a .a))))
        (.add (hor .a v.q1) (.add (.mul (hor .a v.q2) (.mul (.c 2) w))
          (.mul (hor .a v.q3) (.mul (.c 3) (.mul w w)))))))

theorem VP.hjbE_ev (v : VP) (r : Int) (y b z : ℝ) :
    (v.hjbE r).ev y b (z * (1 + y ^ 2)) = Q * ((1 + y ^ 2) * v.Vy y (z * y * (1 + y ^ 2)) - 2 -
      2 * (1 + y ^ 2) ^ 2 * (v.k / Q * z - y ^ 2 * z ^ 2) -
      (r + z * (1 - y ^ 2) * (1 + y ^ 2)) * v.Vw y (z * y * (1 + y ^ 2))) := by
  have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
  simp only [VP.hjbE, E.ev, hor_ev, VP.Vy, VP.Vw]
  push_cast
  field_simp
  ring

theorem VP.HJB_of (v : VP) {Y : ℝ} (h : ∀ r : Int, r = 2 ∨ r = -2 → ∀ y ζ : ℝ, 0 ≤ y → y ≤ Y → |ζ| ≤ 1 →
    |ζ| * y ^ 2 ≤ 1 → 0 ≤ (v.hjbE r).ev y 0 ζ) : HJB v.Vy v.Vw (v.k / Q) 0 Y := by
  intro y z h0 _ h1 h2 h3
  have hu : 0 < 1 + y ^ 2 := by positivity
  have e1 : |z * (1 + y ^ 2)| ≤ 1 := by rwa [abs_mul, abs_of_pos hu]
  have e2 : |z * (1 + y ^ 2)| * y ^ 2 ≤ 1 := by rwa [abs_mul, abs_of_pos hu]
  have a1 := h 2 (Or.inl rfl) y _ h0 h1 e1 e2
  have a2 := h (-2) (Or.inr rfl) y _ h0 h1 e1 e2
  rw [VP.hjbE_ev] at a1 a2
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  replace a1 := nonneg_of_mul_nonneg_right a1 hQ
  replace a2 := nonneg_of_mul_nonneg_right a2 hQ
  have key : (1 + y ^ 2) * hjb v.Vy v.Vw (v.k / Q) y z ≤ 0 := by
    unfold hjb
    push_cast at a1 a2
    set W := v.Vw y (z * y * (1 + y ^ 2))
    have e : (1 + y ^ 2) * (2 / (1 + y ^ 2) + 2 * (1 + y ^ 2) * (v.k / Q * z - y ^ 2 * z ^ 2) +
        2 * |W| / (1 + y ^ 2) + W * (z * (1 - y ^ 2)) - v.Vy y (z * y * (1 + y ^ 2))) =
        2 + 2 * (1 + y ^ 2) ^ 2 * (v.k / Q * z - y ^ 2 * z ^ 2) + 2 * |W| +
        W * (z * (1 - y ^ 2)) * (1 + y ^ 2) - (1 + y ^ 2) * v.Vy y (z * y * (1 + y ^ 2)) := by
      field_simp
    rw [e]
    rcases abs_cases W with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  by_contra hn
  exact absurd key (not_le.2 (mul_pos hu (not_le.1 hn)))

end ReducedBody
