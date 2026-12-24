module

public import problems.reduced_body_max_area.lean.Potential

@[expose] public section

open Real Set

namespace ReducedBody

/-- A continuously differentiable function of two variables with its partial derivatives. -/
structure C1 (V Vy Vw : ℝ → ℝ → ℝ) : Prop where
  deriv : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2)
    (Vy p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + Vw p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p
  cy : Continuous fun p : ℝ × ℝ => Vy p.1 p.2
  cw : Continuous fun p : ℝ × ℝ => Vw p.1 p.2

/-- The infinitesimal inequality, in the variables `y` and `z`, where `w = z y (1 + y ^ 2)`. -/
noncomputable def hjb (Vy Vw : ℝ → ℝ → ℝ) (k y z : ℝ) : ℝ :=
  2 / (1 + y ^ 2) + 2 * (1 + y ^ 2) * (k * z - y ^ 2 * z ^ 2) +
    2 * |Vw y (z * y * (1 + y ^ 2))| / (1 + y ^ 2) +
    Vw y (z * y * (1 + y ^ 2)) * (z * (1 - y ^ 2)) - Vy y (z * y * (1 + y ^ 2))

/-- The infinitesimal inequality for `Y₀ ≤ y ≤ Y`. -/
def HJB (Vy Vw : ℝ → ℝ → ℝ) (k Y₀ Y : ℝ) : Prop :=
  ∀ y z, 0 ≤ y → Y₀ ≤ y → y ≤ Y → |z| * (1 + y ^ 2) ≤ 1 → |z| * (1 + y ^ 2) * y ^ 2 ≤ 1 →
    hjb Vy Vw k y z ≤ 0

variable {V Vy Vw : ℝ → ℝ → ℝ}

theorem C1.taylor (hV : C1 V Vy Vw) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ c p q : ℝ × ℝ, ‖c‖ ≤ R → ‖p - c‖ ≤ η → ‖q - c‖ ≤ η →
      |V p.1 p.2 - V q.1 q.2 - (Vy c.1 c.2 * (p.1 - q.1) + Vw c.1 c.2 * (p.2 - q.2))| ≤
        ε * ‖p - q‖ := by
  set f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    Vy p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + Vw p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ with hf'
  have hc : Continuous f' := (hV.cy.smul continuous_const).add (hV.cw.smul continuous_const)
  have hu := (isCompact_closedBall (0 : ℝ × ℝ) (R + 1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min (η / 2) 1, by positivity, fun c p q hcR hp hq => ?_⟩
  have h1 : min (η / 2) 1 ≤ η / 2 := min_le_left _ _
  have h2 : min (η / 2) 1 ≤ 1 := min_le_right _ _
  have key := (convex_closedBall c (min (η / 2) 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun p : ℝ × ℝ => V p.1 p.2) (f' := f') (φ := f' c) (C := ε)
    (fun x _ => (hV.deriv x).hasFDerivWithinAt) (fun x hx => ?_)
    (x := q) (y := p) (by rwa [mem_closedBall_iff_norm]) (by rwa [mem_closedBall_iff_norm])
  · simpa [hf', Real.norm_eq_abs] using key
  · rw [mem_closedBall_iff_norm] at hx
    rw [← dist_eq_norm]
    refine (h x ?_ c ?_ ?_).le
    · rw [mem_closedBall_zero_iff]
      calc ‖x‖ = ‖c + (x - c)‖ := by congr 1; abel
        _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ R + 1 := by linarith
    · rw [mem_closedBall_zero_iff]; linarith
    · rw [dist_eq_norm]; linarith

theorem hjb_near (hV : C1 V Vy Vw) {k Y₀ Y : ℝ} (H : HJB Vy Vw k Y₀ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y z, 0 ≤ y → Y₀ ≤ y → y ≤ Y → |z| ≤ 1 → |z| * (1 + y ^ 2) ≤ 1 + η →
      |z| * (1 + y ^ 2) * y ^ 2 ≤ 1 + η → hjb Vy Vw k y z ≤ ε := by
  have hc : Continuous fun p : ℝ × ℝ => hjb Vy Vw k p.1 p.2 := by
    have c1 : Continuous fun p : ℝ × ℝ => Vy p.1 (p.2 * p.1 * (1 + p.1 ^ 2)) :=
      hV.cy.comp (f := fun p : ℝ × ℝ => (p.1, p.2 * p.1 * (1 + p.1 ^ 2))) (by fun_prop)
    have c2 : Continuous fun p : ℝ × ℝ => Vw p.1 (p.2 * p.1 * (1 + p.1 ^ 2)) :=
      hV.cw.comp (f := fun p : ℝ × ℝ => (p.1, p.2 * p.1 * (1 + p.1 ^ 2))) (by fun_prop)
    have hne : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 ≠ 0 := fun p => by positivity
    unfold hjb
    refine ((((continuous_const.div (by fun_prop) hne).add (by fun_prop)).add
      (((continuous_const.mul c2.abs)).div (by fun_prop) hne)).add (c2.mul (by fun_prop))).sub c1
  have hu := ((isCompact_Icc (a := (0 : ℝ)) (b := Y)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η / 2, by positivity, fun y z h0 h0' h1 h2 h3 h4 => ?_⟩
  set c := 1 / (1 + η / 2) with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by positivity)]; linarith
  have hc2 : c * (1 + η / 2) = 1 := by rw [hcdef]; field_simp
  have e1 : |c * z| = c * |z| := by rw [abs_mul, abs_of_pos hc0]
  have h5 := H y (c * z) h0 h0' h1 (by rw [e1]; nlinarith) (by rw [e1]; nlinarith)
  have h6 := h (y, z) ⟨⟨h0, h1⟩, abs_le.mp h2⟩ (y, c * z)
    ⟨⟨h0, h1⟩, abs_le.mp (by rw [e1]; nlinarith [abs_nonneg z])⟩ (by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hη, ?_⟩
      rw [Real.dist_eq, show z - c * z = (1 - c) * z by ring, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg z])
  rw [Real.dist_eq, abs_lt] at h6
  simp only at h6; linarith

set_option maxHeartbeats 800000 in
theorem short_aux {k Y a b z τ τ' M' p q ε : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hba : b < a) (haY : a ≤ Y)
    (hM0 : 0 ≤ M') (hqM : |q| ≤ M') (hz : |z| ≤ 1) (hτ : |τ| ≤ 1) (hτ' : |τ'| ≤ 1)
    (HH' : 2 / (1 + a ^ 2) + 2 * (1 + a ^ 2) * (k * z - a ^ 2 * z ^ 2) + 2 * |q| / (1 + a ^ 2) +
      q * (z * (1 - a ^ 2)) - p ≤ ε / 4) :
    cst k a b z + q * ((τ' - τ) * ((a - b) / (1 + a * b)) + z * (a - b) * (1 - a * b)) -
      p * (a - b) ≤ ε / 4 * (a - b) +
      (a - b) * (2 * Y + (2 * k * Y + 2 * Y * (1 + 2 * Y ^ 2)) + 2 * M' * Y + M' * Y) * (a - b) := by
  have ha : 0 < a := by linarith
  have hY : 0 < Y := by linarith
  have hab : 0 < 1 + a * b := by positivity
  obtain ⟨t1, t2⟩ := abs_le.mp hτ
  obtain ⟨t3, t4⟩ := abs_le.mp hτ'
  obtain ⟨e, he⟩ : ∃ e, e = a - b := ⟨_, rfl⟩
  have he0 : 0 < e := by linarith
  rw [← he]
  have habY : a * b ≤ Y ^ 2 := by nlinarith
  have haY2 : a ^ 2 ≤ Y ^ 2 := by gcongr
  have f1 : 1 / (1 + a * b) ≤ 1 / (1 + a ^ 2) + Y * e := by
    have h3 : 1 / (1 + a * b) - 1 / (1 + a ^ 2) = a * e / ((1 + a * b) * (1 + a ^ 2)) := by
      rw [he]; field_simp; ring
    have h5 : 1 ≤ (1 + a * b) * (1 + a ^ 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith [mul_pos ha hb]) (by linarith [sq_nonneg a])
    have h3' : a * e / ((1 + a * b) * (1 + a ^ 2)) ≤ a * e := div_le_self (by positivity) h5
    have h4 : a * e ≤ Y * e := by gcongr
    linarith
  obtain ⟨z1, z2⟩ := abs_le.mp hz
  have f2 : 2 * (1 + a * b) * (k * z - a * b * z ^ 2) ≤
      2 * (1 + a ^ 2) * (k * z - a ^ 2 * z ^ 2) + (2 * k * Y + 2 * Y * (1 + 2 * Y ^ 2)) * e := by
    have h3 : 2 * (1 + a * b) * (k * z - a * b * z ^ 2) =
      2 * (1 + a ^ 2) * (k * z - a ^ 2 * z ^ 2) - 2 * k * (a * e) * z +
        2 * (a * e) * z ^ 2 * (1 + a ^ 2 + a * b) := by rw [he]; ring
    have h4 : -(2 * k * (a * e) * z) ≤ 2 * k * (Y * e) := by
      have : -(2 * k * (a * e) * z) = 2 * k * (a * e) * (-z) := by ring
      rw [this]
      calc 2 * k * (a * e) * (-z) ≤ 2 * k * (a * e) * 1 := by gcongr; linarith
        _ ≤ 2 * k * (Y * e) := by rw [mul_one]; gcongr
    have h5 : z ^ 2 ≤ 1 := by nlinarith
    have h6 : 2 * (a * e) * z ^ 2 * (1 + a ^ 2 + a * b) ≤ 2 * (Y * e) * 1 * (1 + Y ^ 2 + Y ^ 2) := by
      gcongr
    rw [h3]; nlinarith
  have f3 : q * (τ' - τ) * (1 / (1 + a * b)) ≤ 2 * |q| / (1 + a ^ 2) + 2 * M' * Y * e := by
    have h3 : q * (τ' - τ) ≤ |q| * 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr; rw [abs_le]; constructor <;> linarith
    calc q * (τ' - τ) * (1 / (1 + a * b)) ≤ |q| * 2 * (1 / (1 + a * b)) := by gcongr
      _ ≤ |q| * 2 * (1 / (1 + a ^ 2) + Y * e) := by gcongr
      _ = 2 * |q| / (1 + a ^ 2) + 2 * (|q| * (Y * e)) := by ring
      _ ≤ 2 * |q| / (1 + a ^ 2) + 2 * (M' * (Y * e)) := by gcongr
      _ = _ := by ring
  have f4 : q * (z * (1 - a * b)) ≤ q * (z * (1 - a ^ 2)) + M' * Y * e := by
    have h3 : q * (z * (1 - a * b)) = q * (z * (1 - a ^ 2)) + q * z * (a * e) := by rw [he]; ring
    have h4 : q * z * (a * e) ≤ M' * 1 * (Y * e) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a * e)]; gcongr
    rw [h3]; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * (1 / (1 + a * b)) + 2 * (1 + a * b) * (k * z - a * b * z ^ 2) +
      q * (τ' - τ) * (1 / (1 + a * b)) + q * (z * (1 - a * b)) - p := ⟨_, rfl⟩
  have f5 : X ≤ ε / 4 +
        (2 * Y + (2 * k * Y + 2 * Y * (1 + 2 * Y ^ 2)) + 2 * M' * Y + M' * Y) * e := by
    have : 2 / (1 + a ^ 2) = 2 * (1 / (1 + a ^ 2)) := by ring
    rw [this] at HH'
    rw [hX]; linarith
  have f7 := mul_le_mul_of_nonneg_left f5 he0.le
  have f8 : cst k a b z + q * ((τ' - τ) * (e / (1 + a * b)) + z * e * (1 - a * b)) - p * e = e * X := by
    rw [cst, ← he, hX]; ring
  rw [f8]; linarith

set_option maxHeartbeats 800000 in
theorem short_ok (hV : C1 V Vy Vw) {k Y₀ Y : ℝ} (hk : 0 ≤ k) (hY : 0 ≤ Y) (H : HJB Vy Vw k Y₀ Y) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ShortOK V k Y₀ Y ε δ := by
  -- a bound for the derivative in `w`
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (Y + Y * (1 + Y ^ 2))).exists_bound_of_continuousOn
    hV.cw.continuousOn
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  set C := 5 + 3 * Y ^ 2 with hC
  have hCpos : 0 < C := by positivity
  set B := 2 * Y + (2 * k * Y + 2 * Y * (1 + 2 * Y ^ 2)) + 2 * M' * Y + M' * Y with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨η₁, hη₁, h1⟩ := hV.taylor (Y + Y * (1 + Y ^ 2)) (ε := ε / (4 * C)) (by positivity)
  obtain ⟨η₂, hη₂, h2⟩ := hjb_near hV H (ε := ε / 4) (by positivity)
  set e₀ := min (η₁ / C) (min (η₂ / (Y + Y * (1 + Y ^ 2) + 1)) (ε / (4 * (B + 1)))) with he₀
  have he₀0 : 0 < e₀ := by positivity
  refine ⟨e₀ / (1 + Y ^ 2), by positivity, ?_⟩
  intro a b z τ τ' wa wb hb hba ha₀ haY hT hτ hτ' hwa hwb hda hdb
  have ha : 0 < a := by linarith
  have hab : 0 < 1 + a * b := by positivity
  set e := a - b with he
  have he0 : 0 < e := by linarith
  set T := e / (1 + a * b) with hTdef
  have hT0 : 0 < T := by positivity
  have hTe : T ≤ e := div_le_self he0.le (by nlinarith)
  have hTm : T * (1 + a * b) = e := by rw [hTdef]; field_simp
  have hee : e ≤ e₀ := by
    rw [le_div_iff₀ (by positivity)] at hT
    have : 1 + a * b ≤ 1 + Y ^ 2 := by nlinarith
    nlinarith
  have l1 : e * C ≤ η₁ := by
    have := hee.trans (min_le_left _ _); rwa [le_div_iff₀ hCpos] at this
  have l2 : e * (Y + Y * (1 + Y ^ 2) + 1) ≤ η₂ := by
    have := (hee.trans (min_le_right _ _)).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have l3 : e * (4 * (B + 1)) ≤ ε := by
    have := (hee.trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨t1, t2⟩ := abs_le.mp hτ
  obtain ⟨t3, t4⟩ := abs_le.mp hτ'
  -- bounds for `z`
  have hz1 : |z| * (1 + a * b) ≤ 1 := by
    have h3 : |z| * a * (1 + b ^ 2) ≤ b + T := by
      have : |z| * a * (1 + b ^ 2) = |wb - τ' * T| := by
        rw [hwb, show τ' * T + z * a * (1 + b ^ 2) - τ' * T = z * (a * (1 + b ^ 2)) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < a * (1 + b ^ 2))]; ring
      rw [this]
      refine (abs_sub _ _).trans (add_le_add hdb.1 ?_)
      rw [abs_mul, abs_of_pos hT0]; nlinarith
    have h4 : (b + T) * (1 + a * b) = a * (1 + b ^ 2) := by
      rw [add_mul, hTm, he]; ring
    have h5 : 0 < a * (1 + b ^ 2) := by positivity
    have h6 : |z| * a * (1 + b ^ 2) * (1 + a * b) ≤ a * (1 + b ^ 2) := by
      rw [← h4]; exact mul_le_mul_of_nonneg_right h3 hab.le
    nlinarith
  have hz0 := abs_nonneg z
  have hz : |z| ≤ 1 := by nlinarith [mul_pos ha hb]
  have hz2 : |z| * (1 + a ^ 2) ≤ 1 + η₂ := by
    have : |z| * (1 + a ^ 2) = |z| * (1 + a * b) + |z| * (a * e) := by rw [he]; ring
    have h3 : |z| * (a * e) ≤ 1 * (Y * e) := by gcongr
    have h4 : 0 ≤ e * (Y * (1 + Y ^ 2)) := by positivity
    rw [this]; linarith
  have hz3 : |z| * (1 + a ^ 2) * a ^ 2 ≤ 1 + η₂ := by
    have h3 : |z| * b * (1 + a ^ 2) * a ≤ 1 + a * T := by
      have : |z| * b * (1 + a ^ 2) = |wa - τ * T| := by
        rw [hwa, show τ * T + z * b * (1 + a ^ 2) - τ * T = z * (b * (1 + a ^ 2)) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < b * (1 + a ^ 2))]; ring
      rw [this]
      have h5 : |wa - τ * T| ≤ |wa| + T := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos hT0]; nlinarith
      nlinarith [hda.2]
    have h4 : |z| * (1 + a ^ 2) * a ^ 2 = |z| * b * (1 + a ^ 2) * a + |z| * (a * (1 + a ^ 2) * e) := by
      rw [he]; ring
    have h5 : |z| * (a * (1 + a ^ 2) * e) ≤ 1 * (Y * (1 + Y ^ 2) * e) := by gcongr
    have h6 : a * T ≤ Y * e := by gcongr
    rw [h4]; linarith
  have HH := h2 a z ha.le ha₀ haY hz hz2 hz3
  -- the expansion
  set w₀ := z * a * (1 + a ^ 2) with hw₀
  have hw₀n : |w₀| ≤ Y * (1 + Y ^ 2) := by
    rw [hw₀, mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < a * (1 + a ^ 2))]
    calc |z| * (a * (1 + a ^ 2)) ≤ 1 * (Y * (1 + Y ^ 2)) := by gcongr
      _ = _ := one_mul _
  have hcn : ‖((a, w₀) : ℝ × ℝ)‖ ≤ Y + Y * (1 + Y ^ 2) := by
    rw [Prod.norm_def, max_le_iff]
    simp only [Real.norm_eq_abs, abs_of_pos ha]
    have : 0 ≤ Y * (1 + Y ^ 2) := by positivity
    constructor <;> linarith
  have habY : a * b ≤ Y ^ 2 := by nlinarith
  have haY2 : a ^ 2 ≤ Y ^ 2 := by gcongr
  have b1 : |wa - w₀| ≤ e * C := by
    rw [show wa - w₀ = τ * T - z * (e * (1 + a ^ 2)) by rw [hwa, hw₀, he]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hT0, abs_of_pos (by positivity : 0 < e * (1 + a ^ 2))]
    have h3 : |τ| * T ≤ 1 * e := by gcongr
    have h4 : |z| * (e * (1 + a ^ 2)) ≤ 1 * (e * (1 + Y ^ 2)) := by gcongr
    have := mul_nonneg he0.le (sq_nonneg Y); rw [hC]; linarith
  have b2 : |wb - w₀| ≤ e * C := by
    rw [show wb - w₀ = τ' * T - z * (e * (a * (a + b))) by rw [hwb, hw₀, he]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hT0, abs_of_pos (by positivity : 0 < e * (a * (a + b)))]
    have h3 : |τ'| * T ≤ 1 * e := by gcongr
    have h4 : |z| * (e * (a * (a + b))) ≤ 1 * (e * (2 * Y ^ 2)) := by
      have h5 : a * (a + b) ≤ 2 * Y ^ 2 := by rw [mul_add, ← sq]; linarith
      gcongr
    have := mul_nonneg he0.le (sq_nonneg Y); rw [hC]; linarith
  have b0 : wa - wb = -((τ' - τ) * T + z * e * (1 - a * b)) := by rw [hwa, hwb, he]; ring
  have b3 : |wa - wb| ≤ e * C := by
    rw [b0, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_assoc, abs_mul z, abs_mul e, abs_of_pos hT0, abs_of_pos he0]
    have h3 : |τ' - τ| * T ≤ 2 * e := by
      have : |τ' - τ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      gcongr
    have h5 : |1 - a * b| ≤ 1 + Y ^ 2 := by
      have := mul_pos ha hb; have := sq_nonneg Y
      rw [abs_le]; constructor <;> linarith
    have h4 : |z| * (e * |1 - a * b|) ≤ 1 * (e * (1 + Y ^ 2)) := by gcongr
    have := mul_nonneg he0.le (sq_nonneg Y); rw [hC]; linarith
  have heC : e ≤ e * C := by have := mul_nonneg he0.le (sq_nonneg Y); rw [hC]; linarith
  have E := h1 (a, w₀) (a, wa) (b, wb) hcn
    (by
      rw [Prod.norm_def, max_le_iff]
      simp only [Prod.mk_sub_mk, sub_self, norm_zero, Real.norm_eq_abs]
      exact ⟨hη₁.le, b1.trans l1⟩)
    (by
      rw [Prod.norm_def, max_le_iff]
      simp only [Prod.mk_sub_mk, Real.norm_eq_abs]
      refine ⟨?_, b2.trans l1⟩
      rw [abs_sub_comm, abs_of_pos he0]; exact heC.trans l1)
  have hn : ‖((a, wa) : ℝ × ℝ) - (b, wb)‖ ≤ e * C := by
    rw [Prod.norm_def, max_le_iff]
    simp only [Prod.mk_sub_mk, Real.norm_eq_abs]
    exact ⟨by rw [abs_of_pos he0]; exact heC, b3⟩
  have E' : ε / (4 * C) * ‖((a, wa) : ℝ × ℝ) - (b, wb)‖ ≤ ε / 4 * e := by
    calc _ ≤ ε / (4 * C) * (e * C) := by gcongr
      _ = _ := by field_simp
  have E'' := (abs_le.mp (E.trans E')).1
  simp only at E''
  rw [← he, b0] at E''
  -- conclusion
  have hqM : |Vw a w₀| ≤ M' := (hM (a, w₀) (by rwa [mem_closedBall_zero_iff])).trans (le_max_left _ _)
  have HH' : 2 / (1 + a ^ 2) + 2 * (1 + a ^ 2) * (k * z - a ^ 2 * z ^ 2) +
      2 * |Vw a w₀| / (1 + a ^ 2) + Vw a w₀ * (z * (1 - a ^ 2)) - Vy a w₀ ≤ ε / 4 := HH
  have key := short_aux hk hb hba haY hM0 hqM hz hτ hτ' HH'
  have l3' : B * (a - b) ≤ ε / 4 := by rw [← he]; linarith
  rw [← he] at key l3'
  rw [show e / (1 + a * b) = T from rfl] at key
  have h5 : e * (B * e) ≤ e * (ε / 4) := by gcongr
  have h6 : e * (2 * Y + (2 * k * Y + 2 * Y * (1 + 2 * Y ^ 2)) + 2 * M' * Y + M' * Y) * e =
    e * (B * e) := by rw [hB]; ring
  have h7 := mul_pos hε he0
  linarith

end ReducedBody
