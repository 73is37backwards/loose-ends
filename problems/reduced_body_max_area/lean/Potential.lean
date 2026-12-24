module

public import problems.reduced_body_max_area.lean.Path

@[expose] public section

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

/-- The coordinate `cot (x / 2)`. -/
noncomputable def yy (x : ℝ) : ℝ := cos (x / 2) / sin (x / 2)

/-- Contribution of a step from `a` to `b` in the coordinate `yy`. -/
noncomputable def cst (k a b z : ℝ) : ℝ :=
  2 * (a - b) / (1 + a * b) + 2 * (a - b) * (1 + a * b) * (k * z - a * b * z ^ 2)

section trig
variable {x x' : ℝ}

theorem half_pos (h0 : 0 < x) (h1 : x < π) : 0 < sin (x / 2) ∧ 0 < cos (x / 2) :=
  ⟨sin_pos' (by linarith) (by linarith), cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩⟩

theorem yy_pos (h0 : 0 < x) (h1 : x < π) : 0 < yy x :=
  div_pos (half_pos h0 h1).2 (half_pos h0 h1).1

theorem sin_double (x : ℝ) : sin x = 2 * sin (x / 2) * cos (x / 2) := by
  rw [← sin_two_mul]; congr 1; ring

theorem cos_double (x : ℝ) : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
  rw [← cos_two_mul']; congr 1; ring

theorem one_add_yy (h0 : 0 < x) (h1 : x < π) : 1 + yy x ^ 2 = 1 / sin (x / 2) ^ 2 := by
  have := (half_pos h0 h1).1.ne'
  rw [yy]; field_simp; exact sin_sq_add_cos_sq _

theorem sin_yy (h0 : 0 < x) (h1 : x < π) : sin x = 2 * yy x / (1 + yy x ^ 2) := by
  have := (half_pos h0 h1).1.ne'
  rw [one_add_yy h0 h1, sin_double, yy]; field_simp

theorem cos_yy (h0 : 0 < x) (h1 : x < π) : cos x = (yy x ^ 2 - 1) / (1 + yy x ^ 2) := by
  have := (half_pos h0 h1).1.ne'
  rw [one_add_yy h0 h1, cos_double, yy]; field_simp

theorem tan_yy (h0 : 0 < x) (h1 : x < x') (h2 : x' < π) :
    tan ((x' - x) / 2) = (yy x - yy x') / (1 + yy x * yy x') := by
  have a1 := half_pos h0 (h1.trans h2)
  have a2 := half_pos (h0.trans h1) h2
  have a3 := half_pos (x := x' - x) (by linarith) (by linarith)
  have e1 : (x' - x) / 2 = x' / 2 - x / 2 := by ring
  have e2 : 1 + yy x * yy x' = cos ((x' - x) / 2) / (sin (x / 2) * sin (x' / 2)) := by
    rw [e1, cos_sub, yy, yy]; have := a1.1.ne'; have := a2.1.ne'; field_simp; ring
  have e3 : yy x - yy x' = sin ((x' - x) / 2) / (sin (x / 2) * sin (x' / 2)) := by
    rw [e1, sin_sub, yy, yy]; have := a1.1.ne'; have := a2.1.ne'; field_simp
  rw [e2, e3, tan_eq_sin_div_cos]
  have := a1.1.ne'; have := a2.1.ne'; have := a3.2.ne'; field_simp

theorem yy_lt (h0 : 0 < x) (h1 : x < x') (h2 : x' < π) : yy x' < yy x := by
  have a3 := half_pos (x := x' - x) (by linarith) (by linarith)
  have h := tan_yy h0 h1 h2
  have p1 := yy_pos h0 (h1.trans h2); have p2 := yy_pos (h0.trans h1) h2
  have h3 : 0 < tan ((x' - x) / 2) := by rw [tan_eq_sin_div_cos]; exact div_pos a3.1 a3.2
  rw [h, div_pos_iff_of_pos_right (by positivity)] at h3; linarith

theorem tan_half_yy (x : ℝ) : tan (x / 2) = 1 / yy x := by
  rw [tan_eq_sin_div_cos, yy, one_div_div]

end trig

/-- A common origin and chosen chords, with a gap of sign `+` in front. -/
structure Frame (K : Set Plane) (o : Plane) (a g : ℝ) (mm : ℝ → Plane) : Prop where
  red : Red K
  mem : o ∈ K
  g_pos : 0 < g
  g_lt : g < π
  ua : Unit1 K a
  ug : Unit1 K (a + g)
  gap : IsGap K a (a + g) 1
  mid : ∀ t, Unit1 K t → Mid K o t (mm t)
  da : dd K o a = 0
  dg : dd K o (a + g) = 0
  xa : ⟪mm a, u a⟫ = 0
  xb : ⟪mm a, u (a + π / 2)⟫ = -tan (g / 2)

theorem Mid.pi {K : Set Plane} {o m : Plane} {t : ℝ} (h : Mid K o t m) : Mid K o (t + π) m := by
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := h
  refine ⟨q, p, by rw [u_pi, ← h1]; abel, h3, ?_, by abel⟩
  have := h2.two_pi; rwa [show t + 2 * π = t + π + π by ring] at this

theorem Red.frame {K : Set Plane} (H : Red K) {a g : ℝ} (hg : 0 < g) (hg' : g < π)
    (hU : Unit1 K a) (hU' : Unit1 K (a + g)) (G : IsGap K a (a + g) 1) :
    ∃ o mm, Frame K o a g mm := by
  classical
  obtain ⟨-, -, -, P, Q, a1, a2, a3, a4, a5⟩ := id G
  set o : Plane := (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q with ho
  have h0 : ∀ t, ∃ m, Unit1 K t → Mid K o t m := fun t => by
    by_cases h : Unit1 K t
    · obtain ⟨m, hm⟩ := H.exists_mid h o; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mm hmm using h0
  have e1 := supp_diff hU a1 a3
  have e2 := supp_diff hU' a2 a4
  have hs : 0 < sin g := sin_pos' hg hg'
  have key : ⟪mm a, u a⟫ = 0 ∧ ⟪mm a, u (a + g)⟫ = cos g - 1 := by
    obtain ⟨p, q, h1, h2, h3, h4⟩ := hmm a hU
    have h5 : q = Q := by
      rcases a5 with ⟨-, -, b⟩ | ⟨b, -⟩
      · exact b _ h3
      · norm_num at b
    subst h5
    have h6 : mm a = u a - (P - q) := by rw [h4, ho, ← h1]; module
    rw [h6]
    constructor
    · rw [inner_sub_left, inner_sub_left, inner_u_self]; linarith
    · rw [inner_sub_left, inner_sub_left, u_inner, show a - (a + g) = -g by ring, cos_neg]; linarith
  refine ⟨o, mm, H, H.conv a1.1 a3.1 (by norm_num) (by norm_num) (by norm_num), hg, hg', hU, hU', G,
    hmm, ?_, ?_, key.1, ?_⟩
  · rw [dd, supp, ← a1.2, ho, inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
  · rw [dd, supp, ← a2.2, ho, inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
  · have h := inner_rot (mm a) a (a + g)
    rw [key.1, key.2, show a + g - a = g by ring] at h
    rw [tan_half_eq hg hg', ← neg_div, eq_div_iff hs.ne']; linarith

/-- First coordinate of the chord, divided by `sin`. -/
noncomputable def ww (a : ℝ) (mm : ℝ → Plane) (x : ℝ) : ℝ := ⟪mm (a + x), u a⟫ / sin x

/-- The potential along a partition. -/
noncomputable def pot (K : Set Plane) (o : Plane) (a : ℝ) (mm : ℝ → Plane) (V : ℝ → ℝ → ℝ)
    (k x : ℝ) : ℝ :=
  V (yy x) (ww a mm x) + cos x / sin x * dd K o (a + x) ^ 2 - 2 * k * (dd K o (a + x) / sin x)

/-- The region where the state lies. -/
def Dom (y w : ℝ) : Prop := |w| ≤ y ∧ |w| * y ≤ 1

namespace Frame
variable {K : Set Plane} {o : Plane} {a g : ℝ} {mm : ℝ → Plane} (F : Frame K o a g mm)
include F

theorem dom {x : ℝ} (h0 : 0 < x) (h1 : x < π) (hU : Unit1 K (a + x)) :
    Dom (yy x) (ww a mm x) := by
  have h2 := (F.mid _ hU).abs_le F.red.comp (F.mid _ F.ua)
  have h3 := (F.mid _ hU).abs_le_rev F.red.comp (F.mid _ F.ua)
  rw [inner_sub_left, F.xa, sub_zero, show a + x - a = x by ring] at h2 h3
  have hs := sin_pos' h0 h1
  have hy := yy_pos h0 h1
  rw [Dom, ww, abs_div, abs_of_pos hs]
  constructor
  · rw [div_le_iff₀ hs]; refine h3.trans (le_of_eq ?_)
    rw [sin_yy h0 h1, cos_yy h0 h1]; field_simp; ring
  · rw [div_mul_eq_mul_div, div_le_one hs, ← le_div_iff₀ hy]; refine h2.trans (le_of_eq ?_)
    rw [sin_yy h0 h1, cos_yy h0 h1]; field_simp; ring

theorem start : ww a mm g = 1 / yy g := by
  have h := (F.gap.mid F.ua F.ug (F.mid _ F.ua) (F.mid _ F.ug)).2
  rw [inner_sub_left, F.xa, sub_zero, show a + g - a = g by ring, one_mul] at h
  rw [ww, h, ← tan_half_eq F.g_pos F.g_lt, tan_half_yy]

omit F in
/-- Contribution of a step, up to the change of the potential of the known terms. -/
theorem cost_eq (k : ℝ) {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') (h2 : x' < π) :
    cost K o (a + x) (a + x') =
      cst k (yy x) (yy x') (inn (dd K o (a + x)) (dd K o (a + x')) x x' / (2 * yy x * yy x')) +
      (cos x / sin x * dd K o (a + x) ^ 2 - 2 * k * (dd K o (a + x) / sin x)) -
      (cos x' / sin x' * dd K o (a + x') ^ 2 - 2 * k * (dd K o (a + x') / sin x')) := by
  have hs := sin_pos' h0 (h1.trans h2)
  have hs' := sin_pos' (h0.trans h1) h2
  have hd := sin_pos' (x := x' - x) (by linarith) (by linarith)
  have p1 := yy_pos h0 (h1.trans h2); have p2 := yy_pos (h0.trans h1) h2
  set D := dd K o (a + x); set E := dd K o (a + x')
  set A := inn D E x x' with hA
  have hc : cos x / sin x - cos x' / sin x' = sin (x' - x) / (sin x * sin x') := by
    rw [sin_sub]; field_simp
  have hc' : cos x / sin x - cos x' / sin x' =
      (yy x - yy x') * (1 + yy x * yy x') / (2 * yy x * yy x') := by
    rw [sin_yy h0 (h1.trans h2), sin_yy (h0.trans h1) h2, cos_yy h0 (h1.trans h2),
      cos_yy (h0.trans h1) h2]; field_simp; ring
  have e1 : (cos x / sin x - cos x' / sin x') * A = D / sin x - E / sin x' := by
    rw [hc, hA, inn]; field_simp
  have e2 : loss D E (x' - x) = cos x' / sin x' * E ^ 2 - cos x / sin x * D ^ 2 +
      (cos x / sin x - cos x' / sin x') * A ^ 2 := by
    rw [hc, hA, inn, loss]
    have e3 : cos (x' - x) = cos x' * cos x + sin x' * sin x := cos_sub _ _
    have e4 : sin (x' - x) = sin x' * cos x - cos x' * sin x := sin_sub _ _
    rw [div_eq_iff hd.ne']
    field_simp
    rw [e3, e4]
    have s1 := sin_sq_add_cos_sq x; have s2 := sin_sq_add_cos_sq x'
    have c1 : cos x ^ 2 = 1 - sin x ^ 2 := by linarith
    have c2 : cos x' ^ 2 = 1 - sin x' ^ 2 := by linarith
    ring_nf
    simp only [c1, c2]
    ring_nf
  have e5 : cst k (yy x) (yy x') (A / (2 * yy x * yy x')) = 2 * tan ((x' - x) / 2) +
      2 * k * ((cos x / sin x - cos x' / sin x') * A) -
      (cos x / sin x - cos x' / sin x') * A ^ 2 := by
    rw [hc', tan_yy h0 h1 h2, cst]; field_simp; ring
  rw [cost, show a + x' - (a + x) = x' - x by ring, e2, e5, e1]; ring

omit F in
/-- The state equations of a step. -/
theorem state {x x' z : ℝ} (h0 : 0 < x) (h1 : x < x') (h2 : x' < π) {ξ ξ' A τ τ' : ℝ}
    (hz : z = A / (2 * yy x * yy x')) (e1 : A = ξ - τ * (tan ((x' - x) / 2) * sin x))
    (e2 : ξ' = A + τ' * (tan ((x' - x) / 2) * sin x')) :
    ξ / sin x = τ * ((yy x - yy x') / (1 + yy x * yy x')) + z * yy x' * (1 + yy x ^ 2) ∧
    ξ' / sin x' = τ' * ((yy x - yy x') / (1 + yy x * yy x')) + z * yy x * (1 + yy x' ^ 2) := by
  have hs := sin_pos' h0 (h1.trans h2)
  have hs' := sin_pos' (h0.trans h1) h2
  have p1 := yy_pos h0 (h1.trans h2); have p2 := yy_pos (h0.trans h1) h2
  rw [← tan_yy h0 h1 h2]
  set T := tan ((x' - x) / 2)
  constructor
  · rw [div_eq_iff hs.ne', hz]
    have : A / (2 * yy x * yy x') * yy x' * (1 + yy x ^ 2) * sin x = A := by
      rw [sin_yy h0 (h1.trans h2)]; field_simp
    linear_combination (-1) * e1 - this
  · rw [div_eq_iff hs'.ne', hz]
    have : A / (2 * yy x * yy x') * yy x * (1 + yy x' ^ 2) * sin x' = A := by
      rw [sin_yy (h0.trans h1) h2]; field_simp
    linear_combination e2 - this

end Frame

/-- Inequality for short steps, with error `ε`. -/
def ShortOK (V : ℝ → ℝ → ℝ) (k Y₀ Y ε δ : ℝ) : Prop :=
  ∀ a b z τ τ' wa wb, 0 < b → b < a → Y₀ ≤ a → a ≤ Y → (a - b) / (1 + a * b) ≤ δ → |τ| ≤ 1 → |τ'| ≤ 1 →
    wa = τ * ((a - b) / (1 + a * b)) + z * b * (1 + a ^ 2) →
    wb = τ' * ((a - b) / (1 + a * b)) + z * a * (1 + b ^ 2) → Dom a wa → Dom b wb →
    cst k a b z ≤ V a wa - V b wb + ε * (a - b)

/-- Inequality for a gap of sign `σ`, between two potentials. -/
def GapOK (V V' : ℝ → ℝ → ℝ) (k a b σ s : ℝ) : Prop :=
  ∀ z wa wb, wa = σ * ((a - b) / (1 + a * b)) + z * b * (1 + a ^ 2) →
    wb = σ * ((a - b) / (1 + a * b)) + z * a * (1 + b ^ 2) → Dom a wa → Dom b wb →
    cst k a b z + s ≤ V a wa - V' b wb

namespace Frame
variable {K : Set Plane} {o : Plane} {a g : ℝ} {mm : ℝ → Plane} (F : Frame K o a g mm)
include F

theorem gap_step {V V' : ℝ → ℝ → ℝ} {k x x' σ s : ℝ} (h0 : 0 < x) (h2 : x' < π)
    (G : IsGap K (a + x) (a + x') σ) (hU : Unit1 K (a + x)) (hU' : Unit1 K (a + x'))
    (hV : GapOK V V' k (yy x) (yy x') σ s) :
    cost K o (a + x) (a + x') + s ≤ pot K o a mm V k x - pot K o a mm V' k x' := by
  have h1 : x < x' := by linarith [G.1]
  have m1 := F.mid _ hU; have m2 := F.mid _ hU'
  obtain ⟨e1, e2⟩ := step_gap h0 h2 G hU hU' m1 m2
  rw [← m1.dd_eq, ← m2.dd_eq] at e1 e2
  obtain ⟨s1, s2⟩ := state h0 h1 h2 rfl e1 e2
  have h := hV _ _ _ s1 s2 (F.dom h0 (h1.trans h2) hU) (F.dom (h0.trans h1) h2 hU')
  rw [cost_eq k h0 h1 h2, pot, pot]
  simp only [ww] at h ⊢
  linarith

theorem short_step {V : ℝ → ℝ → ℝ} {k x x' Y₀ Y ε δ : ℝ} (h0 : 0 < x) (h1 : x < x') (h2 : x' < π)
    (hU : Unit1 K (a + x)) (hU' : Unit1 K (a + x')) (hV : ShortOK V k Y₀ Y ε δ) (hY₀ : Y₀ ≤ yy x) (hY : yy x ≤ Y)
    (hδ : tan ((x' - x) / 2) ≤ δ) :
    cost K o (a + x) (a + x') ≤
      pot K o a mm V k x - pot K o a mm V k x' + ε * (yy x - yy x') := by
  have m1 := F.mid _ hU; have m2 := F.mid _ hU'
  obtain ⟨τ, τ', t1, t2, e1, e2⟩ := step_exists F.red.comp h0 h1 h2 m1 m2
  rw [← m1.dd_eq, ← m2.dd_eq] at e1 e2
  obtain ⟨s1, s2⟩ := state h0 h1 h2 rfl e1 e2
  have h := hV _ _ _ _ _ _ _ (yy_pos (h0.trans h1) h2) (yy_lt h0 h1 h2) hY₀ hY
    (by rwa [← tan_yy h0 h1 h2]) t1 t2 s1 s2 (F.dom h0 (h1.trans h2) hU) (F.dom (h0.trans h1) h2 hU')
  rw [cost_eq k h0 h1 h2, pot, pot]
  simp only [ww] at h ⊢
  linarith

/-- The contribution of a partition is bounded by the drop of the potential. -/
theorem seg {V : ℝ → ℝ → ℝ} {k Y₀ Y ε δ δ' : ℝ} (hV : ShortOK V k Y₀ Y ε δ) (hε : 0 ≤ ε)
    (hδ : ∀ r, 0 < r → r ≤ δ' → r < π → tan (r / 2) ≤ δ) {x₀ x₁ : ℝ} (h0 : 0 < x₀) (hY : yy x₀ ≤ Y)
    (hY₀ : ∀ x, x₀ ≤ x → x ≤ x₁ → x < π → Y₀ ≤ yy x)
    (hG : ∀ x x' σ, x₀ ≤ x → x' ≤ x₁ → IsGap K (a + x) (a + x') σ →
      GapOK V V k (yy x) (yy x') σ 0) {t c : ℝ}
    (P : Path K o δ' (a + x₀) t c) : ∀ x, t = a + x → x ≤ x₁ → x < π →
      c ≤ pot K o a mm V k x₀ - pot K o a mm V k x + ε * (yy x₀ - yy x) := by
  induction P with
  | refl => intro x hx _ _; obtain rfl : x₀ = x := by linarith
            simp
  | @step t r c P S ih =>
    intro x' hx' hx1 hxπ
    subst hx'
    obtain ⟨s1, s2, s3, s4, s5⟩ := S
    obtain ⟨x, rfl⟩ : ∃ x, t = a + x := ⟨t - a, by ring⟩
    have l1 : x₀ ≤ x := by linarith [P.le]
    have l2 : x < x' := by linarith
    have ih := ih x rfl (by linarith) (by linarith)
    have hx0 : 0 < x := by linarith
    have hyx : yy x ≤ yy x₀ := by
      rcases l1.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (yy_lt h0 h (by linarith)).le
    have hyx' := yy_lt hx0 l2 hxπ
    rcases s5 with s5 | ⟨σ, G⟩
    · have := F.short_step hx0 l2 hxπ s2 s3 hV (hY₀ x l1 (by linarith) (by linarith)) (hyx.trans hY)
        (hδ _ (by linarith) (by linarith) (by linarith))
      linarith
    · have := F.gap_step hx0 hxπ G s2 s3 (hG x x' σ l1 hx1 G)
      nlinarith

/-- The last interval. -/
theorem last {V : ℝ → ℝ → ℝ} {k ε δ δ' : ℝ} (hk : 0 ≤ k)
    (hV : ∀ y w, 0 < y → y ≤ δ → |w| ≤ y → (2 + 2 * k) * y ≤ V y w + ε)
    (hδ : ∀ r, 0 < r → r ≤ δ' → r < π → tan (r / 2) ≤ δ) {x : ℝ} (h0 : 0 < x) (hε : 0 ≤ ε)
    (hG : ∀ σ, IsGap K (a + x) (a + π) σ → (2 - 2 * k * σ) * yy x ≤ V (yy x) (σ * yy x))
    (S : Step K δ' (a + x) (a + π)) :
    cost K o (a + x) (a + π) ≤ pot K o a mm V k x - 2 * k * tan (g / 2) + ε := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := S
  have hxπ : x < π := by linarith
  have hs := sin_pos' h0 hxπ
  have hsπ := sin_pos' (x := π - x) (by linarith) (by linarith)
  have p := yy_pos h0 hxπ
  have hT : tan ((π - x) / 2) = yy x := by
    rw [show (π - x) / 2 = π / 2 - x / 2 by ring, tan_pi_div_two_sub, yy, tan_eq_sin_div_cos, inv_div]
  have hd : dd K o (a + π) = 0 := by
    have h := supp_opp F.ua o; have h' := F.da
    unfold dd at *; rw [h]; linarith
  have m1 := F.mid _ s2; have m2 := (F.mid _ F.ua).pi
  have e0 : ⟪mm a, u (a + x)⟫ = -tan (g / 2) * sin x := by
    rw [inner_rot (mm a) a (a + x), F.xa, F.xb, show a + x - a = x by ring]; ring
  have hc : cost K o (a + x) (a + π) = 2 * yy x + cos x / sin x * dd K o (a + x) ^ 2 := by
    rw [cost, hd, loss, show a + π - (a + x) = π - x by ring, hT, cos_pi_sub, sin_pi_sub]; ring
  have h1c : 1 + cos x = yy x * sin x := by
    rw [sin_yy h0 hxπ, cos_yy h0 hxπ]; field_simp; ring
  rw [hc, pot]
  rcases s5 with s5 | ⟨σ, G⟩
  · have h1 := m2.abs_le F.red.comp m1
    rw [show a + π - (a + x) = π - x by ring, cos_pi_sub, sub_neg_eq_add, h1c, inner_sub_left, e0,
      ← m1.dd_eq, abs_le] at h1
    have h2 : dd K o (a + x) / sin x ≤ -tan (g / 2) + yy x := by
      rw [div_le_iff₀ hs]; linarith [h1.1]
    have h3 := hV (yy x) (ww a mm x) p (by rw [← hT]; exact hδ _ (by linarith) (by linarith) (by linarith))
      (F.dom h0 hxπ s2).1
    nlinarith
  · obtain ⟨h1, h2⟩ := G.mid s2 s3 m1 m2
    rw [show a + π - (a + x) = π - x by ring, cos_pi_sub, sub_neg_eq_add, h1c] at h1 h2
    rw [inner_sub_left, e0, ← m1.dd_eq] at h2
    rw [inner_sub_left, u_pi, inner_neg_right, inner_neg_right, F.xa] at h1
    have h3 : dd K o (a + x) / sin x = -tan (g / 2) - σ * yy x := by
      rw [div_eq_iff hs.ne']; linarith
    have h4 : ww a mm x = σ * yy x := by
      rw [ww, div_eq_iff hs.ne']; linarith
    have h5 := hG σ G
    rw [h3, h4]; linarith

theorem first (k : ℝ) (V : ℝ → ℝ → ℝ) :
    cost K o a (a + g) = 2 * tan (g / 2) ∧ pot K o a mm V k g = V (yy g) (1 / yy g) := by
  constructor
  · rw [cost, F.da, F.dg, loss]; simp
  · rw [pot, F.dg, F.start]; simp

end Frame
end ReducedBody
