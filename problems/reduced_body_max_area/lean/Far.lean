module

public import problems.reduced_body_max_area.lean.Tiles
public import problems.reduced_body_max_area.lean.PolyPot
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Area bound from a polynomial potential whose inequalities have been checked. -/

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody
open Pack

/-- Polynomials which are nonpositive for every gap; `32 / l` bounds the tangent of half its length. -/
def cons (σ l : Int) : List E :=
  let m : E → E := fun x => .mul (.c (-1)) x
  let A := AE σ; let B := BE σ
  [.add A (m (.mul .a sE)), .add B (m (.mul .b sE)), .add (.mul .a A) (m sE), .add (.mul .b B) (m sE),
   .add (m A) (m (.mul .a sE)), .add (m B) (m (.mul .b sE)), .add (.mul .a (m A)) (m sE),
   .add (.mul .b (m B)) (m sE), .add (.mul (.c l) eE) (.mul (.c (-32)) sE), m eE]

def gapES (v : VP) (σ l : Int) (X : List (List E)) : ES :=
  [(v.gapE σ, 0)] :: ((cons σ l).map fun q => [(q, 1)]) ++ X.map fun g => g.map fun q => (q, 0)

def hjbES (v : VP) (r : Int) : ES :=
  [[(v.hjbE r, 0)], [(.add (.mul .z (.mul .a .a)) (.c (-1)), 1)],
   [(.add (.mul (.mul (.c (-1)) .z) (.mul .a .a)) (.c (-1)), 1)]]

/-- `y ^ 3 (3249 / 1000 - 2 (1 - k) / y - V y (1 / y))`, up to a factor. -/
def startE (v : VP) : E :=
  .add (.mul (.c (3249 * Q)) (.mul .a (.mul .a .a)))
    (.mul (.c (-1000)) (.add (.add (.mul (.c (2 * (Q - v.k))) (.mul .a .a)) (hor .a v.q3))
      (.mul .a (.add (hor .a v.q2) (.mul .a (.add (hor .a v.q1) (.mul .a (hor .a v.q0))))))))

/-- Second gaps treated separately: they start or end near the first one and are almost as long. -/
def nearX (n : Int) (σ : Int) : List (List E) :=
  let d : E := .add (.mul (.c 2) eE) (.mul (.c (-1)) sE)
  if σ = 1 then [[.add (.mul (.c 16) .a) (.c (-23)), d]] else [[.add (.c n) (.mul (.c (-32)) .b), d]]

/-- A potential for largest gaps with `l ≤ 32 cot (g / 2) ≤ h`; `X` describes excluded gaps. -/
structure FarCert (v : VP) (l h : ℕ) (X : Int → List (List E)) : Prop where
  hl : 32 ≤ l
  k0 : 0 ≤ v.k
  v0 : v.q0.getD 0 0 = 0
  gap : ∀ σ : Int, σ = 1 ∨ σ = -1 → ∀ a b ζ : ℝ, 0 ≤ b → b ≤ a → a ≤ h / 32 → |ζ| ≤ 1 →
    (∀ q ∈ cons σ l, q.ev a b ζ ≤ 0) → (∀ g ∈ X σ, ∃ q ∈ g, q.ev a b ζ < 0) →
    0 ≤ (v.gapE σ).ev a b ζ
  hjb : ∀ r : Int, r = 2 ∨ r = -2 → ∀ y ζ : ℝ, 0 ≤ y → y ≤ h / 32 → |ζ| ≤ 1 →
    |ζ| * y ^ 2 ≤ 1 → 0 ≤ (v.hjbE r).ev y 0 ζ
  start : ∀ y : ℝ, (l : ℝ) / 32 ≤ y → y ≤ h / 32 → 0 ≤ (startE v).ev y 0 0

theorem gap_of {v : VP} {σ : Int} {l h n s : ℕ} {X : List (List E)} {L : Lay} {ts : List (List T)}
    {tl : List Tile} (hr : reps ts (gapES v σ l X) = true) (hu : Upto L ts tl s)
    (hs : (units tl).length ≤ s) (hc : cover2 tl n = true) (hn : 0 < n) (hh : h ≤ 8 * n) :
    ∀ a b ζ : ℝ, 0 ≤ b → b ≤ a → a ≤ h / 32 → |ζ| ≤ 1 →
    (∀ q ∈ cons σ l, q.ev a b ζ ≤ 0) → (∀ g ∈ X, ∃ q ∈ g, q.ev a b ζ < 0) →
    0 ≤ (v.gapE σ).ev a b ζ := by
  intro a b ζ hb hba ha hζ h1 h2
  have hζ := abs_le.1 hζ
  have hh' : (h : ℝ) ≤ 8 * n := by exact_mod_cast hh
  obtain ⟨e, he, h3⟩ := reps_sound _ _ hr a b ζ
    (cover2_pos hu hs hc hn hb hba (by linarith) (by linarith) (by linarith))
  simp only [gapES, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
  rcases he with rfl | ⟨q, hq, rfl⟩ | ⟨g, hg, rfl⟩
  · exact (h3 _ (List.mem_singleton.2 rfl)).1
  · exact absurd ((h3 _ (List.mem_singleton.2 rfl)).2 rfl) (not_lt.2 (h1 q hq))
  · obtain ⟨q, hq, h4⟩ := h2 g hg
    exact absurd (h3 (q, 0) (List.mem_map.2 ⟨q, hq, rfl⟩)).1 (not_le.2 h4)

theorem hjb_of {v : VP} {r : Int} {h n s : ℕ} {L : Lay} {ts : List (List T)}
    {tl : List Tile} (hr : reps ts (hjbES v r) = true) (hu : Upto L ts tl s)
    (hs : (units tl).length ≤ s) (hc : cover1 tl n = true) (hn : 0 < n) (hh : h ≤ 8 * n) :
    ∀ y ζ : ℝ, 0 ≤ y → y ≤ h / 32 → |ζ| ≤ 1 → |ζ| * y ^ 2 ≤ 1 → 0 ≤ (v.hjbE r).ev y 0 ζ := by
  intro y ζ h0 h1 hζ h2
  have hz := abs_le.1 hζ
  have hh' : (h : ℝ) ≤ 8 * n := by exact_mod_cast hh
  obtain ⟨e, he, h3⟩ := reps_sound _ _ hr y 0 ζ
    (cover1_pos hu hs hc hn h0 (by linarith) (by linarith) (by linarith))
  simp only [hjbES, List.mem_cons, List.not_mem_nil, or_false] at he
  have a1 : ζ * y ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right (le_abs_self ζ) (sq_nonneg y)).trans h2
  have a2 : -ζ * y ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right (neg_le_abs ζ) (sq_nonneg y)).trans h2
  rcases he with rfl | rfl | rfl
  · exact (h3 _ (List.mem_singleton.2 rfl)).1
  · have := (h3 _ (List.mem_singleton.2 rfl)).2 rfl
    simp only [E.ev] at this; push_cast at this; nlinarith
  · have := (h3 _ (List.mem_singleton.2 rfl)).2 rfl
    simp only [E.ev] at this; push_cast at this; nlinarith

theorem start_of {v : VP} {l h : ℕ} {L : Lay} {t : T} {m n : ℕ}
    (hr : reps [[t]] [[(startE v, 0)]] = true)
    (hc : test L [[t]] ⟨32 * m, l * m, n, 1, 0, 1, 1, 0, 2⟩ = true) (hn : l * m + n = h * m)
    (y : ℝ) (h0 : (l : ℝ) / 32 ≤ y) (h1 : y ≤ h / 32) : 0 ≤ (startE v).ev y 0 0 := by
  have hn' : (l : ℝ) * m + n = h * m := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨e, he, h3⟩ := reps_sound _ _ hr y 0 0 (test_sound hc (by
    unfold Box.Mem
    push_cast
    refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩ <;> nlinarith))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact (h3 _ (List.mem_singleton.2 rfl)).1

namespace VP

theorem zero (v : VP) (h : v.q0.getD 0 0 = 0) : v.V 0 0 = 0 := by
  have : ev1 v.q0 0 = 0 := by
    cases hq : v.q0 with
    | nil => rfl
    | cons c s => rw [hq] at h; simp at h; simp [ev1, h]
  simp [V, this]

end VP

theorem zeta_le {a b ζ s : ℝ} {σ : Int} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hba : b ≤ a) (hb : 0 ≤ b)
    (hs : s = 1 + a * b)
    (h : |σ * (a - b) + ζ * a * (1 + b * b)| ≤ b * s) : |ζ| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hp : 0 < a * (1 + b * b) := by positivity
  rw [abs_le]
  subst hs
  constructor
  · by_contra hn
    have : ζ * (a * (1 + b * b)) < -1 * (a * (1 + b * b)) :=
      mul_lt_mul_of_pos_right (not_le.1 hn) hp
    rcases hσ with rfl | rfl <;> push_cast at h1 <;> nlinarith
  · by_contra hn
    have : 1 * (a * (1 + b * b)) < ζ * (a * (1 + b * b)) :=
      mul_lt_mul_of_pos_right (not_le.1 hn) hp
    rcases hσ with rfl | rfl <;> push_cast at h2 <;> nlinarith

theorem cons_le {σ l : Int} {a b ζ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (h1 : |σ * (a - b) + ζ * b * (1 + a * a)| ≤ a * (1 + a * b))
    (h2 : |σ * (a - b) + ζ * b * (1 + a * a)| * a ≤ 1 + a * b)
    (h3 : |σ * (a - b) + ζ * a * (1 + b * b)| ≤ b * (1 + a * b))
    (h4 : |σ * (a - b) + ζ * a * (1 + b * b)| * b ≤ 1 + a * b)
    (h5 : (a - b) * l ≤ 32 * (1 + a * b)) : ∀ q ∈ cons σ l, q.ev a b ζ ≤ 0 := by
  generalize hA : σ * (a - b) + ζ * b * (1 + a * a) = A at *
  generalize hB : σ * (a - b) + ζ * a * (1 + b * b) = B at *
  have g1 := (le_abs_self A).trans h1; have g2 := (neg_le_abs A).trans h1
  have g3 := (le_abs_self B).trans h3; have g4 := (neg_le_abs B).trans h3
  have g5 := (mul_le_mul_of_nonneg_right (le_abs_self A) ha).trans h2
  have g6 := (mul_le_mul_of_nonneg_right (neg_le_abs A) ha).trans h2
  have g7 := (mul_le_mul_of_nonneg_right (le_abs_self B) hb).trans h4
  have g8 := (mul_le_mul_of_nonneg_right (neg_le_abs B) hb).trans h4
  have eA : (AE σ).ev a b ζ = A := by rw [← hA]; simp only [AE, eE, E.ev]; push_cast; ring
  have eB : (BE σ).ev a b ζ = B := by rw [← hB]; simp only [BE, eE, E.ev]; push_cast; ring
  simp only [cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, E.ev,
    eA, eB, eE, sE]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The polynomial inequality gives the inequality for a gap; `b = 0` is allowed. -/
theorem FarCert.gap_ok {v : VP} {l h : ℕ} {X : Int → List (List E)} (H : FarCert v l h X)
    {σ : Int} (hσ : σ = 1 ∨ σ = -1) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ h / 32)
    (hT : (a - b) / (1 + a * b) ≤ 32 / l) (hX : ∀ g ∈ X σ, ∃ q ∈ g, ∀ ζ, q.ev a b ζ < 0) :
    GapOK v.V v.V (v.k / Q) a b σ 0 := by
  intro z wa wb e1 e2 d1 d2
  have ha0 : 0 < a := hb.trans_lt hba
  have hl : (0 : ℝ) < l := by have := H.hl; exact_mod_cast (by omega : 0 < l)
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + a * b := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  rw [← hs] at e1 e2 hT
  have f1 : wa = (σ * (a - b) + (z * s) * b * (1 + a * a)) / s := by rw [e1]; field_simp
  have f2 : wb = (σ * (a - b) + (z * s) * a * (1 + b * b)) / s := by rw [e2]; field_simp
  rw [div_le_div_iff₀ hs0 hl] at hT
  obtain ⟨c1, c2⟩ := d1
  obtain ⟨c3, c4⟩ := d2
  set A := σ * (a - b) + (z * s) * b * (1 + a * a) with hA
  set B := σ * (a - b) + (z * s) * a * (1 + b * b) with hB
  rw [f1, abs_div, abs_of_pos hs0] at c1 c2
  rw [f2, abs_div, abs_of_pos hs0] at c3 c4
  rw [div_le_iff₀ hs0] at c1 c3
  rw [div_mul_eq_mul_div, div_le_iff₀ hs0, one_mul] at c2 c4
  have hζ := zeta_le hσ ha0 hba.le hb hs c3
  have key := H.gap σ hσ a b (z * s) hb hba.le ha hζ (cons_le ha0.le hb hba.le
      (by rw [← hs]; exact c1) (by rw [← hs]; exact c2) (by rw [← hs]; exact c3)
      (by rw [← hs]; exact c4) (by rw [← hs]; exact_mod_cast hT))
    (fun g hg => (hX g hg).imp fun q hq => ⟨hq.1, hq.2 _⟩)
  have e := v.gapE_ev σ (z := z * s) hs hs0.ne'
  rw [mul_div_assoc, div_self hs0.ne', mul_one, ← hA, ← hB, ← f1, ← f2] at e
  have h3 := mul_nonneg (sub_nonneg.2 hba.le) key
  rw [e] at h3
  have := nonneg_of_mul_nonneg_right h3 (by positivity)
  linarith

theorem yy_pi : yy π = 0 := by simp [yy]

theorem yy_le {x x' : ℝ} (h0 : 0 < x) (h1 : x ≤ x') (h2 : x' < π) : yy x' ≤ yy x := by
  rcases h1.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (yy_lt h0 h h2).le

/-- The tangent of half the length, also at the end. -/
theorem tan_yy' {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') (h2 : x' ≤ π) :
    (yy x - yy x') / (1 + yy x * yy x') = tan ((x' - x) / 2) := by
  rcases h2.eq_or_lt with rfl | h
  · rw [yy_pi, mul_zero, add_zero, sub_zero, div_one, show (π - x) / 2 = π / 2 - x / 2 by ring,
      tan_pi_div_two_sub, yy, tan_eq_sin_div_cos, inv_div]
  · exact (tan_yy h0 h1 h).symm

theorem tan_mono' {r g : ℝ} (h0 : 0 ≤ r) (h : r ≤ g) (hg : g < π) : tan (r / 2) ≤ tan (g / 2) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)).le

theorem yy_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π) : 0 ≤ yy x := by
  rcases h1.eq_or_lt with rfl | h
  · rw [yy_pi]
  · exact (yy_pos h0 h).le

theorem yy_lt' {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') (h2 : x' ≤ π) : yy x' < yy x := by
  rcases h2.eq_or_lt with rfl | h
  · rw [yy_pi]; exact yy_pos h0 h1
  · exact yy_lt h0 h1 h

/-- Area bound for the bodies whose largest gap is in the range of the certificate. -/
theorem FarCert.bound {v : VP} {l h : ℕ} {X : Int → List (List E)} (H : FarCert v l h X)
    {K : Set Plane} {o : Plane} {a g : ℝ} {mm : ℝ → Plane} (F : Frame K o a g mm)
    (hint : (interior K).Nonempty) (h1 : (l : ℝ) / 32 ≤ yy g) (h2 : yy g ≤ h / 32)
    (hg : ∀ x x' σ, g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ → x' - x ≤ g)
    (hX : ∀ x x' (σ : Int), g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ →
      ∀ G ∈ X σ, ∃ q ∈ G, ∀ ζ, q.ev (yy x) (yy x') ζ < 0) {ε : ℝ} (hε : 0 < ε) :
    volume K ≤ ENNReal.ofReal (1 / 4 * (3249 / 1000 + ε)) := by
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  have hl : (32 : ℝ) ≤ l := by exact_mod_cast H.hl
  have key : ∀ x x' σ, g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ →
      (σ = 1 ∨ σ = -1) ∧ GapOK v.V v.V (v.k / Q) (yy x) (yy x') σ 0 ∧ yy x - yy x' ≤
        32 / l * (1 + yy x * yy x') := by
    intro x x' σ a1 a2 G
    have a3 : x < x' := by linarith [G.1]
    have a0 : 0 < x := F.g_pos.trans_le a1
    have b1 := yy_nonneg (a0.trans a3) a2
    have b2 := yy_lt' a0 a3 a2
    have hT : (yy x - yy x') / (1 + yy x * yy x') ≤ 32 / l := by
      rw [tan_yy' a0 a3 a2]
      refine (tan_mono' (by linarith) (hg x x' σ a1 a2 G) F.g_lt).trans ?_
      rw [tan_half_yy, div_le_div_iff₀ (yy_pos F.g_pos F.g_lt) (by linarith)]
      linarith
    have b3 : yy x ≤ h / 32 := (yy_le F.g_pos a1 (by linarith)).trans h2
    have b4 : yy x - yy x' ≤ 32 / l * (1 + yy x * yy x') := by
      rwa [div_le_iff₀ (by nlinarith)] at hT
    rcases G.sq with rfl | rfl
    · have := H.gap_ok (σ := 1) (Or.inl rfl) b1 b2 b3 hT (hX x x' 1 a1 a2 (by simpa using G))
      exact ⟨Or.inl rfl, by simpa using this, b4⟩
    · have := H.gap_ok (σ := -1) (Or.inr rfl) b1 b2 b3 hT (hX x x' (-1) a1 a2 (by simpa using G))
      exact ⟨Or.inr rfl, by simpa using this, b4⟩
  have P : Pot K a g g π (v.k / Q) 0 (h / 32) v.V v.Vy v.Vw :=
    ⟨v.c1, v.HJB_of H.hjb, fun x x' σ a1 a2 _ G => (key x x' σ a1 a2 G).2.1⟩
  have EE : EndOK K a g (v.k / Q) v.V := by
    intro x σ a1 G
    obtain ⟨hσ, h3, h4⟩ := key x π σ a1 le_rfl G
    rw [yy_pi] at h3 h4
    have a0 : 0 < x := F.g_pos.trans_le a1
    have a2 : x < π := by linarith [G.1]
    have hy := yy_pos a0 a2
    have h5 : yy x ≤ 1 := by
      have : (32 : ℝ) / l ≤ 1 := (div_le_one (by linarith)).2 hl
      linarith
    have h6 := h3 (-σ) (σ * yy x) 0 (by ring) (by ring)
      (by rcases hσ with rfl | rfl <;> simp only [Dom, abs_mul, abs_neg, abs_one, one_mul,
            abs_of_pos hy] <;> exact ⟨le_rfl, by nlinarith⟩)
      (by simp [Dom])
    rw [v.zero H.v0] at h6
    unfold cst at h6
    simp only [mul_zero, add_zero, sub_zero, div_one, mul_one, zero_mul] at h6
    linarith
  have hk : (0 : ℝ) ≤ v.k / Q := div_nonneg (by exact_mod_cast H.k0) hQ.le
  refine (F.one hk h2 P EE (v.zero H.v0) hint hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hy := yy_pos F.g_pos F.g_lt
  have h3 := H.start _ h1 h2
  rw [tan_half_yy]
  generalize yy g = y at *
  have h4 : (startE v).ev y 0 0 = 1000 * Q * y ^ 3 *
      (3249 / 1000 - (2 * (1 - v.k / Q) * (1 / y) + v.V y (1 / y))) := by
    simp only [startE, E.ev, hor_ev, VP.V]
    push_cast
    field_simp
    ring
  rw [h4] at h3
  have := nonneg_of_mul_nonneg_right h3 (by positivity)
  linarith

end ReducedBody
