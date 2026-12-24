module

public import problems.reduced_body_max_area.lean.Short

@[expose] public section

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

theorem tan_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ r, 0 < r → r ≤ δ' → r < π → tan (r / 2) ≤ δ := by
  have hc : ContinuousAt (fun r : ℝ => tan (r / 2)) 0 := by
    apply ContinuousAt.comp (g := tan) (f := fun r : ℝ => r / 2)
    · rw [zero_div]; exact continuousAt_tan.mpr (by simp)
    · fun_prop
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp hc δ hδ
  refine ⟨η / 2, by positivity, fun r h0 h1 _ => ?_⟩
  have := h (x := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)
  rw [Real.dist_eq, zero_div, tan_zero, sub_zero, abs_lt] at this
  exact this.2.le

theorem C1.cont {V Vy Vw : ℝ → ℝ → ℝ} (h : C1 V Vy Vw) : Continuous fun p : ℝ × ℝ => V p.1 p.2 :=
  continuous_iff_continuousAt.mpr fun p => (h.deriv p).continuousAt

theorem last_small {V Vy Vw : ℝ → ℝ → ℝ} (h : C1 V Vy Vw) (h0 : V 0 0 = 0) {k ε : ℝ} (hk : 0 ≤ k)
    (hε : 0 < ε) : ∃ δ > 0, ∀ y w, 0 < y → y ≤ δ → |w| ≤ y → (2 + 2 * k) * y ≤ V y w + ε := by
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.mp (h.cont.continuousAt (x := (0, 0))) (ε / 2)
    (by positivity)
  refine ⟨min (η / 2) (ε / (2 * (2 + 2 * k))), by positivity, fun y w hy hyδ hw => ?_⟩
  have h2 := hyδ.trans (min_le_left _ _)
  have h3 := hyδ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := h1 (x := (y, w)) (by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_pos hy]
    constructor <;> linarith)
  simp only [h0, Real.dist_eq, sub_zero] at h4
  have := (abs_lt.mp h4).1; linarith

/-- A potential which controls all partitions of the last part of the half turn. -/
structure Pot (K : Set Plane) (a g x₀ x₁ k Y₀ Y : ℝ) (V Vy Vw : ℝ → ℝ → ℝ) : Prop where
  c1 : C1 V Vy Vw
  hjb : HJB Vy Vw k Y₀ Y
  gap : ∀ x x' σ, x₀ ≤ x → x' ≤ x₁ → x' < π → IsGap K (a + x) (a + x') σ →
    GapOK V V k (yy x) (yy x') σ 0

/-- Condition for a gap at the end. -/
def EndOK (K : Set Plane) (a x₀ k : ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ x σ, x₀ ≤ x → IsGap K (a + x) (a + π) σ → (2 - 2 * k * σ) * yy x ≤ V (yy x) (σ * yy x)

namespace Frame
variable {K : Set Plane} {o : Plane} {a g : ℝ} {mm : ℝ → Plane} (F : Frame K o a g mm)
include F

theorem tail {V Vy Vw : ℝ → ℝ → ℝ} {x₀ k Y : ℝ} (hk : 0 ≤ k) (h0 : 0 < x₀) (hπ : x₀ < π)
    (hY : yy x₀ ≤ Y) (P : Pot K a g x₀ π k 0 Y V Vy Vw) (E : EndOK K a x₀ k V) (hV0 : V 0 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ' > 0, ∀ c, Path K o δ' (a + x₀) (a + π) c →
      c ≤ pot K o a mm V k x₀ - 2 * k * tan (g / 2) + ε := by
  have hY0 : 0 < Y := (yy_pos h0 hπ).trans_le hY
  obtain ⟨δ, hδ, h1⟩ := short_ok P.c1 hk hY0.le P.hjb (ε := ε / (2 * Y)) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := last_small P.c1 hV0 hk (ε := ε / 2) (by positivity)
  obtain ⟨δ', hδ', h3⟩ := tan_small (lt_min hδ hδ₂)
  refine ⟨δ', hδ', fun c hc => ?_⟩
  generalize ht' : a + π = t' at hc
  cases hc with
  | refl => linarith
  | @step t _ c hc S =>
    subst ht'
    obtain ⟨x, rfl⟩ : ∃ x, t = a + x := ⟨t - a, by ring⟩
    have l1 : x₀ ≤ x := by linarith [hc.le]
    have l2 : x < π := by linarith [S.1]
    have e1 := F.seg h1 (by positivity) (fun r a1 a2 a3 => (h3 r a1 a2 a3).trans (min_le_left _ _))
      h0 hY (x₁ := x) (fun y a1 _ a3 => (yy_pos (h0.trans_le a1) a3).le) (fun y y' σ a1 a2 a3 => P.gap y y' σ a1 (by linarith) (by linarith) a3) hc x rfl
      le_rfl l2
    have e2 := F.last hk h2 (fun r a1 a2 a3 => (h3 r a1 a2 a3).trans (min_le_right _ _))
      (h0.trans_le l1) (by positivity) (fun σ G => E x σ l1 G) S
    have e3 := yy_pos (h0.trans_le l1) l2
    have e4 : ε / (2 * Y) * (yy x₀ - yy x) ≤ ε / 2 := by
      calc _ ≤ ε / (2 * Y) * Y := by gcongr; linarith
        _ = _ := by field_simp
    linarith

/-- Area bound from one potential. -/
theorem one {V Vy Vw : ℝ → ℝ → ℝ} {k Y : ℝ} (hk : 0 ≤ k) (hY : yy g ≤ Y)
    (P : Pot K a g g π k 0 Y V Vy Vw) (E : EndOK K a g k V) (hV0 : V 0 0 = 0)
    (hint : (interior K).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    volume K ≤ ENNReal.ofReal (1 / 4 * (2 * (1 - k) * tan (g / 2) + V (yy g) (1 / yy g) + ε)) := by
  obtain ⟨δ, hδ, h⟩ := F.tail hk F.g_pos F.g_lt hY P E hV0 hε
  obtain ⟨c, hc⟩ := F.red.exists_path' o hδ F.ug F.ua.pi (by linarith [F.g_lt]) (by linarith [F.g_pos])
  have S : Step K δ a (a + g) :=
    ⟨by linarith [F.g_pos], F.ua, F.ug, by linarith [F.g_lt], Or.inr ⟨_, F.gap⟩⟩
  refine ((Path.refl.step S).trans hc).area F.red.comp F.red.conv hint F.mem |>.trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 := h c hc
  rw [(F.first k V).2] at h1
  rw [(F.first k V).1]; linarith

/-- Area bound from two potentials and a gap between them. -/
theorem two {V Vy Vw V' Vy' Vw' : ℝ → ℝ → ℝ} {k Y₀ Y Y' α β σ s : ℝ} (hk : 0 ≤ k) (hY : yy g ≤ Y)
    (hY' : yy β ≤ Y') (hα : g ≤ α) (hβ : β < π) (G : IsGap K (a + α) (a + β) σ)
    (hUα : Unit1 K (a + α)) (hUβ : Unit1 K (a + β))
    (P : Pot K a g g α k Y₀ Y V Vy Vw) (hY₀ : Y₀ ≤ yy α) (hG : GapOK V V' k (yy α) (yy β) σ s)
    (P' : Pot K a g β π k 0 Y' V' Vy' Vw') (E : EndOK K a β k V') (hV0 : V' 0 0 = 0)
    (hint : (interior K).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    volume K ≤ ENNReal.ofReal (1 / 4 * (2 * (1 - k) * tan (g / 2) + V (yy g) (1 / yy g) - s + ε)) := by
  have hαβ : α < β := by linarith [G.1]
  have hα0 : 0 < α := F.g_pos.trans_le hα
  have hY0 : 0 < Y := (yy_pos F.g_pos F.g_lt).trans_le hY
  obtain ⟨δ₁, hδ₁, h⟩ := F.tail hk (hα0.trans hαβ) hβ hY' P' E hV0 (ε := ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := short_ok P.c1 hk hY0.le P.hjb (ε := ε / (2 * Y)) (by positivity)
  obtain ⟨δ₃, hδ₃, h3⟩ := tan_small hδ₂
  have mono : ∀ {δ δ' s t c : ℝ}, δ ≤ δ' → Path K o δ s t c → Path K o δ' s t c := by
    intro δ δ' s t c hd hp
    induction hp with
    | refl => exact .refl
    | step _ S ih => exact ih.step ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1,
        S.2.2.2.2.imp (fun h => by linarith) id⟩
  have hδ : 0 < min δ₁ δ₃ := lt_min hδ₁ hδ₃
  obtain ⟨c, hc⟩ := F.red.exists_path' o hδ hUβ F.ua.pi (by linarith) (by linarith)
  obtain ⟨c', hc'⟩ := F.red.exists_path' o hδ F.ug hUα (by linarith) (by linarith [F.g_pos])
  have S : Step K (min δ₁ δ₃) a (a + g) :=
    ⟨by linarith [F.g_pos], F.ua, F.ug, by linarith [F.g_lt], Or.inr ⟨_, F.gap⟩⟩
  have S' : Step K (min δ₁ δ₃) (a + α) (a + β) :=
    ⟨by linarith, hUα, hUβ, by linarith, Or.inr ⟨_, G⟩⟩
  refine ((((Path.refl.step S).trans hc').step S').trans hc).area F.red.comp F.red.conv hint F.mem
    |>.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := h c (mono (min_le_left _ _) hc)
  have h4 := F.seg h2 (by positivity) h3 F.g_pos hY (x₁ := α)
    (fun y a1 a2 a3 => hY₀.trans (by
      rcases a2.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (yy_lt (F.g_pos.trans_le a1) h (by linarith)).le))
    (fun y y' σ a1 a2 a3 => P.gap y y' σ a1 a2 (by linarith) a3) (mono (min_le_right _ _) hc') α rfl
    le_rfl (by linarith)
  have h5 := F.gap_step hα0 hβ G hUα hUβ hG
  have e3 := yy_pos hα0 (by linarith)
  have e4 : ε / (2 * Y) * (yy g - yy α) ≤ ε / 2 := by
    calc _ ≤ ε / (2 * Y) * Y := by gcongr; linarith
      _ = _ := by field_simp
  rw [(F.first k V).2] at h4
  rw [(F.first k V).1]; linarith

end Frame
end ReducedBody
