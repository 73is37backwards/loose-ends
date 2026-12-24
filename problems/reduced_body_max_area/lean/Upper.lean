module

public import problems.reduced_body_max_area.lean.Select
public import problems.reduced_body_max_area.lean.CertNear
public import problems.reduced_body_max_area.lean.Cert32
public import problems.reduced_body_max_area.lean.Cert38
public import problems.reduced_body_max_area.lean.Cert44
public import problems.reduced_body_max_area.lean.Cert48
public import problems.reduced_body_max_area.lean.Cert50
public import problems.reduced_body_max_area.lean.Cert52
public import problems.reduced_body_max_area.lean.Cert54
public import problems.reduced_body_max_area.lean.Cert56
public import problems.reduced_body_max_area.lean.Cert58
public import problems.reduced_body_max_area.lean.Cert59
public import problems.reduced_body_max_area.lean.Cert60
public import problems.reduced_body_max_area.lean.Cert62
public import problems.reduced_body_max_area.lean.Cert64
public import problems.reduced_body_max_area.lean.Cert66
public import problems.reduced_body_max_area.lean.Cert68
public import problems.reduced_body_max_area.lean.Cert69
public import problems.reduced_body_max_area.lean.Cert70
public import problems.reduced_body_max_area.lean.Cert71
public import problems.reduced_body_max_area.lean.Cert72
public import problems.reduced_body_max_area.lean.Cert73
public import problems.reduced_body_max_area.lean.Cert74
public import problems.reduced_body_max_area.lean.Cert76
public import problems.reduced_body_max_area.lean.Cert78
public import problems.reduced_body_max_area.lean.Cert80
public import problems.reduced_body_max_area.lean.Cert86
public import problems.reduced_body_max_area.lean.Cert92
public import problems.reduced_body_max_area.lean.Cert98

@[expose] public section

/-! The upper bound for the area of a reduced body of thickness one. -/

open Real Set MeasureTheory
open scoped ENNReal

namespace ReducedBody
open Pack

theorem noX (K : Set Plane) (a g : ℝ) : ∀ x x' (σ : Int), g ≤ x → x' ≤ π →
    IsGap K (a + x) (a + x') σ → ∀ G ∈ (fun _ => [] : Int → List (List E)) σ, ∃ q ∈ G, ∀ ζ,
      q.ev (yy x) (yy x') ζ < 0 := by
  intro x x' σ _ _ _ G hG; simp at hG

/-- The case in which the largest gap is not small. -/
theorem Red.large {K : Set Plane} (H : Red K) (hint : (interior K).Nonempty) {a g : ℝ}
    (hg0 : 0 < g) (hgπ : g < π) (hUa : Unit1 K a) (hUg : Unit1 K (a + g)) (G : IsGap K a (a + g) 1)
    (hg : ∀ s t σ, IsGap K s t σ → t - s ≤ g) (hT : yy g ≤ 102 / 32) :
    volume K < ENNReal.ofReal ((π + √3) / 6) := by
  obtain ⟨o, mm, F⟩ := H.frame hg0 hgπ hUa hUg G
  have hy := yy_pos hg0 hgπ
  have h1 : 32 / 32 ≤ yy g := by
    have h := (F.dom hg0 hgπ hUg).1
    rw [F.start, abs_of_pos (by positivity), div_le_iff₀ hy] at h
    nlinarith
  have hg' : ∀ x x' σ, g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ → x' - x ≤ g :=
    fun x x' σ _ _ G => by linarith [hg _ _ _ G]
  have far : volume K ≤ ENNReal.ofReal (1 / 4 * (3249 / 1000 + 1 / 100000)) →
      volume K < ENNReal.ofReal ((π + √3) / 6) := fun h =>
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 limit_val)
  rcases le_or_gt (yy g) (38 / 32) with h2 | h2
  · exact far (Cert32.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (44 / 32) with h2 | h2
  · exact far (Cert38.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (48 / 32) with h2 | h2
  · exact far (Cert44.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (50 / 32) with h2 | h2
  · exact far (Cert48.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (52 / 32) with h2 | h2
  · exact far (Cert50.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (54 / 32) with h2 | h2
  · by_cases hN : Near2 K a g (1 : Int)
    · exact CertNear.cert.near2 H hint hg0 hgπ hUa hUg G hg (by linarith) (by linarith)
        (by push_cast; linarith) hN
    · exact far (Cert52.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
        (nearX_of hN) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (56 / 32) with h2 | h2
  · by_cases hN : Near2 K a g (2 : Int)
    · exact CertNear.cert.near2 H hint hg0 hgπ hUa hUg G hg (by linarith) (by linarith)
        (by push_cast; linarith) hN
    · exact far (Cert54.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
        (nearX_of hN) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (58 / 32) with h2 | h2
  · by_cases hN : Near2 K a g (2 : Int)
    · exact CertNear.cert.near2 H hint hg0 hgπ hUa hUg G hg (by linarith) (by linarith)
        (by push_cast; linarith) hN
    · exact far (Cert56.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
        (nearX_of hN) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (59 / 32) with h2 | h2
  · exact far (Cert58.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (60 / 32) with h2 | h2
  · exact far (Cert59.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (62 / 32) with h2 | h2
  · exact far (Cert60.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (64 / 32) with h2 | h2
  · exact far (Cert62.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (66 / 32) with h2 | h2
  · exact far (Cert64.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (68 / 32) with h2 | h2
  · exact far (Cert66.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (69 / 32) with h2 | h2
  · exact far (Cert68.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (70 / 32) with h2 | h2
  · exact far (Cert69.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (71 / 32) with h2 | h2
  · exact far (Cert70.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (72 / 32) with h2 | h2
  · exact far (Cert71.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (73 / 32) with h2 | h2
  · exact far (Cert72.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (74 / 32) with h2 | h2
  · exact far (Cert73.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (76 / 32) with h2 | h2
  · exact far (Cert74.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (78 / 32) with h2 | h2
  · exact far (Cert76.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (80 / 32) with h2 | h2
  · exact far (Cert78.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (86 / 32) with h2 | h2
  · exact far (Cert80.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (92 / 32) with h2 | h2
  · exact far (Cert86.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  rcases le_or_gt (yy g) (98 / 32) with h2 | h2
  · exact far (Cert92.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
      (noX K a g) (by norm_num))
  replace h1 := h2.le
  clear h2
  exact far (Cert98.cert.bound F hint (by push_cast; linarith) (by push_cast; linarith) hg'
    (noX K a g) (by norm_num))

/-- **Upper bound.** -/
theorem Red.area_lt {K : Set Plane} (H : Red K) (hint : (interior K).Nonempty)
    (hU : ∃ a, Unit1 K a) : volume K < ENNReal.ofReal ((π + √3) / 6) := by
  have hp := pi_pos
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := H.max_gap hU
  have small : t - s < π → tan ((t - s) / 2) ≤ 32 / 102 →
      volume K < ENNReal.ofReal ((π + √3) / 6) := fun hπ hT => by
    refine (H.small hint h3 hπ h6 hT).trans_lt ?_
    refine ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    linarith [limit_val]
  rcases h1.eq_or_lt with rfl | h1
  · exact small (by linarith) (by rw [sub_self, zero_div, tan_zero]; norm_num)
  have hs := H.isGap h1 h2 h3 h4 h5
  have hπ : t < s + π := by rcases hs with G | G <;> exact G.2.1
  have hg0 : 0 < t - s := by linarith
  have hgπ : t - s < π := by linarith
  have hy := yy_pos hg0 hgπ
  rcases le_or_gt (yy (t - s)) (102 / 32) with hT | hT
  · obtain ⟨a, G⟩ : ∃ a, IsGap K a (a + (t - s)) 1 := by
      rcases hs with G | G
      · exact ⟨s, by rwa [show s + (t - s) = t by ring]⟩
      · refine ⟨s + π, ?_⟩
        have := G.pi
        rwa [neg_neg, show t + π = s + π + (t - s) by ring] at this
    exact H.large hint hg0 hgπ G.left G.right G h6 hT
  · refine small hgπ ?_
    rw [tan_half_yy, div_le_iff₀ hy]; linarith

end ReducedBody
