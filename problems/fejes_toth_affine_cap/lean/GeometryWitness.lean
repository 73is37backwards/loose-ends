module

public import problems.fejes_toth_affine_cap.lean.GeometryDefs
public import problems.fejes_toth_affine_cap.lean.Height

@[expose] public section

noncomputable section

open Set Metric

namespace FejesCap

theorem heightProfile_continuous (H : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (heightProfile H s) := by
  unfold heightProfile
  apply Continuous.div
  · fun_prop
  · unfold radicand
    fun_prop
  · intro r
    exact (add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg _)).ne'

theorem radialBody_convex {H : ℝ} {f : ℝ → ℝ} (hf : RadialHeight H f) :
    Convex ℝ (radialBody f) := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp₁,hp₂,hp₃⟩
  rcases hq with ⟨hq₁,hq₂,hq₃⟩
  have hpR : ‖p.1‖ ∈ Icc (0:ℝ) 1 := ⟨norm_nonneg _,hp₁⟩
  have hqR : ‖q.1‖ ∈ Icc (0:ℝ) 1 := ⟨norm_nonneg _,hq₁⟩
  have hnorm : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb]
  have hR : a * ‖p.1‖ + b * ‖q.1‖ ∈ Icc (0:ℝ) 1 :=
    (convex_Icc (0:ℝ) 1) hpR hqR ha hb hab
  have hN : ‖a • p.1 + b • q.1‖ ∈ Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _, hnorm.trans hR.2⟩
  change ‖a • p.1 + b • q.1‖ ≤ 1 ∧ 0 ≤ a * p.2 + b * q.2 ∧
    a * p.2 + b * q.2 ≤ f ‖a • p.1 + b • q.1‖
  refine ⟨hN.2, add_nonneg (mul_nonneg ha hp₂) (mul_nonneg hb hq₂), ?_⟩
  calc
    _ ≤ a * f ‖p.1‖ + b * f ‖q.1‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hp₃ ha) (mul_le_mul_of_nonneg_left hq₃ hb)
    _ ≤ f (a * ‖p.1‖ + b * ‖q.1‖) := hf.concave.2 hpR hqR ha hb hab
    _ ≤ _ := hf.antitone hN hR hnorm

theorem radialBody_closed {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed (radialBody f) := by
  have hc : Continuous (fun p : Space ↦ ‖p.1‖) := continuous_fst.norm
  exact (isClosed_le hc continuous_const).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hf.comp hc)))

theorem radialBody_compact {H : ℝ} {f : ℝ → ℝ} (hH : 0 ≤ H)
    (hf : RadialHeight H f) (hfc : Continuous f) : IsCompact (radialBody f) := by
  apply (isCompact_closedBall (0:Space) (max 1 H)).of_isClosed_subset (radialBody_closed hfc)
  intro p hp
  rcases hp with ⟨h₁,h₂,h₃⟩
  have hvol : p.2 ≤ H := by
    refine h₃.trans ((hf.le_cone ‖p.1‖ ⟨norm_nonneg _,h₁⟩).trans ?_)
    nlinarith [mul_nonneg hH (norm_nonneg p.1)]
  simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs, abs_of_nonneg h₂]
  exact ⟨h₁.trans (le_max_left _ _),hvol.trans (le_max_right _ _)⟩

theorem radialBody_interior {f : ℝ → ℝ} (hfc : Continuous f) (hf0 : 0 < f 0) :
    (interior (radialBody f)).Nonempty := by
  let U : Set Space := {p | ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < f ‖p.1‖}
  have hc : Continuous (fun p : Space ↦ ‖p.1‖) := continuous_fst.norm
  have ho : IsOpen U := (isOpen_lt hc continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (hfc.comp hc)))
  have hsub : U ⊆ radialBody f := by
    intro p hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  refine ⟨((0:Base), f 0/2), (interior_maximal hsub ho) ?_⟩
  change ‖(0:Base)‖ < 1 ∧ 0 < f 0/2 ∧ f 0/2 < f ‖(0:Base)‖
  simp only [norm_zero]
  exact ⟨zero_lt_one, by linarith, by linarith⟩

theorem baseDisk_convex : Convex ℝ baseDisk := convex_closedBall 0 1

theorem baseDisk_compact : IsCompact baseDisk := isCompact_closedBall 0 1

theorem baseDisk_interior : (interior baseDisk).Nonempty := by
  refine ⟨0, ball_subset_interior_closedBall ?_⟩
  simp

/-- Literal right circular cone obtained by the convex hull of the horizontal
base disk and the apex. -/
theorem cone_eq_circular {H : ℝ} (hH : 0 < H) :
    cone baseDisk ((0:Base),H) =
      {p : Space | 0 ≤ p.2 ∧ ‖p.1‖ ≤ 1-p.2/H} := by
  let C : Set Space := {p | 0 ≤ p.2 ∧ ‖p.1‖ ≤ 1-p.2/H}
  have hC : Convex ℝ C := by
    rw [convex_iff_add_mem]
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨hp₁,hp₂⟩
    rcases hq with ⟨hq₁,hq₂⟩
    change 0 ≤ a*p.2 + b*q.2 ∧ ‖a • p.1 + b • q.1‖ ≤ 1-(a*p.2+b*q.2)/H
    refine ⟨add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hq₁), ?_⟩
    calc
      _ ≤ a*‖p.1‖ + b*‖q.1‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a*(1-p.2/H) + b*(1-q.2/H) :=
        add_le_add (mul_le_mul_of_nonneg_left hp₂ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
      _ = _ := by
        simp only [div_eq_mul_inv]
        linear_combination hab
  change cone baseDisk ((0:Base),H) = C
  apply Subset.antisymm
  · apply convexHull_min _ hC
    intro p hp
    rcases hp with hp|hp
    · rcases hp with ⟨x,hx,rfl⟩
      change 0 ≤ (0:ℝ) ∧ ‖x‖ ≤ 1-0/H
      have hx' : ‖x‖≤1 := by simpa [baseDisk, mem_closedBall, dist_zero_right] using hx
      simpa using hx'
    · rcases hp with rfl
      change 0 ≤ H ∧ ‖(0:Base)‖ ≤ 1-H/H
      simp [hH.le,hH.ne']
  · intro p hp
    rcases hp with ⟨hp₁,hp₂⟩
    let t := p.2/H
    have ht₀ : 0 ≤ t := div_nonneg hp₁ hH.le
    have ht₁ : t ≤ 1 := by dsimp [t]; linarith [norm_nonneg p.1]
    have hpt : ‖p.1‖ ≤ 1-t := hp₂
    have htH : t*H = p.2 := by dsimp [t]; field_simp [hH.ne']
    have hA : ((0:Base),H) ∈ cone baseDisk ((0:Base),H) :=
      subset_convexHull ℝ _ (Or.inr (mem_singleton _))
    by_cases h : t=1
    · have hnorm : ‖p.1‖=0 := by rw [h] at hpt; exact le_antisymm (by linarith) (norm_nonneg _)
      have hp0 : p.1=0 := norm_eq_zero.mp hnorm
      have hpH : p.2=H := by rw [h, one_mul] at htH; exact htH.symm
      have he : p=((0:Base),H) := Prod.ext hp0 hpH
      rwa [he]
    · have hl : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht₁ h)
      let x : Base := (1-t)⁻¹ • p.1
      have hx : x ∈ baseDisk := by
        have hnorm : ‖x‖ ≤ 1 := by
          dsimp [x]
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hl.le)]
          exact (inv_mul_le_iff₀ hl).2 (by simpa using hpt)
        simpa [baseDisk, mem_closedBall, dist_zero_right] using hnorm
      have hxK : (x,(0:ℝ)) ∈ cone baseDisk ((0:Base),H) :=
        subset_convexHull ℝ _ (Or.inl ⟨x,hx,rfl⟩)
      have hm := (convex_convexHull ℝ (baseEmbed baseDisk ∪ {((0:Base),H)}))
        hxK hA hl.le ht₀ (by ring : (1-t)+t=1)
      have he : (1-t) • (x,(0:ℝ)) + t • ((0:Base),H) = p := by
        apply Prod.ext
        · change (1-t) • x + t • (0:Base) = p.1
          simp [x, smul_smul, hl.ne']
        · change (1-t)*0+t*H=p.2
          simpa using htH
      rwa [he] at hm

theorem radialBody_base_in {H : ℝ} {f : ℝ → ℝ} (hf : RadialHeight H f) :
    baseEmbed baseDisk ⊆ radialBody f := by
  rintro p ⟨x,hx,rfl⟩
  have hx' : ‖x‖≤1 := by simpa [baseDisk, mem_closedBall, dist_zero_right] using hx
  exact ⟨hx', le_rfl, hf.nonneg ‖x‖ ⟨norm_nonneg _,hx'⟩⟩

theorem radialBody_cone_in {H : ℝ} (hH : 0 < H) {f : ℝ → ℝ} (hf : RadialHeight H f) :
    radialBody f ⊆ cone baseDisk ((0:Base),H) := by
  rw [cone_eq_circular hH]
  intro p hp
  rcases hp with ⟨hp₁,hp₂,hp₃⟩
  change 0 ≤ p.2 ∧ ‖p.1‖ ≤ 1-p.2/H
  refine ⟨hp₂, ?_⟩
  have h := hp₃.trans (hf.le_cone ‖p.1‖ ⟨norm_nonneg _,hp₁⟩)
  have h' := (div_le_iff₀ hH).2 (by simpa [mul_comm] using h : p.2 ≤ (1-‖p.1‖)*H)
  linarith

theorem heightProfile_radialHeight {H s : ℝ} (hH : 0 ≤ H) (hs : 0 < s) :
    RadialHeight H (heightProfile H s) :=
  ⟨heightProfile_concave hH hs, heightProfile_antitone hH hs,
    fun _ ↦ heightProfile_nonneg hH hs, fun _ ↦ heightProfile_le_cone hH hs⟩

theorem heightProfile_zero_pos {H s : ℝ} (hH : 0 < H) (hs : 0 < s) :
    0 < heightProfile H s 0 := by
  unfold heightProfile radicand
  norm_num
  positivity

/-- Actual convex-body optimizer, not merely a formal slope. -/
def optimizingCapPair (H s : ℝ) (hH : 0 < H) (hs : 0 < s) : CapPair where
  E := baseDisk
  apex := ((0:Base),H)
  body := radialBody (heightProfile H s)
  E_convex := baseDisk_convex
  E_compact := baseDisk_compact
  E_interior := baseDisk_interior
  apex_pos := hH
  body_convex := radialBody_convex (heightProfile_radialHeight hH.le hs)
  body_compact := radialBody_compact hH.le (heightProfile_radialHeight hH.le hs)
    (heightProfile_continuous H hs)
  body_interior := radialBody_interior (heightProfile_continuous H hs) (heightProfile_zero_pos hH hs)
  base_in_body := radialBody_base_in (heightProfile_radialHeight hH.le hs)
  body_in_cone := radialBody_cone_in hH (heightProfile_radialHeight hH.le hs)

end FejesCap
