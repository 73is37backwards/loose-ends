module
public import problems.fejes_toth_affine_cap.lean.Optimal
public import problems.fejes_toth_affine_cap.lean.Premises
public import problems.fejes_toth_affine_cap.lean.RadialGeometry
public import problems.fejes_toth_affine_cap.lean.Endpoint
public import problems.fejes_toth_affine_cap.lean.VolumeBounds
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set

/-- The actual squared affine areas of all admissible cone/cap pairs with the two
prescribed volumes. The base is an arbitrary planar convex body. -/
def possibleSquaredAreas (omega : Set Space → ℝ) (W V : ℝ) : Set ℝ :=
  {a : ℝ | ∃ c : CapPair, geometricVolume (cone c.E c.apex) = W ∧
    geometricVolume c.body = V ∧ a = omega c.body ^ 2}

/-- An actual compact convex pair attains the claimed maximum; all top graph points
lie on the stated paraboloid (s=1) or quadratic surface (s≠1). -/
theorem geometric_quadric_optimizer (omega : Set Space → ℝ)
    (G : PublishedGraphArea omega) (W V : ℝ) (hW : 0 < W) (hV : 0 < V) (hlt : V < W) :
    ∃ (H s : ℝ) (hH : 0 < H) (hs : 0 < s),
      let c := optimizingCapPair H s hH hs
      geometricVolume (cone c.E c.apex) = W ∧ geometricVolume c.body = V ∧
        omega c.body ^ 2 = sharpSquared W V ∧
        ∀ x : Base, ‖x‖ ≤ 1 →
          let z := heightProfile H s ‖x‖
          (x,z) ∈ c.body ∧
          (s = 1 → z = H * (1 - ‖x‖ ^ 2) / 2) ∧
          (s ≠ 1 → (s - (s ^ 2 - 1) * z / (H*s)) ^ 2 = 1 + (s ^ 2 - 1) * ‖x‖ ^ 2) := by
  let H := 3 * W / Real.pi
  have hH : 0 < H := by dsimp [H]; positivity
  have hCW : coneVolume H = W := by
    dsimp [coneVolume, H]
    field_simp [Real.pi_pos.ne']
  have hV' : V < coneVolume H := hCW ▸ hlt
  let s := capParameter H V
  have hs : 0 < s := capParameter_pos hH hV hV'
  have hf := heightProfile_radialHeight hH.le hs
  refine ⟨H, s, hH, hs, ?_, ?_, ?_, ?_⟩
  · change geometricVolume (cone baseDisk ((0:Base), H)) = W
    rw [circular_cone_volume H hH, hCW]
  · change geometricVolume (radialBody (heightProfile H s)) = V
    rw [radial_volume_from_polar hH hf, capVolume, volumeIntegral_heightProfile H hs]
    exact capVolume_profile_match hH hV hV'
  · change omega (radialBody (heightProfile H s)) ^ 2 = sharpSquared W V
    rw [radial_area_from_graph omega G hH hf, capArea, areaIntegral_heightProfile H hs]
    change capArea (profile H s) ^ 2 = sharpSquared W V
    rw [← hCW]
    exact sharp_value_profile hH hV hV'
  · intro x hx
    have hr : ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _,hx⟩
    refine ⟨⟨hx,heightProfile_nonneg hH.le hs hr,le_rfl⟩, ?_, ?_⟩
    · intro h1
      rw [h1]
      exact heightProfile_paraboloid H ‖x‖
    · intro _
      exact heightProfile_quadric hH hs hr

/-- Fejes Tóth's 1953 cap-in-cone problem: exactly the greatest squared affine
surface area for every pair of positive volumes `0<V<W`. The explicit hypotheses
are only the cited classical Schwarz reduction and graph curvature
facts, not a result-specific extremal bound. -/
theorem fejes_toth_1953 (omega : Set Space → ℝ) (S : PublishedSchwarzReduction omega)
    (G : PublishedGraphArea omega)
    (W V : ℝ) (hW : 0 < W) (hV : 0 < V) (hlt : V < W) :
    IsGreatest (possibleSquaredAreas omega W V) (sharpSquared W V) := by
  constructor
  · obtain ⟨H,s,hH,hs,hc,hv,ha,_⟩ := geometric_quadric_optimizer omega G W V hW hV hlt
    exact ⟨optimizingCapPair H s hH hs, hc, hv, ha.symm⟩
  · rintro a ⟨c,hc,hv,rfl⟩
    obtain ⟨H,f,hH,hconv,hbase,hcone,hc',hv',ha'⟩ := S c
    have hf := radialHeight_of_geometry hH f hconv hbase hcone
    have hCW : coneVolume H = W := by
      rw [← circular_cone_volume H hH, ← hc', hc]
    have hV' : V < coneVolume H := hCW ▸ hlt
    let g := radialSlope H f
    have hg : Admissible H g := radialSlope_admissible hH.le hf
    have hvg : capVolume g = V := by
      rw [← radial_volume_from_polar hH hf, ← hv', hv]
    have hmax := (radial_cap_sharp H V hH hV hV').2
      (show capArea g ^ 2 ∈ {a : ℝ | ∃ k : ℝ → ℝ, Admissible H k ∧ capVolume k = V ∧ a = capArea k ^ 2}
        from ⟨g,hg,hvg,rfl⟩)
    rw [hCW] at hmax
    have hle : omega c.body ≤ capArea g := ha'.trans_eq (radial_area_from_graph omega G hH hf)
    exact (pow_le_pow_left₀ (G.nonneg c) hle 2).trans hmax

/-- Equivalently, the greatest affine area itself is the square root of the sharp
expression; all affine areas are nonnegative by their defining curvature formula. -/
theorem fejes_toth_1953_area (omega : Set Space → ℝ) (S : PublishedSchwarzReduction omega)
    (G : PublishedGraphArea omega)
    (W V : ℝ) (hW : 0 < W) (hV : 0 < V) (hlt : V < W) :
    IsGreatest {a : ℝ | ∃ c : CapPair, geometricVolume (cone c.E c.apex) = W ∧
      geometricVolume c.body = V ∧ a = omega c.body} (Real.sqrt (sharpSquared W V)) := by
  have h := fejes_toth_1953 omega S G W V hW hV hlt
  constructor
  · obtain ⟨c,hc,hv,ha⟩ := h.1
    refine ⟨c,hc,hv,?_⟩
    rw [ha, Real.sqrt_sq (G.nonneg c)]
  · rintro a ⟨c,hc,hv,rfl⟩
    have hb := h.2 (show omega c.body ^ 2 ∈ possibleSquaredAreas omega W V from ⟨c,hc,hv,rfl⟩)
    simpa [Real.sqrt_sq (G.nonneg c)] using Real.sqrt_le_sqrt hb

/-- The nondegenerate endpoint V=W: the cone itself attains zero affine area, and
no equal-volume cap can have positive affine area. -/
theorem fejes_toth_full_cone (omega : Set Space → ℝ) (S : PublishedSchwarzReduction omega)
    (G : PublishedGraphArea omega) (W : ℝ) (hW : 0 < W) :
    IsGreatest (possibleSquaredAreas omega W W) (sharpSquared W W) := by
  rw [sharpSquared_self]
  constructor
  · let H := 3 * W / Real.pi
    have hH : 0 < H := by dsimp [H]; positivity
    have hCW : coneVolume H = W := by
      dsimp [coneVolume, H]
      field_simp [Real.pi_pos.ne']
    let c := fullConePair H hH
    have hc : geometricVolume (cone c.E c.apex) = W := by
      change geometricVolume (cone baseDisk ((0:Base),H)) = W
      rw [circular_cone_volume H hH, hCW]
    have hb : geometricVolume c.body = W := by
      rw [fullConePair_body H hH]
      exact hc
    have ha : omega c.body = 0 := by
      change omega (radialBody (linearHeight H)) = 0
      rw [radial_area_from_graph omega G hH (linearHeight_radial hH.le), capArea,
        areaIntegral_linear_zero H, mul_zero]
    exact ⟨c,hc,hb,by rw [ha]; norm_num⟩
  · rintro a ⟨c,hc,hv,rfl⟩
    obtain ⟨H,f,hH,hconv,hbase,hcone,hc',hv',ha'⟩ := S c
    have hf := radialHeight_of_geometry hH f hconv hbase hcone
    have hCW : coneVolume H = W := by
      rw [← circular_cone_volume H hH, ← hc', hc]
    let g := radialSlope H f
    have hg : Admissible H g := radialSlope_admissible hH.le hf
    have hvg : capVolume g = coneVolume H := by
      rw [← radial_volume_from_polar hH hf, ← hv', hv, hCW]
    have hz := full_capVolume_zero hH hg hvg
    have hle : omega c.body ≤ capArea g := ha'.trans_eq (radial_area_from_graph omega G hH hf)
    rw [hz] at hle
    have he := le_antisymm hle (G.nonneg c)
    rw [he]
    norm_num

/-- Every admissible positive volume pair, including the full-cone endpoint. -/
theorem fejes_toth_1953_all (omega : Set Space → ℝ) (S : PublishedSchwarzReduction omega)
    (G : PublishedGraphArea omega)
    (W V : ℝ) (hV : 0 < V) (hle : V ≤ W) :
    IsGreatest (possibleSquaredAreas omega W V) (sharpSquared W V) := by
  have hW := hV.trans_le hle
  rcases lt_or_eq_of_le hle with hlt | he
  · exact fejes_toth_1953 omega S G W V hW hV hlt
  · subst V
    exact fejes_toth_full_cone omega S G W hW

/-- The bound for any actual convex cap, with positivity and order of volumes
proved from compactness, containment and nonempty interior in `VolumeBounds`. -/
theorem cap_pair_bound (omega : Set Space → ℝ) (S : PublishedSchwarzReduction omega)
    (G : PublishedGraphArea omega) (c : CapPair) :
    omega c.body ^ 2 ≤ sharpSquared (geometricVolume (cone c.E c.apex)) (geometricVolume c.body) := by
  have hvol := capPair_volume_bounds c
  exact (fejes_toth_1953_all omega S G _ _ hvol.1 hvol.2).2 ⟨c,rfl,rfl,rfl⟩

end FejesCap
