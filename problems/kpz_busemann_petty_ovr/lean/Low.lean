module
public import problems.kpz_busemann_petty_ovr.lean.LowIntegral
public import problems.kpz_busemann_petty_ovr.lean.Volume

@[expose] public section

open scoped ENNReal InnerProductSpace BigOperators
open Set MeasureTheory

namespace KPZ

noncomputable def lowC : ℝ := (3/4)^40/2

theorem lowC_pos : 0 < lowC := by unfold lowC; positivity

noncomputable def lowCoeff (n : ℕ) : ℝ := 1/(2*(n : ℝ)*ballConst n)

theorem lowCoeff_pos {n : ℕ} (hn : 0<n) : 0 < lowCoeff n := by
  unfold lowCoeff
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact one_div_pos.mpr (mul_pos (by positivity) (ballConst_pos n))

noncomputable def lowDensity (n : ℕ) : E n → ℝ :=
  lowScaled (lowCoeff n)

theorem low_radius_pow (k : ℕ) (hk : 0<k) :
    (3/4 : ℝ)^40 ≤ (1-10/((40*k:ℕ):ℝ))^(40*k-1) := by
  let r : ℝ := 1-1/(4*(k:ℝ))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0<(k:ℝ) := by linarith
  have hr0 : 0≤r := by
    dsimp [r]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hr1 : r≤1 := by dsimp [r]; exact sub_le_self _ (by positivity)
  have he : 1-10/((40*k:ℕ):ℝ) = r := by
    dsimp [r]
    push_cast
    field_simp
    ring
  have hrk : (3/4:ℝ) ≤ r^k := by
    calc
      _ = 1+(k:ℝ)*(r-1) := by dsimp [r]; field_simp; ring
      _ ≤ _ := one_add_mul_sub_le_pow (by linarith) k
  rw [he]
  calc
    _ ≤ (r^k)^40 := pow_le_pow_left₀ (by norm_num) hrk _
    _ = r^(40*k) := by rw [←pow_mul, Nat.mul_comm]
    _ ≤ _ := pow_le_pow_of_le_one hr0 hr1 (by omega)

theorem low_mass_le {n : ℕ} (hn : 0<n) : mass (lowDensity n) (ball n 3) ≤ 1 := by
  unfold lowDensity mass
  rw [lowScaled_lintegral (fun x : E n => x) measurable_id _ (lowCoeff_pos hn).le]
  have hpair (i : Fin n) : (∫⁻ x in ball n 3, ENNReal.ofReal (lowPair i x)) ≤
      ENNReal.ofReal (2*ballConst n) := by
    rw [lowPair_lintegral (fun x : E n => x) measurable_id]
    have h (a : ℝ) : mass (lowBump (lowCenter i a)) (ball n 3) ≤ ENNReal.ofReal (ballConst n) := by
      calc
        _ ≤ volume (Metric.closedBall (lowCenter i a) 1) := lowBump_integral_upper _ _
        _ = _ := by rw [ball_volume hn _ (by norm_num), one_pow, one_mul]
    rw [two_mul, ENNReal.ofReal_add (ballConst_pos _).le (ballConst_pos _).le]
    exact add_le_add (h 2) (h (-2))
  have hsum : (∑ i : Fin n, ∫⁻ x in ball n 3, ENNReal.ofReal (lowPair i x)) ≤
      ENNReal.ofReal (2*(n:ℝ)*ballConst n) := by
    calc
      _ ≤ ∑ _ : Fin n, ENNReal.ofReal (2*ballConst n) := Finset.sum_le_sum fun i _ => hpair i
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          ←ENNReal.ofReal_natCast, ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  calc
    _ ≤ ENNReal.ofReal (lowCoeff n) * ENNReal.ofReal (2*(n:ℝ)*ballConst n) :=
      by gcongr
    _ = 1 := by
      rw [←ENNReal.ofReal_mul (lowCoeff_pos hn).le]
      have hden : 0 < 2*(n:ℝ)*ballConst n := by
        have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
        exact mul_pos (by positivity) (ballConst_pos n)
      rw [lowCoeff, one_div_mul_cancel (ne_of_gt hden), ENNReal.ofReal_one]

theorem low_mass_pos {n : ℕ} (hn : 40≤n) : 0 < mass (lowDensity n) (ball n 3) := by
  have hn0 : 0<n := by omega
  have hn' : (40:ℝ)≤n := by exact_mod_cast hn
  have hnpos : 0<(n:ℝ) := by linarith
  let i : Fin n := ⟨0, hn0⟩
  let c : E n := lowCenter i 2
  let D := Metric.closedBall c (1/2)
  have hplateau : ∀ x∈D, lowBump c x = 1 := by
    intro x hx
    apply lowBump_one hn0
    have hh : dist x c ≤ 1/2 := hx
    have hrec : 1/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hnpos).mpr (by linarith)
    linarith
  have hsub : D ⊆ ball n 3 := by
    intro x hx
    by_contra hh
    have h₀ := lowBump_outside_zero i 2 (by norm_num) hh
    have h₁ := hplateau x hx
    change lowBump c x = 0 at h₀
    linarith
  have hv : 0 < volume D := by
    dsimp [D]
    rw [ball_volume hn0 _ (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (mul_pos (pow_pos (by norm_num) _) (ballConst_pos _))
  have hbound : volume D ≤ mass (lowBump c) (ball n 3) := by
    calc
      _ = ∫⁻ x in D, ENNReal.ofReal (lowBump c x) := by
        rw [setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet (g := fun _ => 1)
          (fun x hx => by rw [hplateau x hx, ENNReal.ofReal_one])]
        simp [D]
      _ ≤ _ := lintegral_mono_set hsub
  have hpair : 0 < ∫⁻ x in ball n 3, ENNReal.ofReal (lowPair i x) := by
    rw [lowPair_lintegral (fun x : E n => x) measurable_id]
    apply lt_of_lt_of_le (hv.trans_le hbound)
    exact le_self_add
  unfold lowDensity mass
  rw [lowScaled_lintegral (fun x : E n => x) measurable_id _ (lowCoeff_pos hn0).le]
  apply pos_iff_ne_zero.mpr
  apply mul_ne_zero (ENNReal.ofReal_pos.mpr (lowCoeff_pos hn0)).ne'
  exact (hpair.trans_le (Finset.single_le_sum (f := fun j => ∫⁻ x in ball n 3,
      ENNReal.ofReal (lowPair j x)) (fun _ _ => bot_le) (Finset.mem_univ i))).ne'

theorem low_section_bound (m : ℕ) (hm : 0<m) (u : E (400*m^2)) (hu : ‖u‖=1) :
    ENNReal.ofReal (lowC*(m:ℝ)) ≤ sectionMass (lowDensity (400*m^2)) (ball (400*m^2) 3) u := by
  let n := 400*m^2
  change _ ≤ sectionMass (lowDensity n) (ball n 3) u
  have hn : 40≤n := by
    have hm' : 1≤m^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne')
    dsimp [n]
    omega
  have hn0 : 0<n := by omega
  have hn' : (40:ℝ)≤n := by exact_mod_cast hn
  have hnpos : 0<(n:ℝ) := by linarith
  let r : ℝ := 1-10/(n:ℝ)
  let t : ℝ := (3/4)^40 * ballConst (n-1)
  have ht : 0≤t := by dsimp [t]; exact mul_nonneg (by positivity) (ballConst_pos _).le
  have hr : 0≤r := by dsimp [r]; rw [sub_nonneg, div_le_iff₀ hnpos]; linarith
  have hrad : (3/4:ℝ)^40 ≤ r^(n-1) := by
    let k := 10*m^2
    have hk : 0<k := by dsimp [k]; positivity
    have he : n=40*k := by dsimp [n,k]; omega
    dsimp [r]
    rw [he]
    exact low_radius_pow k hk
  have hsingle (i : Fin n) (hi : (u i)^2 ≤ 2/(n:ℝ)) (a : ℝ) (ha : |a|=2) :
      ENNReal.ofReal t ≤ sectionMass (lowBump (lowCenter i a)) (ball n 3) u := by
    obtain ⟨z,hz⟩ := lowBump_section_lower hn u hu i a ha hi
    rw [plane_ball_volume (by omega) hu z hr] at hz
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrad (ballConst_pos _).le)).trans hz
  let S := Finset.univ.filter fun i : Fin n => (u i)^2 ≤ 2/(n:ℝ)
  have hcard : (n:ℝ)/2 ≤ (S.card:ℝ) := low_good_card hn0 u hu
  let μ : Measure (plane u) := volume.restrict (Subtype.val ⁻¹' ball n 3)
  have hpair (i : Fin n) (hi : i∈S) :
      ENNReal.ofReal (2*t) ≤ ∫⁻ x : plane u, ENNReal.ofReal (lowPair i (x : E n)) ∂μ := by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [lowPair_lintegral Subtype.val measurable_subtype_coe]
    rw [two_mul, ENNReal.ofReal_add ht ht]
    exact add_le_add (hsingle i hi' 2 (by norm_num)) (hsingle i hi' (-2) (by norm_num))
  have hsum : ENNReal.ofReal ((n:ℝ)*t) ≤ ∑ i : Fin n,
      ∫⁻ x : plane u, ENNReal.ofReal (lowPair i (x : E n)) ∂μ := by
    calc
      _ ≤ ENNReal.ofReal ((S.card:ℝ)*(2*t)) := ENNReal.ofReal_le_ofReal (by
        have hc : (n:ℝ) ≤ (S.card:ℝ)*2 := by linarith
        calc
          _ ≤ ((S.card:ℝ)*2)*t := mul_le_mul_of_nonneg_right hc ht
          _ = _ := by ring)
      _ = ∑ _ ∈ S, ENNReal.ofReal (2*t) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ i ∈ S, ∫⁻ x : plane u, ENNReal.ofReal (lowPair i (x : E n)) ∂μ :=
        Finset.sum_le_sum hpair
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  unfold lowDensity sectionMass
  rw [lowScaled_lintegral Subtype.val measurable_subtype_coe _ (lowCoeff_pos hn0).le]
  calc
    _ ≤ ENNReal.ofReal (lowCoeff n * ((n:ℝ)*t)) := by
      apply ENNReal.ofReal_le_ofReal
      have hratio : (m:ℝ)*ballConst n ≤ ballConst (n-1) := ballConst_ratio m hm
      have hd : 0<2*(n:ℝ)*ballConst n := mul_pos (by positivity) (ballConst_pos _)
      unfold lowCoeff lowC
      dsimp [t]
      rw [one_div_mul_eq_div]
      apply (le_div_iff₀ hd).mpr
      calc
        (3/4:ℝ)^40/2*(m:ℝ)*(2*(n:ℝ)*ballConst n) =
            ((n:ℝ)*(3/4)^40)*((m:ℝ)*ballConst n) := by ring
        _ ≤ _ := by
          calc
            _ ≤ ((n:ℝ)*(3/4)^40)*ballConst (n-1) := mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = _ := by ring
    _ = ENNReal.ofReal (lowCoeff n) * ENNReal.ofReal ((n:ℝ)*t) := ENNReal.ofReal_mul (lowCoeff_pos hn0).le
    _ ≤ _ := by gcongr

theorem exists_low (m : ℕ) (hm : 0<m) :
    ∃ h : E (400*m^2) → ℝ, Continuous h ∧ (∀x,0≤h x) ∧ Unconditional h ∧
      (∀x∈cube _ 1, h x=0) ∧ (∀x∉ball _ 3, h x=0) ∧
      0 < mass h (ball _ 3) ∧ mass h (ball _ 3) ≤ 1 ∧
      ∀ u,‖u‖=1 → ENNReal.ofReal (lowC * (m:ℝ)) ≤ sectionMass h (ball _ 3) u := by
  have hn : 40≤400*m^2 := by
    have hm' : 1≤m^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne')
    omega
  have hn0 : 0<400*m^2 := by omega
  exact ⟨lowDensity _, lowScaled_continuous _, (fun x => lowScaled_nonneg (lowCoeff_pos hn0).le x),
    lowScaled_unconditional _, (fun _ hx => lowScaled_cube_zero _ hx),
    (fun _ hx => lowScaled_outside_zero _ hx), low_mass_pos hn, low_mass_le hn0,
    low_section_bound m hm⟩

end KPZ
