module
public import problems.melzak_right_cylinder.lean.Simplex
public import Mathlib.Algebra.Ring.GeomSum
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

noncomputable section

/-- Generic Euclidean measure identities used in the upper argument;
they do not presuppose any cylinder bound or special geometry of the simplex. -/
structure UpperMeasureFacts (n : ℕ) : Prop where
  vol_pos : ∀ K : Set (E n), Body K → 0 < vol K
  vol_affine : ∀ (K : Set (E n)) (T : E n ≃ₗ[ℝ] E n) c, IsCompact K →
    vol (affineImage K T c) = |LinearMap.det (T : E n →ₗ[ℝ] E n)| * vol K
  body_affine : ∀ (K : Set (E n)) (T : E n ≃ₗ[ℝ] E n) c, Body K →
    Body (affineImage K T c)
  area_mono : ∀ (A B : Set (E n)) u s, IsCompact A → IsCompact B → A⊆B →
    ‖u‖=1 → area A u s ≤ area B u s
  area_homothety_bound : ∀ (K : Set (E n)) c r M, 2≤n → IsCompact K → 0≤r → 0≤M →
    (∀ u s, ‖u‖=1 → area K u s≤M) → ∀ u s, ‖u‖=1 →
    area (homothety K c r) u s ≤ r^(n-1)*M
  vol_tube_oblique : ∀ (B : Set (E n)) u v s l, IsCompact B → ‖u‖=1 →
    0 < inner ℝ u v → 0≤l → (∀ x∈B,inner ℝ u x=s) →
    vol (tube B v l)=l*inner ℝ u v*area B u s

theorem tube_compact {n : ℕ} {B : Set (E n)} (hB : IsCompact B) (v : E n) (l : ℝ) :
    IsCompact (tube B v l) := by
  have he : tube B v l = (fun p : E n × ℝ => p.1 + p.2 • v) '' (B ×ˢ Icc 0 l) := by
    ext x; constructor
    · rintro ⟨b,hb,t,ht,rfl⟩
      exact ⟨(b,t),⟨hb,ht⟩,rfl⟩
    · rintro ⟨⟨b,t⟩,⟨hb,ht⟩,rfl⟩
      exact ⟨b,hb,t,ht,rfl⟩
  rw [he]
  exact (hB.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))

theorem erode_compact {n : ℕ} {K : Set (E n)} (hK : IsCompact K) (v : E n) (l : ℝ) :
    IsCompact (erode K v l) := by
  change IsCompact (K ∩ (fun x : E n => x + l • v) ⁻¹' K)
  exact hK.inter_right (hK.isClosed.preimage (continuous_id.add continuous_const))

theorem affineImage_tube {n : ℕ} (T : E n ≃ₗ[ℝ] E n) (B : Set (E n)) (v : E n) (l : ℝ) :
    affineImage (tube B v l) T 0 = tube (T '' B) (T v) l := by
  ext x
  constructor
  · rintro ⟨z,⟨b,hb,t,ht,rfl⟩,rfl⟩
    exact ⟨T b,⟨b,hb,rfl⟩,t,ht,by simp⟩
  · rintro ⟨y,⟨b,hb,rfl⟩,t,ht,rfl⟩
    exact ⟨b+t • v,⟨b,hb,t,ht,rfl⟩,by simp⟩

theorem preimage_tube {n : ℕ} (T : E n ≃ₗ[ℝ] E n) (B : Set (E n)) (u : E n) (l : ℝ) :
    affineImage (tube (T.symm '' B) (T.symm u) l) T 0 = tube B u l := by
  rw [affineImage_tube]
  simp [Set.image_image]

theorem preimage_subset_erode {n : ℕ} (T : E n ≃ₗ[ℝ] E n) (B S : Set (E n))
    (u : E n) {l : ℝ} (hl : 0 ≤ l)
    (hsub : tube B u l ⊆ affineImage S T 0) :
    T.symm '' B ⊆ erode S (T.symm u) l := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := hb
  constructor
  · have hxt : x ∈ tube B u l := ⟨x,hx,0,⟨le_rfl,hl⟩,by simp⟩
    obtain ⟨y,hy,hyx⟩ := hsub hxt
    have ht : T.symm x = y := by simpa using congrArg T.symm hyx.symm
    simpa [ht] using hy
  · have hxt : x+l • u ∈ tube B u l := ⟨x,hx,l,⟨hl,le_rfl⟩,rfl⟩
    obtain ⟨y,hy,hyx⟩ := hsub hxt
    have ht : T.symm x + l • T.symm u = y := by
      simpa using congrArg T.symm hyx.symm
    simpa [ht] using hy

/-- A geometric series controls the exact scale-height product, including zero scale. -/
theorem geometric_height_bound {n : ℕ} (hn : 0<n) {x : ℝ} (hx₀ : 0≤x)
    (hx₁ : x≤1) : x*(1-x)^(n-1) ≤ 1/(n:ℝ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hy₀ : 0≤1-x := sub_nonneg.mpr hx₁
  have hy₁ : 1-x≤1 := by linarith
  have hsum : (n:ℝ)*(1-x)^(n-1) ≤ ∑ j ∈ Finset.range n,(1-x)^j := by
    calc
      _ = ∑ j ∈ Finset.range n,(1-x)^(n-1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hy₀ hy₁ (by have := Finset.mem_range.mp hj; omega)
  have hgeom := geom_sum_mul_neg (1-x) n
  have hmul := mul_le_mul_of_nonneg_right hsum hx₀
  have hxrewrite : 1 - (1-x) = x := by ring
  rw [hxrewrite] at hgeom
  rw [hgeom] at hmul
  apply (le_div_iff₀ hnR).mpr
  nlinarith [pow_nonneg hy₀ n]

theorem erosion_height_bound {n : ℕ} (hn : 0<n) (ν : Fin (n+1) → E n) (v : E n)
    {l : ℝ} (hl : 0≤l) (hq : 0 < erosionCharge ν v) (hs : 0≤erosionScale ν v l) :
    l*erosionScale ν v l^(n-1) ≤ ((n+1:ℕ):ℝ)/((n:ℝ)*erosionCharge ν v) := by
  let q := erosionCharge ν v
  let N : ℝ := ((n+1:ℕ):ℝ)
  let x := l*q/N
  have hN : 0<N := by dsimp [N]; positivity
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hq' : 0 < q := hq
  have hx₀ : 0≤x := div_nonneg (mul_nonneg hl hq.le) hN.le
  have hx₁ : x≤1 := by change 0≤1-x at hs; linarith
  have h := geometric_height_bound hn hx₀ hx₁
  have h' := mul_le_mul_of_nonneg_right h (div_nonneg hN.le hq.le)
  change l*(1-x)^(n-1) ≤ N/((n:ℝ)*q)
  calc
    _ = x*(1-x)^(n-1)*(N/q) := by
      have hxl : x*(N/q) = l := by
        dsimp only [x]
        field_simp [hN.ne',hq'.ne']
      rw [← hxl]
      ring
    _ ≤ (1/(n:ℝ)) * (N/q) := h'
    _ = _ := by ring

/-- The oblique preimage of a right cylinder has normalized vertical height
1 / ‖T u‖ when the stretching map is self-adjoint. -/
theorem stretched_simplex_upper {n : ℕ} (hn : 2≤n)
    (facts : UpperMeasureFacts n)
    (ν : Fin (n+1) → E n)
    (hunit : ∀ i, ‖ν i‖ = 1)
    (hsum : ∑ i, ν i = 0)
    (hinner : ∀ i j, inner ℝ (ν i) (ν j) = if i = j then 1 else -1/(n:ℝ))
    (hreconstruct : ∀ x : E n,
      ∑ i, inner ℝ (ν i) x • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • x)
    (hflat : ∀ (v : E n) (j : Fin n), Real.sqrt ((n:ℝ)/2)*|v j| ≤
      ∑ i, |inner ℝ (ν i) v|)
    (hsections : ∀ u s, ‖u‖=1 → area (simplex ν) u s ≤ 32*vol (simplex ν))
    (T : E n ≃ₗ[ℝ] E n)
    (hself : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hstretched : ∀ u : E n, ‖u‖=1 →
      ∃ j : Fin n, 1 ≤ 4*‖T u‖*|T.symm u j|)
    : Body (affineImage (simplex ν) T 0) ∧
      ∀ C : Set (E n), RightCylinder C → C⊆affineImage (simplex ν) T 0 →
      vol C ≤ (384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol (affineImage (simplex ν) T 0) := by
  have hn' : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn'
  have hnR₂ : (2:ℝ)≤n := by exact_mod_cast hn
  let S := simplex ν
  let K := affineImage S T 0
  have hS : Body S := simplex_body hn' ν hunit hsum hinner hreconstruct
  have hK : Body K := facts.body_affine S T 0 hS
  have hV : 0 < vol S := facts.vol_pos S hS
  have hKvolume : 0 < vol K := facts.vol_pos K hK
  refine ⟨hK,?_⟩
  rintro C ⟨B,u,l,s,hu,hl,hB,hBconv,hBperp,rfl⟩ hsub
  change vol (tube B u l) ≤ (384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol K
  let B' := T.symm '' B
  let v := T.symm u
  let w := T u
  let W := ‖w‖
  let e := W⁻¹ • w
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hv0 : v ≠ 0 := by
    dsimp [v]
    exact fun h => hu0 (T.symm.injective (h.trans (map_zero T.symm).symm))
  have hw0 : w ≠ 0 := by
    dsimp [w]
    exact fun h => hu0 (T.injective (h.trans (map_zero T).symm))
  have hW : 0<W := norm_pos_iff.mpr hw0
  have he : ‖e‖=1 := by
    rw [show e=W⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hW.le)]
    change W⁻¹*W=1
    exact inv_mul_cancel₀ hW.ne'
  have hinner_wv : inner ℝ w v = 1 := by
    dsimp [w,v]
    rw [hself, T.apply_symm_apply, real_inner_self_eq_norm_sq, hu]
    norm_num
  have hinner_ev : inner ℝ e v = W⁻¹ := by
    rw [show e=W⁻¹ • w from rfl, real_inner_smul_left, hinner_wv, mul_one]
  have hev0 : 0 < inner ℝ e v := by rw [hinner_ev]; positivity
  have hB' : IsCompact B' := hB.image T.symm.toContinuousLinearEquiv.continuous
  have hB'perp : ∀ x∈B',inner ℝ e x = s/W := by
    rintro x ⟨b,hb,rfl⟩
    rw [show e=W⁻¹ • w from rfl, real_inner_smul_left, show w=T u from rfl,
      hself, T.apply_symm_apply, hBperp b hb]
    ring
  have hB'sub : B'⊆erode S v l := preimage_subset_erode T B S u hl.le hsub
  have hpre : affineImage (tube B' v l) T 0 = tube B u l := preimage_tube T B u l
  have hdet := facts.vol_affine (tube B' v l) T 0 (tube_compact hB' v l)
  have hdetK := facts.vol_affine S T 0 hS.1
  change vol K = _ at hdetK
  by_cases hBne : B'.Nonempty
  · have hq : 0 < erosionCharge ν v := erosionCharge_pos hn' ν hsum hreconstruct hv0
    obtain ⟨c,hscale,hE⟩ := simplex_erosion hn' ν hsum hinner hreconstruct v hl.le
      (hBne.mono hB'sub)
    let scale := erosionScale ν v l
    let A := ∑ i, |inner ℝ (ν i) v|
    let q := erosionCharge ν v
    have hAq : A=2*q := (erosionCharge_twice ν hsum v).symm
    have hA : 0<A := by rw [hAq]; positivity
    have harea : area B' e (s/W) ≤ scale^(n-1)*(32*vol S) := by
      calc
        _ ≤ area (erode S v l) e (s/W) :=
          facts.area_mono B' _ e _ hB' (erode_compact hS.1 v l) hB'sub he
        _ = area (homothety S c scale) e (s/W) := by rw [hE]
        _ ≤ _ := facts.area_homothety_bound S c scale (32*vol S) hn hS.1 hscale
          (by positivity) hsections e _ he
    have hheight : l*scale^(n-1) ≤ ((n+1:ℕ):ℝ)/((n:ℝ)*q) :=
      erosion_height_bound hn' ν v hl.le hq hscale
    obtain ⟨j,hj⟩ := hstretched u hu
    change 1≤4*W*|v j| at hj
    have hjflat : Real.sqrt ((n:ℝ)/2)*|v j| ≤ A := hflat v j
    have hsqrt : 0 < Real.sqrt ((n:ℝ)/2) := Real.sqrt_pos.2 (by positivity)
    have hWA : Real.sqrt ((n:ℝ)/2)/4 ≤ W*A := by
      nlinarith [mul_le_mul_of_nonneg_left hjflat hW.le,
        mul_le_mul_of_nonneg_left hj hsqrt.le]
    have hN : ((n+1:ℕ):ℝ)/(n:ℝ) ≤ 3/2 := by
      apply (div_le_iff₀ hnR).mpr
      push_cast
      linarith
    have hbound : vol (tube B' v l) ≤ (384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol S := by
      calc
        _ = l*inner ℝ e v*area B' e (s/W) :=
          facts.vol_tube_oblique B' e v (s/W) l hB' he hev0 hl.le hB'perp
        _ ≤ l*(W⁻¹)*(scale^(n-1)*(32*vol S)) := by
          rw [hinner_ev]
          exact mul_le_mul_of_nonneg_left harea (by positivity)
        _ = (l*scale^(n-1))*(32*vol S)/W := by ring
        _ ≤ (((n+1:ℕ):ℝ)/((n:ℝ)*q))*(32*vol S)/W := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hheight (by positivity)) hW.le
        _ = (((n+1:ℕ):ℝ)/(n:ℝ))*(64*vol S)/(A*W) := by
          rw [hAq]
          field_simp
          ring
        _ ≤ (3/2)*(64*vol S)/(A*W) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity))
            (by positivity)
        _ = (96*vol S)/(W*A) := by ring
        _ ≤ (96*vol S)/(Real.sqrt ((n:ℝ)/2)/4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hWA
        _ = _ := by
          rw [Real.sqrt_div hnR.le]
          field_simp
          ring
    rw [hpre] at hdet
    rw [hdet,hdetK]
    calc
      _ ≤ |LinearMap.det (T : E n →ₗ[ℝ] E n)| *
          ((384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol S) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ = _ := by ring
  · have hBeq : B' = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
    have ht : tube B' v l = ∅ := by simp [tube,hBeq]
    rw [hpre,ht] at hdet
    have hz : vol (∅ : Set (E n)) = 0 := by simp [vol]
    rw [hz,mul_zero] at hdet
    rw [hdet]
    positivity

end
end MelzakCylinder
