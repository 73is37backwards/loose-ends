module
public import problems.simplex_shadow_covering.lean.Projection
public import problems.simplex_shadow_covering.lean.Optimize
public import problems.simplex_shadow_covering.lean.StrictVolume
public import problems.simplex_shadow_covering.lean.BodyVolume
public import problems.simplex_shadow_covering.lean.RationalWitness
public import problems.simplex_shadow_covering.lean.AffineTransfer
@[expose] public section
noncomputable section
namespace SimplexShadow
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

def chartVol {n : ℕ} (K : Set (Fin (n+1) → ℝ)) : ℝ := volume.real (Chart.bary ⁻¹' K)
def root (n : ℕ) : ℝ := ((n:ℝ)/((n:ℝ)+1)) ^ ((↑(n-1) : ℝ)⁻¹)
def optT (n : ℕ) := (1-root n)/(2-root n)
def optA (n : ℕ) := 2*optT n / ((n:ℝ)^2-1)
def bestRatio (n : ℕ) := (n:ℝ)/(((n:ℝ)-1)*(2-root n)^(n-1))
def ratioOf (n : ℕ) (K : Set (Fin (n+1) → ℝ)) := chartVol K / chartVol (Simplex (Fin (n+1)))

lemma root_props {n : ℕ} (hn : 2≤n) :
  0<root n ∧ root n<1 ∧ root n^(n-1)=(n:ℝ)/((n:ℝ)+1) := by
  have hnp : 0 < (n:ℝ) := by positivity
  have hbp : 0 < (n:ℝ)/((n:ℝ)+1) := by positivity
  have hbl : (n:ℝ)/((n:ℝ)+1)<1 := (div_lt_one (by positivity)).2 (by linarith)
  have hpow : 0 < (↑(n-1) : ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  unfold root
  exact ⟨Real.rpow_pos_of_pos hbp _, Real.rpow_lt_one hbp.le hbl (inv_pos.mpr hpow),
    Real.rpow_inv_natCast_pow hbp.le (by omega)⟩

lemma optA_pos {n : ℕ} (hn : 2≤n) : 0<optA n := by
  obtain ⟨hr,hr1,_⟩ := root_props hn
  have ht := (ShadowSimplex.optPoint_props hr hr1).1
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  unfold optA optT
  exact div_pos (by linarith) (by nlinarith)

lemma optT_eq {n : ℕ} (hn : 2≤n) :
    ((n:ℝ)+1)*(((n:ℝ)-1)*optA n/2) = optT n := by
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hd : (n:ℝ)^2-1≠0 := by nlinarith
  unfold optA
  field_simp [hd]
  ring

lemma simplexVol_pos {n : ℕ} (hn : 2≤n) : 0<chartVol (Simplex (Fin (n+1))) := by
  unfold chartVol
  rw [chart_simplex_eq]
  exact Volume.unit_pos n (by omega)

lemma model_ratio {n : ℕ} (hn : 2≤n) {a : ℝ} (ha : 0≤a) :
    ratioOf n (Body (Fin (n+1)) a) = ShadowSimplex.ratio n (((n:ℝ)+1)*(((n:ℝ)-1)*a/2)) := by
  unfold ratioOf chartVol ShadowSimplex.ratio
  exact bary_model_volume n hn ha (by ring : 2*(((n:ℝ)-1)*a/2)=((n:ℝ)-1)*a)

lemma model_best {n : ℕ} (hn : 2≤n) :
    ratioOf n (Body (Fin (n+1)) (optA n)) = bestRatio n := by
  rw [model_ratio hn (optA_pos hn).le, optT_eq hn]
  obtain ⟨hr,hr1,hroot⟩ := root_props hn
  exact ShadowSimplex.ratio_opt_value hn hr hr1 hroot

lemma model_le {n : ℕ} (hn : 2≤n) {a : ℝ} (ha : 0≤a) :
    ratioOf n (Body (Fin (n+1)) a) ≤ bestRatio n := by
  rw [model_ratio hn ha, ← model_best hn, model_ratio hn (optA_pos hn).le, optT_eq hn]
  obtain ⟨hr,hr1,hroot⟩ := root_props hn
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact ShadowSimplex.ratio_max hn hr hr1 hroot _ (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (sub_nonneg.mpr hn'.le) ha) (by norm_num)))

lemma model_strict {n : ℕ} (hn : 2≤n) {a : ℝ} (ha : 0≤a) (hne : a≠optA n) :
    ratioOf n (Body (Fin (n+1)) a) < bestRatio n := by
  rw [model_ratio hn ha, ← model_best hn, model_ratio hn (optA_pos hn).le, optT_eq hn]
  obtain ⟨hr,hr1,hroot⟩ := root_props hn
  have H : ((n:ℝ)+1)*(((n:ℝ)-1)*a/2) ≠ optT n := by
    intro h
    apply hne
    have H := optT_eq hn
    have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hp : 0<((n:ℝ)+1)*(((n:ℝ)-1)/2) := by positivity
    apply (mul_left_cancel₀ hp.ne')
    nlinarith only [H,h]
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact ShadowSimplex.ratio_strict_max hn hr hr1 hroot _ (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (sub_nonneg.mpr hn'.le) ha) (by norm_num))) H

lemma body_chart_finite {n : ℕ} (a : ℝ) :
    volume (Chart.bary ⁻¹' Body (Fin (n+1)) a) ≠ ⊤ := by
  rw [chart_model_eq n a (((n:ℝ)-1)*a/2) (by ring)]
  exact Chart.body_finite n a _

/-- Sharp upper bound for genuine Euclidean shadows in the barycentric affine plane. -/
theorem simplex_shadow_upper {n : ℕ} (hn : 2≤n) {K : Set (Fin (n+1) → ℝ)}
    (hc : IsCompact K) (hne : K.Nonempty) (hp : K ⊆ Plane (Fin (n+1)))
    (hh : OrthogonalHides K (Simplex (Fin (n+1)))) : ratioOf n K ≤ bestRatio n := by
  obtain ⟨a,ha,v,hv,hsub⟩ := (orthogonalHides_iff_translated_subset_body hc hne hp).mp hh
  have H := Chart.real_le_of_translate_subset v hv hsub (body_chart_finite a)
  have H' : ratioOf n K ≤ ratioOf n (Body (Fin (n+1)) a) :=
    (div_le_div_iff_of_pos_right (simplexVol_pos hn)).2 H
  exact H'.trans (model_le hn ha)

/-- A rational, genuinely admissible tetrahedral example beats the proposed ratio. -/
theorem tetrahedral_counterexample :
    OrthogonalHides (Body (Fin 4) (1/32)) (Simplex (Fin 4)) ∧
      (36+28*Real.sqrt 14)/121 < ratioOf 3 (Body (Fin 4) (1/32)) := by
  refine ⟨orthogonalHides_iff.mpr (body_hides _ (by norm_num)), ?_⟩
  rw [model_ratio (by norm_num : 2≤3) (by norm_num : (0:ℝ)≤1/32)]
  have h : ShadowSimplex.ratio 3 (((3:ℝ)+1)*(((3:ℝ)-1)*(1/32)/2)) = (597:ℝ)/512 := by
    norm_num [ShadowSimplex.ratio, max_def]
  norm_num [ShadowSimplex.ratio, max_def]
  have := RationalWitness.rational_strictly_greater
  norm_num at this ⊢
  linarith

lemma bary_of_plane {n : ℕ} (x : Fin (n+1) → ℝ) (hx : x ∈ Plane (Fin (n+1))) :
    Chart.bary (fun i : Fin n => x i.succ) = x := by
  have h : ∑ i,x i = 1 := hx
  rw [Fin.sum_univ_succ] at h
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change 1-∑ j : Fin n,x j.succ = x 0
  linarith

lemma chart_preimage_image {n : ℕ} {K : Set (Fin (n+1) → ℝ)}
    (hp : K ⊆ Plane (Fin (n+1))) : Chart.bary ⁻¹' K = (fun x i => x (Fin.succ i)) '' K := by
  ext y
  constructor
  · intro hy
    exact ⟨Chart.bary y,hy, rfl⟩
  · rintro ⟨x,hx,rfl⟩
    change Chart.bary (fun i => x i.succ) ∈ K
    simpa [bary_of_plane x (hp hx)] using hx

lemma body_chart_posInterior {n : ℕ} (hn : 2≤n) :
    (interior (Chart.bary ⁻¹' Body (Fin (n+1)) (optA n))).Nonempty := by
  let c := ((n:ℝ)-1)*optA n/2
  have hc : 2*c=((n:ℝ)-1)*optA n := by dsimp [c]; ring
  rw [chart_model_eq n (optA n) c hc]
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hac : -optA n ≤ c := by dsimp [c]; nlinarith [optA_pos hn, mul_nonneg (sub_nonneg.mpr hn'.le) (optA_pos hn).le]
  obtain ⟨hr,hr1,_⟩ := root_props hn
  have ht : ((n:ℝ)+1)*c < 1 := by
    change ((n:ℝ)+1)*(((n:ℝ)-1)*optA n/2)<1
    rw [optT_eq hn]
    exact ((ShadowSimplex.optPoint_props hr hr1).2).trans (by norm_num)
  exact chart_model_interior n hac ht

lemma body_chart_compact {n : ℕ} (a : ℝ) :
    IsCompact (Chart.bary ⁻¹' Body (Fin (n+1)) a) := by
  rw [chart_model_eq n a (((n:ℝ)-1)*a/2) (by ring)]
  exact chart_model_compact n a _

lemma body_chart_convex {n : ℕ} (a : ℝ) :
    Convex ℝ (Chart.bary ⁻¹' Body (Fin (n+1)) a) := by
  rw [chart_model_eq n a (((n:ℝ)-1)*a/2) (by ring)]
  exact chart_model_convex n a _

lemma body_plane {n : ℕ} (a : ℝ) : Body (Fin (n+1)) a ⊆ Plane (Fin (n+1)) := fun _ h => h.1

lemma body_eq_image {n : ℕ} (a : ℝ) :
    Body (Fin (n+1)) a = Chart.bary '' (Chart.bary ⁻¹' Body (Fin (n+1)) a) := by
  ext x
  constructor
  · intro hx
    refine ⟨fun i => x i.succ, ?_, bary_of_plane x (body_plane a hx)⟩
    simpa [bary_of_plane x (body_plane a hx)] using hx
  · rintro ⟨y,hy,rfl⟩; exact hy

/-- The optimal model attains the sharp bound and has genuine positive volume interior. -/
theorem simplex_shadow_attainment {n : ℕ} (hn : 2≤n) :
    IsCompact (Body (Fin (n+1)) (optA n)) ∧ (Body (Fin (n+1)) (optA n)).Nonempty ∧
    Convex ℝ (Chart.bary ⁻¹' Body (Fin (n+1)) (optA n)) ∧
    (interior (Chart.bary ⁻¹' Body (Fin (n+1)) (optA n))).Nonempty ∧
    OrthogonalHides (Body (Fin (n+1)) (optA n)) (Simplex (Fin (n+1))) ∧
    ratioOf n (Body (Fin (n+1)) (optA n)) = bestRatio n := by
  have HI := body_chart_posInterior hn
  have HN : (Chart.bary ⁻¹' Body (Fin (n+1)) (optA n)).Nonempty := HI.mono interior_subset
  have HC : Continuous (Chart.bary : (Fin n → ℝ) → Fin (n+1) → ℝ) := continuous_pi chart_bary_continuous
  refine ⟨?_, ?_, body_chart_convex _, HI, orthogonalHides_iff.mpr (body_hides _ (optA_pos hn).le), model_best hn⟩
  · rw [body_eq_image]; exact (body_chart_compact _).image HC
  · rw [body_eq_image]; exact HN.image _

/-- Every maximizer is a translate of the optimal model. -/
theorem simplex_shadow_equality {n : ℕ} (hn : 2≤n) {K : Set (Fin (n+1) → ℝ)}
    (hc : IsCompact K) (hne : K.Nonempty) (hp : K ⊆ Plane (Fin (n+1)))
    (hh : OrthogonalHides K (Simplex (Fin (n+1))))
    (he : ratioOf n K = bestRatio n) :
    ∃ v : Fin (n+1) → ℝ, (∑ i,v i)=0 ∧ (·+v) '' K = Body (Fin (n+1)) (optA n) := by
  obtain ⟨a,ha,v,hv,hsub⟩ := (orthogonalHides_iff_translated_subset_body hc hne hp).mp hh
  have H := Chart.real_le_of_translate_subset v hv hsub (body_chart_finite a)
  have H' : ratioOf n K ≤ ratioOf n (Body (Fin (n+1)) a) :=
    (div_le_div_iff_of_pos_right (simplexVol_pos hn)).2 H
  have haopt : a = optA n := by
    by_contra ht
    exact (ne_of_lt (H'.trans_lt (model_strict hn ha ht))) he
  subst a
  let T := (·+v) '' K
  refine ⟨v,hv,?_⟩
  change T = Body (Fin (n+1)) (optA n)
  have hpT : T ⊆ Plane (Fin (n+1)) := by
    rintro x ⟨y,hy,rfl⟩
    have hy' : ∑ i,y i=1 := hp hy
    change ∑ i,(y+v) i=1
    simp only [Pi.add_apply, Finset.sum_add_distrib, hy', hv, add_zero]
  have hs : T ⊆ Body (Fin (n+1)) (optA n) := Set.image_subset_iff.mpr hsub
  have hTc : IsCompact T := hc.image (continuous_id.add continuous_const)
  have hct : IsCompact (Chart.bary ⁻¹' T) := by
    rw [chart_preimage_image hpT]
    exact hTc.image (continuous_pi fun i => continuous_apply i.succ)
  have htvol := Chart.volume_translate K v hv
  change volume (Chart.bary ⁻¹' T) = volume (Chart.bary ⁻¹' K) at htvol
  have hvr : ratioOf n T = ratioOf n K := by
    unfold ratioOf chartVol
    simp only [measureReal_def, htvol]
  have hVe : volume.real (Chart.bary ⁻¹' T) = volume.real (Chart.bary ⁻¹' Body (Fin (n+1)) (optA n)) := by
    have H := hvr.trans (he.trans (model_best hn).symm)
    unfold ratioOf chartVol at H
    exact (div_left_inj₀ (simplexVol_pos hn).ne').1 H
  have hpeq : Chart.bary ⁻¹' T = Chart.bary ⁻¹' Body (Fin (n+1)) (optA n) := by
    by_contra hne'
    have H := volume_lt_of_proper_subset hct (body_chart_compact _) (body_chart_convex _)
      (body_chart_posInterior hn) (Set.preimage_mono hs) hne'
    have Hreal := (ENNReal.toReal_lt_toReal hct.measure_ne_top (body_chart_finite _)).2 H
    exact (ne_of_lt Hreal) hVe
  apply Set.Subset.antisymm hs
  intro x hx
  have hp' := body_plane (optA n) hx
  have H : (fun i : Fin n => x i.succ) ∈ Chart.bary ⁻¹' Body (Fin (n+1)) (optA n) := by
    change Chart.bary (fun i : Fin n => x i.succ) ∈ Body (Fin (n+1)) (optA n)
    rwa [bary_of_plane x hp']
  rw [← hpeq] at H
  change Chart.bary (fun i : Fin n => x i.succ) ∈ T at H
  simpa [bary_of_plane x hp'] using H

#print axioms simplex_shadow_attainment
#print axioms simplex_shadow_equality
#print axioms simplex_shadow_upper
#print axioms tetrahedral_counterexample
end SimplexShadow
