module

public import problems.steinerberger_sphere_sequence.lean.CubeCharts

@[expose] public section

noncomputable section
set_option maxHeartbeats 300000
open Set Metric WithLp
open scoped Real Topology ContDiff
namespace SphereSequence.CubeCharts

lemma square_nonempty : square.Nonempty := ⟨(0,0),by norm_num [square]⟩

lemma exists_norm_bound {F : Type*} [NormedAddCommGroup F] (f : P→F)
    (hf : ContinuousOn f square) : ∃ K : ℝ, 1≤K ∧ ∀ p∈square, ‖f p‖≤K := by
  obtain ⟨p,hp,H⟩:=square_compact.exists_isMaxOn square_nonempty hf.norm
  exact ⟨max 1 ‖f p‖,le_max_left _ _,fun q hq=>(H hq).trans (le_max_right _ _)⟩

lemma chart_first_bound (j : Fin 6) : ∃ K : ℝ, 1≤K ∧
    ∀ p q, p∈square → q∈square → ‖chart j p-chart j q‖≤K*‖p-q‖ := by
  obtain ⟨K,hK,H⟩:=exists_norm_bound (fderiv ℝ (chart j)) (fun p hp=>
    ((chart_smooth j hp).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  exact ⟨K,hK,fun p q hp hq=>Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(chart_smooth j hz).differentiableAt (by norm_num)) H square_convex hq hp⟩

lemma chart_fderiv_smooth (j : Fin 6) {p : P} (hp : p∈square) :
    ContDiffAt ℝ 1 (fderiv ℝ (chart j)) p := (chart_smooth j hp).fderiv_right (by norm_num)

lemma chart_second_bound (j : Fin 6) : ∃ K : ℝ, 1≤K ∧
    ∀ p q, p∈square → q∈square → ‖fderiv ℝ (chart j) p-fderiv ℝ (chart j) q‖≤K*‖p-q‖ := by
  let f : P → (P →L[ℝ] E) := fderiv ℝ (chart j)
  have hf (p : P) (hp : p∈square) : ContDiffAt ℝ 1 f p := chart_fderiv_smooth j hp
  have hcont : ContinuousOn (fderiv ℝ f) square := by
    intro p hp
    exact ((hf p hp).continuousAt_fderiv (by norm_num : (1:ℕ∞ω)≠0)).continuousWithinAt
  obtain ⟨K,hK,H⟩:=exists_norm_bound (fderiv ℝ f) hcont
  exact ⟨K,hK,fun p q hp hq=>Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(hf z hz).differentiableAt (by norm_num)) H square_convex hq hp⟩

theorem chart_lipschitz : ∃ K : ℝ, 1≤K ∧ ∀ (j : Fin 6) p q,
    p∈square → q∈square → ‖chart j p-chart j q‖≤K*‖p-q‖ := by
  classical
  choose k hk hb using chart_first_bound
  let K := 1+∑ j, k j
  have hsum : 0≤∑ j, k j := Finset.sum_nonneg (fun j _=>zero_le_one.trans (hk j))
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro j p q hp hq
  have hkj : k j≤∑ j, k j := Finset.single_le_sum (fun j _=>zero_le_one.trans (hk j)) (Finset.mem_univ j)
  exact (hb j p q hp hq).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))

/-- The uniform second derivative bound, expressed as a midpoint difference. -/
lemma chart_midpoint_bound (j : Fin 6) : ∃ K : ℝ, 1≤K ∧ ∀ c a,
    c∈square → c+a∈square → c-a∈square →
    ‖(1/2:ℝ) • (chart j (c+a)+chart j (c-a))-chart j c‖≤K*‖a‖^2 := by
  obtain ⟨K,hK,H⟩:=chart_second_bound j
  refine ⟨K,hK,?_⟩
  intro c a hc hplus hminus
  let f := chart j
  let g : ℝ→E := fun t => (1/2:ℝ) • (f (c+t • a)+f (c-t • a))
  let g' : ℝ→E := fun t => (1/2:ℝ) • ((fderiv ℝ f (c+t • a)-fderiv ℝ f (c-t • a)) a)
  have hsplus (t : ℝ) (ht : t∈Icc 0 1) : c+t • a∈square := by
    have H := square_convex hc hplus (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    convert H using 1; module
  have hsminus (t : ℝ) (ht : t∈Icc 0 1) : c-t • a∈square := by
    have H := square_convex hc hminus (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    convert H using 1; module
  have hD (t : ℝ) (ht : t∈Icc 0 1) : HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    have hp : HasDerivAt (fun t:ℝ=>c+t • a) a t := by simpa using ((hasDerivAt_id t).smul_const a).const_add c
    have hm : HasDerivAt (fun t:ℝ=>c-t • a) (-a) t := by simpa using ((hasDerivAt_id t).smul_const a).const_sub c
    have fp := (chart_smooth j (hsplus t ht)).differentiableAt (by norm_num : (2:ℕ∞ω)≠0)
    have fm := (chart_smooth j (hsminus t ht)).differentiableAt (by norm_num : (2:ℕ∞ω)≠0)
    have Hp := fp.hasFDerivAt.comp_hasDerivAt t hp
    have Hm := fm.hasFDerivAt.comp_hasDerivAt t hm
    have hg := (Hp.add Hm).const_smul (1/2:ℝ)
    apply HasDerivAt.hasDerivWithinAt
    convert hg using 1
    · funext s
      simp [g,f,Function.comp_def,Pi.smul_apply,Pi.add_apply,smul_add]
    · simp [g',f,map_neg,sub_eq_add_neg,smul_add]
  have hb (t : ℝ) (ht : t∈Ico 0 1) : ‖g' t‖≤K*‖a‖^2 := by
    have ht' : t∈Icc 0 1 := ⟨ht.1,ht.2.le⟩
    have HL := H (c+t • a) (c-t • a) (hsplus t ht') (hsminus t ht')
    change ‖fderiv ℝ f (c+t • a)-fderiv ℝ f (c-t • a)‖≤K*‖(c+t • a)-(c-t • a)‖ at HL
    have he : (c+t • a)-(c-t • a)=(2*t) • a := by module
    have ht0 : 0≤t := ht.1
    rw [he,norm_smul,Real.norm_of_nonneg (by positivity : 0≤2*t)] at HL
    have HH : K*(2*t*‖a‖)≤K*(2*‖a‖) := by gcongr; linarith [ht.2]
    unfold g'
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    calc
      _ ≤ (1/2:ℝ)*(‖fderiv ℝ f (c+t • a)-fderiv ℝ f (c-t • a)‖*‖a‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1/2:ℝ)*(K*(2*‖a‖)*‖a‖) := by gcongr; exact HL.trans HH
      _ = _ := by ring
  have hg := norm_image_sub_le_of_norm_deriv_le_segment_01' hD hb
  change ‖g 1-g 0‖≤K*‖a‖^2 at hg
  have hg0 : g 0=f c := by simp [g]; module
  rw [hg0] at hg
  simpa [g,f] using hg

theorem chart_midpoint : ∃ K : ℝ, 1≤K ∧ ∀ (j : Fin 6) c a,
    c∈square → c+a∈square → c-a∈square →
    ‖(1/2:ℝ) • (chart j (c+a)+chart j (c-a))-chart j c‖≤K*‖a‖^2 := by
  classical
  choose k hk hb using chart_midpoint_bound
  let K := 1+∑ j, k j
  have hsum : 0≤∑ j, k j := Finset.sum_nonneg (fun j _=>zero_le_one.trans (hk j))
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro j c a hc hp hm
  have hkj : k j≤∑ j, k j := Finset.single_le_sum (fun j _=>zero_le_one.trans (hk j)) (Finset.mem_univ j)
  exact (hb j c a hc hp hm).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg _))

#print axioms chart_lipschitz
#print axioms chart_midpoint
end SphereSequence.CubeCharts
