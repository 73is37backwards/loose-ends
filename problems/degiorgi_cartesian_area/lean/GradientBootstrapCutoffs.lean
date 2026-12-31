module

public import problems.degiorgi_cartesian_area.lean.GradientBootstrapCalc
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace DeGiorgiCartesian

open Set Metric Filter Topology
open scoped ContDiff
noncomputable section

/-- An actual smooth cutoff, with literal derivatives and a uniform local
support bound on the ball. Derivatives vanish outside the support radius
as well, including at the boundary of the domain. -/
structure LocalNeumannCutoff {n : ℕ} (c x0 : DomainPoint n) (R C : ℝ) where
  χ : DomainPoint n → ℝ
  smooth : ContDiff ℝ ∞ χ
  range : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  oneNear : χ =ᶠ[𝓝 x0] (fun _ => 1)
  normal : ∀ x, dist x c=R → fderiv ℝ χ x (x-c)=0
  localZero : ∀ x ∈ closedBall c R, 2 < dist x x0 →
    χ x=0 ∧ fderiv ℝ χ x=0 ∧ fderiv ℝ (fderiv ℝ χ) x=0
  derivBound : ∀ x ∈ closedBall c R, ‖fderiv ℝ χ x‖≤C ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖≤C

lemma eventually_zero_at_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {z x : E} (b : ContDiffBump z) (hx : b.rOut < dist x z) :
    (b : E → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hc : Continuous (fun y : E => dist y z) := continuous_id.dist continuous_const
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
  exact b.zero_of_le_dist hy.le

lemma zero_derivs_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] (fun _ => 0)) :
    f x=0 ∧ fderiv ℝ f x=0 ∧ fderiv ℝ (fderiv ℝ f) x=0 := by
  have hd : fderiv ℝ f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simpa using hy.fderiv_eq (𝕜 := ℝ)
  exact ⟨h.eq_of_nhds,hd.eq_of_nhds,by simpa using hd.fderiv_eq (𝕜 := ℝ)⟩

/-- Uniform global C² bounds for a fixed standard smooth bump, by compactness
and local constancy off its support. -/
theorem bump_global_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : ContDiffBump (0:E)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖fderiv ℝ (b:E→ℝ) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (b:E→ℝ)) x‖ ≤ C := by
  have hs : ContDiff ℝ 2 (b:E→ℝ) := b.contDiff
  have h1 : ContDiff ℝ 1 (fderiv ℝ (b:E→ℝ)) := hs.fderiv_right (by norm_num)
  have hc1 : Continuous (fun x => ‖fderiv ℝ (b:E→ℝ) x‖) := h1.continuous.norm
  have hc2 : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ (b:E→ℝ)) x‖) :=
    (h1.continuous_fderiv (by norm_num)).norm
  have hk : IsCompact (closedBall (0:E) b.rOut) := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := hk.bddAbove_image hc1.continuousOn
  obtain ⟨B,hB⟩ := hk.bddAbove_image hc2.continuousOn
  let C := max 1 (max A B)
  refine ⟨C,le_max_left _ _,?_⟩
  intro x
  by_cases hx : x ∈ closedBall (0:E) b.rOut
  · exact ⟨(hA (mem_image_of_mem _ hx)).trans ((le_max_left A B).trans (le_max_right _ _)),
      (hB (mem_image_of_mem _ hx)).trans ((le_max_right A B).trans (le_max_right _ _))⟩
  · have hh : b.rOut < dist x 0 := lt_of_not_ge (by simpa [mem_closedBall] using hx)
    obtain ⟨_,hD,hDD⟩ := zero_derivs_near (eventually_zero_at_far b hh)
    simp only [hD,hDD,ContinuousLinearMap.opNorm_zero]
    exact ⟨(zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _),(zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)⟩

lemma collarTau_uniform {n : ℕ} : ∃ C : ℝ, 1 ≤ C ∧
    ∀ c : DomainPoint n, ∀ R : ℝ, 1 ≤ R → ∀ x ∈ closedBall c R,
      ‖fderiv ℝ (collarTau c R) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (collarTau c R)) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := scaledAround_uniform_bounds (collarTau (0:DomainPoint n) 1)
    ((collarTau_smooth _ _).of_le (by simp))
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro c R hR x hx
  rw [collarTau_scaled c (by linarith : 0 < R)]
  exact ⟨(h c R hR x hx).1.trans (le_max_right _ _),(h c R hR x hx).2.trans (le_max_right _ _)⟩

lemma collarPsi_uniform {n : ℕ} : ∃ C : ℝ, 1 ≤ C ∧
    ∀ c : DomainPoint n, ∀ R : ℝ, 1 ≤ R → ∀ x ∈ closedBall c R,
      ‖fderiv ℝ (collarPsi c R) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (collarPsi c R)) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := scaledAround_uniform_bounds (collarPsi (0:DomainPoint n) 1)
    ((collarPsi_smooth _ _).of_le (by simp))
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro c R hR x hx
  rw [collarPsi_scaled c (by linarith : 0 < R)]
  have he : fderiv ℝ (fun x => c+scaledAround (collarPsi (0:DomainPoint n) 1) c R x) =
      fderiv ℝ (scaledAround (collarPsi (0:DomainPoint n) 1) c R) :=
    funext fun _ => fderiv_const_add c
  rw [he]
  exact ⟨(h c R hR x hx).1.trans (le_max_right _ _),(h c R hR x hx).2.trans (le_max_right _ _)⟩

/-- Uniform first and second derivative norm bounds for a composition with
both factor bounds M≥1. -/
lemma comp_bounds {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Y→Z) (g : E→Y) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) {M : ℝ} (hM : 1≤M)
    (h1 : ‖fderiv ℝ f (g x)‖≤M) (h2 : ‖fderiv ℝ (fderiv ℝ f) (g x)‖≤M)
    (h3 : ‖fderiv ℝ g x‖≤M) (h4 : ‖fderiv ℝ (fderiv ℝ g) x‖≤M) :
    ‖fderiv ℝ (f ∘ g) x‖≤M^2 ∧
    ‖fderiv ℝ (fderiv ℝ (f ∘ g)) x‖≤M^3+M^2 := by
  refine ⟨?_,?_⟩
  · rw [fderiv_comp x (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [pow_two]
      exact mul_le_mul h1 h3 (norm_nonneg _) (by linarith))
  · apply (fderiv₂_comp_norm f g hf hg x).trans
    have hM0 : 0 ≤ M := by linarith
    have ha : ‖fderiv ℝ (fderiv ℝ f) (g x)‖ * ‖fderiv ℝ g x‖^2 ≤ M*M^2 :=
      mul_le_mul h2 (by gcongr) (by positivity) hM0
    have hb := mul_le_mul h1 h4 (ContinuousLinearMap.opNorm_nonneg _) hM0
    nlinarith

/-- The uniform smooth Neumann cutoffs really exist on all large balls,
without invoking a local boundary elliptic estimate. -/
theorem local_neumann_cutoff_exists (n : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ (c : DomainPoint n) (R : ℝ), 1≤R →
     ∀ x0 ∈ closedBall c R, Nonempty (LocalNeumannCutoff c x0 R C) := by
  let a : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let b : ContDiffBump (0:DomainPoint n) := ⟨1/32,1/2,by norm_num,by norm_num⟩
  let d : ContDiffBump (0:DomainPoint n) := ⟨1/32,1/16,by norm_num,by norm_num⟩
  have has : ContDiff ℝ ∞ (a:ℝ→ℝ) := a.contDiff
  have hbs : ContDiff ℝ ∞ (b:DomainPoint n→ℝ) := b.contDiff
  have hds : ContDiff ℝ ∞ (d:DomainPoint n→ℝ) := d.contDiff
  obtain ⟨A,hA,hAa⟩ := bump_global_bounds a
  obtain ⟨B,hB,hBb⟩ := bump_global_bounds b
  obtain ⟨D,hD,hDd⟩ := bump_global_bounds d
  obtain ⟨T,hT,hTt⟩ := collarTau_uniform (n:=n)
  obtain ⟨P,hP,hPp⟩ := collarPsi_uniform (n:=n)
  let M := max A (max B (max D (max T P)))
  let C := 8*M^4
  have hM : 1 ≤ M := hA.trans (le_max_left _ _)
  have hAM : A≤M := le_max_left _ _
  have hBM : B≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D≤M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hTM : T≤M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hPM : P≤M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM14 : M≤M^4 := by simpa using pow_le_pow_right₀ hM (show (1:ℕ)≤4 by decide)
  have hM24 : M^2≤M^4 := pow_le_pow_right₀ hM (by decide)
  have hM34 : M^3≤M^4 := pow_le_pow_right₀ hM (by decide)
  have hMC : M≤C := by dsimp only [C]; linarith
  have hC : 1≤C := hM.trans hMC
  refine ⟨C,hC,?_⟩
  intro c R hR x0 hx0
  have hr : 0<R := by linarith
  by_cases hnear : R-dist x0 c≤1/8
  · let τ := collarTau c R
    let ψ := fun x => collarPsi c R x-collarPsi c R x0
    let α := (a:ℝ→ℝ) ∘ τ
    let β := (b:DomainPoint n→ℝ) ∘ ψ
    let χ := fun x => α x * β x
    have hτσ : ContDiff ℝ ∞ τ := (collarTau_smooth c R).of_le le_top
    have hψσ : ContDiff ℝ ∞ ψ := ((collarPsi_smooth c R).of_le (show (∞ : ℕ∞ω)≤⊤ from le_top)).sub contDiff_const
    have hασ : ContDiff ℝ ∞ α := has.comp hτσ
    have hβσ : ContDiff ℝ ∞ β := hbs.comp hψσ
    have hχσ : ContDiff ℝ ∞ χ := hασ.mul hβσ
    have hτ0 := collarTau_interval hr hx0
    rw [← dist_eq_norm] at hτ0
    have ha0 : τ x0 ∈ ball (0:ℝ) a.rIn := by
      change dist (τ x0) 0 < 1/4
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hτ0.1]
      exact lt_of_le_of_lt (hτ0.2.trans hnear) (by norm_num)
    have hβ0 : ψ x0 ∈ ball (0:DomainPoint n) b.rIn := by
      simp [ψ,b]
    have hα1 : α =ᶠ[𝓝 x0] (fun _ => 1) :=
      (a.eventuallyEq_one_of_mem_ball ha0).comp_tendsto hτσ.continuous.continuousAt
    have hβ1 : β =ᶠ[𝓝 x0] (fun _ => 1) :=
      (b.eventuallyEq_one_of_mem_ball hβ0).comp_tendsto hψσ.continuous.continuousAt
    refine ⟨⟨χ,hχσ,?_,?_,?_,?_,?_⟩⟩
    · intro x
      exact ⟨mul_nonneg a.nonneg b.nonneg,
        (mul_le_mul a.le_one b.le_one b.nonneg zero_le_one).trans_eq (one_mul _)⟩
    · filter_upwards [hα1,hβ1] with x hx hx'
      simp [χ,hx,hx']
    · intro x hx
      have hτx : τ x∈ball (0:ℝ) a.rIn := by
        change dist (τ x) 0 < 1/4
        have h0 : τ x=0 := collarTau_boundary hx
        rw [h0,dist_self]
        norm_num
      have hαx : α =ᶠ[𝓝 x] (fun _ => 1) :=
        (a.eventuallyEq_one_of_mem_ball hτx).comp_tendsto hτσ.continuous.continuousAt
      have hαder : fderiv ℝ α x=0 := by simpa using hαx.fderiv_eq (𝕜:=ℝ)
      have hψder : fderiv ℝ ψ x (x-c)=0 := by
        unfold ψ; rw [fderiv_sub_const]; exact collarPsi_normal_zero c x hr hx
      have hβder : fderiv ℝ β x (x-c)=0 := by
        unfold β
        rw [fderiv_comp x (hbs.differentiable (by simp) _) (hψσ.differentiable (by simp) _)]
        simp [hψder]
      unfold χ
      rw [fderiv_fun_mul (hασ.differentiable (by simp) _) (hβσ.differentiable (by simp) _)]
      simp [hαder,hβder]
    · intro x hx hfar
      have hh : (1/2 < |τ x|) ∨ (1/2 < ‖ψ x‖) := by
        by_contra! h
        have hsup := collar_support_bound hR hx0 hx hnear h.1 h.2
        rw [dist_eq_norm] at hfar
        linarith
      have hz : χ =ᶠ[𝓝 x] (fun _ => 0) := by
        rcases hh with ha | hb
        · have hh : a.rOut < dist (τ x) 0 := by simpa [a,Real.dist_eq] using ha
          have he : α =ᶠ[𝓝 x] (fun _ => 0) :=
            (eventually_zero_at_far a hh).comp_tendsto hτσ.continuous.continuousAt
          filter_upwards [he] with y hy
          simp [χ,hy]
        · have hh : b.rOut < dist (ψ x) 0 := by simpa [b] using hb
          have he : β =ᶠ[𝓝 x] (fun _ => 0) :=
            (eventually_zero_at_far b hh).comp_tendsto hψσ.continuous.continuousAt
          filter_upwards [he] with y hy
          simp [χ,hy]
      exact zero_derivs_near hz
    · intro x hx
      have ht := hTt c R hR x hx
      have hp := hPp c R hR x hx
      have hψ1 : fderiv ℝ ψ = fderiv ℝ (collarPsi c R) :=
        funext fun _ => fderiv_sub_const _
      have hαB := comp_bounds (a:ℝ→ℝ) τ (has.of_le (by simp)) (hτσ.of_le (by simp)) x hM
        ((hAa _).1.trans hAM) ((hAa _).2.trans hAM) (ht.1.trans hTM) (ht.2.trans hTM)
      have hβB := comp_bounds (b:DomainPoint n→ℝ) ψ (hbs.of_le (by simp)) (hψσ.of_le (by simp)) x hM
        ((hBb _).1.trans hBM) ((hBb _).2.trans hBM) (by rw [hψ1]; exact hp.1.trans hPM)
        (by rw [hψ1]; exact hp.2.trans hPM)
      have hα0 : ‖α x‖≤1 := by
        change ‖a (τ x)‖≤1
        rw [Real.norm_eq_abs,abs_of_nonneg a.nonneg]
        exact a.le_one
      have hβ0v : ‖β x‖≤1 := by
        change ‖b (ψ x)‖≤1
        rw [Real.norm_eq_abs,abs_of_nonneg b.nonneg]
        exact b.le_one
      have hD1 := fderiv_mul_norm α β (hασ.differentiable (by simp)) (hβσ.differentiable (by simp)) x
      have hD2 := fderiv₂_mul_norm α β (hασ.of_le (by simp)) (hβσ.of_le (by simp)) x
      have h1 : ‖α x‖*‖fderiv ℝ β x‖ ≤ M^2 := (mul_le_mul hα0 hβB.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖β x‖*‖fderiv ℝ α x‖ ≤ M^2 := (mul_le_mul hβ0v hαB.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h3 : ‖α x‖*‖fderiv ℝ (fderiv ℝ β) x‖ ≤ M^3+M^2 :=
        (mul_le_mul hα0 hβB.2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h4 : ‖β x‖*‖fderiv ℝ (fderiv ℝ α) x‖ ≤ M^3+M^2 :=
        (mul_le_mul hβ0v hαB.2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h5 : 2*‖fderiv ℝ α x‖*‖fderiv ℝ β x‖ ≤ 2*M^2*M^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hαB.1 (by norm_num)) hβB.1 (norm_nonneg _) (by positivity)
      refine ⟨?_,?_⟩
      · change ‖fderiv ℝ (fun y => α y*β y) x‖≤C
        exact hD1.trans (by dsimp only [C]; linarith)
      · change ‖fderiv ℝ (fderiv ℝ (fun y => α y*β y)) x‖≤C
        exact hD2.trans (by dsimp only [C]; linarith)
  · -- Interior: the fixed radius 1/16 bump is separated from the sphere.
    let χ := fun x : DomainPoint n => d (x-x0)
    have hχσ : ContDiff ℝ ∞ χ := hds.comp (contDiff_id.sub contDiff_const)
    have htr : Continuous (fun x : DomainPoint n => x-x0) := continuous_id.sub continuous_const
    have hone : χ =ᶠ[𝓝 x0] (fun _ => 1) :=
      d.eventuallyEq_one.comp_tendsto (show Tendsto (fun x : DomainPoint n => x-x0) (𝓝 x0) (𝓝 0) by
        simpa using htr.continuousAt.tendsto (x:=x0))
    have hz (x : DomainPoint n) (hx : 1/16 < dist x x0) : χ =ᶠ[𝓝 x] (fun _ => 0) := by
      have hh : d.rOut < dist (x-x0) 0 := by simpa [d,dist_eq_norm] using hx
      exact (eventually_zero_at_far d hh).comp_tendsto (continuous_id.sub continuous_const).continuousAt
    refine ⟨⟨χ,hχσ,fun _ => ⟨d.nonneg,d.le_one⟩,hone,?_,?_,?_⟩⟩
    · intro x hx
      have hdist := dist_triangle x x0 c
      have hh : 1/16 < dist x x0 := by linarith
      rw [(zero_derivs_near (hz x hh)).2.1]
      rfl
    · intro x _ hfar
      exact zero_derivs_near (hz x (by linarith))
    · intro x _
      have he : fderiv ℝ χ = fun x => fderiv ℝ (d:DomainPoint n→ℝ) (x-x0) := by
        funext y
        unfold χ
        change fderiv ℝ ((d:DomainPoint n→ℝ) ∘ fun x => x-x0) y = _
        rw [fderiv_comp y (hds.differentiable (by simp) _) (by fun_prop),fderiv_sub_const]
        rw [← show (id : DomainPoint n → DomainPoint n) = (fun x => x) from rfl,fderiv_id]
        simp
      have he2 : fderiv ℝ (fderiv ℝ χ) x = fderiv ℝ (fderiv ℝ (d:DomainPoint n→ℝ)) (x-x0) := by
        rw [he]
        change fderiv ℝ (fderiv ℝ (d:DomainPoint n→ℝ) ∘ fun x => x-x0) x = _
        rw [fderiv_comp x ((hds.fderiv_right (m:=1) (by simp)).differentiable (by norm_num) _) (by fun_prop),fderiv_sub_const]
        rw [← show (id : DomainPoint n → DomainPoint n) = (fun x => x) from rfl,fderiv_id]
        simp
      rw [congrFun he x,he2]
      exact ⟨(hDd _).1.trans (hDM.trans hMC),(hDd _).2.trans (hDM.trans hMC)⟩

end
end DeGiorgiCartesian
