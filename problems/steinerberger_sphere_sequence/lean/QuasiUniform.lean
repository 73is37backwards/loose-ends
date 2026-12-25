module

public import problems.steinerberger_sphere_sequence.lean.FaceSeparation
public import problems.steinerberger_sphere_sequence.lean.SphereCells
public import problems.steinerberger_sphere_sequence.lean.EnergySum
public import Mathlib.Data.Nat.Log

@[expose] public section


noncomputable section
namespace SphereSequence
open CubeCharts Set Metric MeasureTheory GridCells SphereCells
open scoped ENNReal NNReal

lemma sigma_ball_positive (x:Sphere3) {r:ℝ} (hr:0<r) : 0<sigma (ball x r) := by
  let t:=min 1 (r/2)
  have ht:0<t:=lt_min (by norm_num) (by linarith)
  have ht2:t≤2:=(min_le_left _ _).trans (by norm_num)
  have htr:t<r:=(min_le_right _ _).trans_lt (by linarith)
  have H := BlockCount.sphere_cap_exact E3 (by simp [E3]) x ht.le ht2
  rw [←sigma_eq_sphereProb] at H
  have Hp:0<sigma (closedBall x t) := by
    by_contra! h
    have he:=le_antisymm h bot_le
    have H':sigma.real (closedBall x t)=0 := by simp [measureReal_def,he]
    rw [H'] at H
    nlinarith [sq_pos_of_pos ht]
  exact Hp.trans_le (measure_mono (closedBall_subset_ball htr))

lemma sigma_closed_full (B:Set Sphere3) (hB:IsClosed B) (hfull:sigma Bᶜ=0) : B=univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have hc:IsOpen Bᶜ:=hB.isOpen_compl
  obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.mp hc x hx
  have Hp:=sigma_ball_positive x hr
  have H:=measure_mono (μ:=sigma) hsub
  rw [hfull] at H
  exact (not_le_of_gt Hp) H

lemma sphere_block_cover (m:ℕ) {L:ℝ} (hL:1≤L)
    (hLip:∀ j p q, p∈CubeCharts.square → q∈CubeCharts.square → ‖chart j p-chart j q‖≤L*‖p-q‖)
    (x:Sphere3) : ∃ k<6*4^(m+1), dist x (point k)≤2*L*mesh (2^m) := by
  classical
  let M:=6*4^(m+1)
  let U:=⋃ k∈Finset.range M, closedBall (point k) (2*L*mesh (2^m))
  have hU:IsClosed U:=isClosed_biUnion_finset (fun k _=>isClosed_closedBall)
  have Hcell (i:SphereCellIdx (2^m)) : imageCell (2^m) i ⊆ U := by
    have hcard:=GridDigital.samples_card 0 m i.2
    obtain ⟨k,hk⟩:=(Finset.card_pos.mp (by rw [hcard]; norm_num : 0<(GridDigital.samples 0 m i.2).card))
    obtain ⟨hkM,hs⟩:=(GridDigital.mem_samples 0 m k i.2).mp hk
    simp only [zero_mul,zero_add] at hs
    intro y hy
    have hdist:=imageCell_contain (2^m) i (show 0≤L by linarith) hLip hy
    have hdist' := imageCell_contain (2^m) i (show 0≤L by linarith) hLip
      (show sphereChart i.1 (parameterReal k)∈imageCell (2^m) i from ⟨_,hs,rfl⟩)
    have hp : point (6*k+i.1.val)=sphereChart i.1 (parameterReal k) := point_index k i.1
    have H:=dist_triangle y (center (2^m) i) (point (6*k+i.1.val))
    rw [mem_closedBall] at hdist hdist'
    rw [hp,dist_comm (center (2^m) i)] at H
    apply Set.mem_iUnion.mpr
    refine ⟨6*k+i.1.val,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by dsimp [M]; omega),?_⟩⟩
    rw [mem_closedBall,hp]
    linarith only [H,hdist,hdist']
  have hfull:sigma Uᶜ=0 := by
    rw [←sigma_partition (2^m) (by positivity),←Measure.sum_fintype,Measure.sum_apply _ hU.isOpen_compl.measurableSet,tsum_fintype]
    apply Finset.sum_eq_zero
    intro i _
    rw [Measure.restrict_apply hU.isOpen_compl.measurableSet]
    have h : Uᶜ ∩ imageCell (2^m) i=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hy.1 (Hcell i hy.2)
    rw [h,measure_empty]
  have he:=sigma_closed_full U hU hfull
  have hx:x∈U:=by rw [he];trivial
  obtain ⟨k,hk⟩:=Set.mem_iUnion.mp hx
  obtain ⟨hk,hxk⟩:=Set.mem_iUnion.mp hk
  exact ⟨k,Finset.mem_range.mp hk,hxk⟩

lemma prefix_scale (N:ℕ) : ∃ m:ℕ, N≤6*4^(m+1) ∧ (m=0 ∨ 6*4^m<N) := by
  have ex : ∃ m:ℕ,N≤6*4^(m+1) := by
    have H:=Nat.lt_pow_succ_log_self (by norm_num:1<4) N
    exact ⟨Nat.log 4 N,by omega⟩
  let m:=Nat.find ex
  refine ⟨m,Nat.find_spec ex,?_⟩
  by_cases hm:m=0
  · exact Or.inl hm
  · right
    by_contra! h
    have H: m≤m-1 := Nat.find_min' ex (show N≤6*4^((m-1)+1) from by rwa [show m-1+1=m by omega])
    omega

lemma real_pow_four (m:ℕ) : ((4^m:ℕ):ℝ)=((2^m:ℕ):ℝ)^2 := by
  push_cast
  rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,mul_comm]

lemma dist_sphere_le_two (x y:Sphere3) : dist x y≤2 := by
  change ‖(x:E3)-(y:E3)‖≤2
  have H:=norm_sub_le (x:E3) (y:E3)
  rw [sphere_norm,sphere_norm] at H
  norm_num at H;exact H

/-- The same explicit sequence is uniformly separated and has uniformly bounded
 covering radius at every prefix, not merely at its complete grids. -/
theorem quasi_uniform_prefixes : ∃ c C:ℝ, 0<c ∧ 0<C ∧ ∀ N:ℕ, 0<N →
    (∀ a b:ℕ, a<N → b<N → a≠b → c/Real.sqrt N≤dist (point a) (point b)) ∧
    (∀ x:Sphere3, ∃ k<N, dist x (point k)≤C/Real.sqrt N) := by
  obtain ⟨K,hK,hSep⟩:=sphere_block_separation
  obtain ⟨L,hL,hLip⟩:=chart_lipschitz
  refine ⟨1/(18*K),20*L,by positivity,by positivity,?_⟩
  intro N hN
  obtain ⟨m,hm,hprev⟩:=prefix_scale N
  have hNr : 0<(N:ℝ):=by exact_mod_cast hN
  have hS:0<Real.sqrt N:=Real.sqrt_pos.mpr hNr
  have hms : (N:ℝ)≤6*(((4^(m+1):ℕ):ℝ)) := by exact_mod_cast hm
  constructor
  · intro a b ha hb hne
    have H:=hSep m a b (ha.trans_le hm) (hb.trans_le hm) hne
    have hpow : (((2^m:ℕ):ℝ))≤Real.sqrt N := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hNr.le,←real_pow_four]
      rcases hprev with hzero|hprev
      · rw [hzero]; norm_num; exact_mod_cast hN
      · exact_mod_cast (show 4^m≤N by omega)
    have hh : 1/(18*K)/Real.sqrt N≤1/(18*K*((2^m:ℕ):ℝ)) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by positivity)
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    exact hh.trans H
  · intro x
    by_cases hzero:m=0
    · refine ⟨0,hN,?_⟩
      have hn24:(N:ℝ)≤24:=by rw [hzero] at hms; norm_num at hms; exact_mod_cast hms
      have hs5:Real.sqrt N≤5 := by apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp; rw [Real.sq_sqrt hNr.le]; linarith
      apply (dist_sphere_le_two x (point 0)).trans
      apply (le_div_iff₀ hS).mpr
      nlinarith only [hs5,hL]
    · have hprev':6*4^m<N:=hprev.resolve_left hzero
      have hm1:m-1+1=m:=by omega
      obtain ⟨k,hk,hx⟩:=sphere_block_cover (m-1) hL hLip x
      rw [hm1] at hk
      refine ⟨k,hk.trans hprev',hx.trans ?_⟩
      have hpow:Real.sqrt N≤10*((2^(m-1):ℕ):ℝ) := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt hNr.le,mul_pow,←real_pow_four]
        have hcast : ((4^(m+1):ℕ):ℝ)=16*((4^(m-1):ℕ):ℝ) := by
          rw [show m+1=m-1+2 by omega,pow_add]; norm_num [mul_comm]
        rw [hcast] at hms
        nlinarith only [hms,show 0≤((4^(m-1):ℕ):ℝ) by positivity]
      unfold mesh
      apply (le_div_iff₀ hS).mpr
      have hD:0<((2^(m-1):ℕ):ℝ) := by positivity
      apply (mul_le_mul_iff_right₀ hD).mp
      have H:=mul_le_mul_of_nonneg_left hpow (show 0≤2*L by positivity)
      field_simp
      linarith

end SphereSequence
#print axioms SphereSequence.sphere_block_cover

#print axioms SphereSequence.quasi_uniform_prefixes
