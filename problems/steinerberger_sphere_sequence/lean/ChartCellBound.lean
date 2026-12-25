module

public import problems.steinerberger_sphere_sequence.lean.ChartPointwise

@[expose] public section


noncomputable section
namespace SphereSequence
open Set MeasureTheory Metric
open scoped ENNReal NNReal

lemma reflect_closedCell {n:ℕ} (i:GridCells.CellIdx n) {u:P} (hu:u∈GridCells.closedCell n i) :
    reflectParam (GridCells.midpoint n i) u∈GridCells.closedCell n i := by
  have H₁:=GridCells.middle_eq i.1
  have H₂:=GridCells.middle_eq i.2
  rcases hu with ⟨hl,hh⟩
  change GridCells.lo i.1≤u.1 ∧ u.1≤GridCells.hi i.1 at hl
  change GridCells.lo i.2≤u.2 ∧ u.2≤GridCells.hi i.2 at hh
  change (GridCells.lo i.1≤GridCells.middle i.1+(GridCells.middle i.1-u.1) ∧
    GridCells.middle i.1+(GridCells.middle i.1-u.1)≤GridCells.hi i.1) ∧
    (GridCells.lo i.2≤GridCells.middle i.2+(GridCells.middle i.2-u.2) ∧
    GridCells.middle i.2+(GridCells.middle i.2-u.2)≤GridCells.hi i.2)
  exact ⟨⟨by linarith [hl.2],by linarith [hl.1]⟩,⟨by linarith [hh.2],by linarith [hh.1]⟩⟩

lemma mesh_le_one {n:ℕ} (hn:0<n) : GridCells.mesh n≤1 := by
  unfold GridCells.mesh
  apply (div_le_iff₀ (by exact_mod_cast hn:0<(n:ℝ))).mpr
  have H: (1:ℝ)≤n := by exact_mod_cast hn
  linarith

lemma cell_center_sphere (n:ℕ) (i:GridCells.CellIdx n) : GridCells.midpoint n i∈CubeCharts.square :=
  GridCells.closedCell_subset_square n i (GridCells.cell_subset_closed n i (GridCells.midpoint_mem_cell n i))

lemma distance_chart_center {L:ℝ} (hL:1≤L)
    (hLip:∀ j p q, p∈CubeCharts.square → q∈CubeCharts.square → ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤L*‖p-q‖)
    {n:ℕ} (hn:0<n) (j:Fin 6) (i:GridCells.CellIdx n) {u:P} (hu:u∈GridCells.closedCell n i) :
    dist (chartSphere j u) (chartSphere j (GridCells.midpoint n i))≤L*GridCells.mesh n := by
  have H:=hLip j u (GridCells.midpoint n i) (GridCells.closedCell_subset_square n i hu) (cell_center_sphere n i)
  have K:=GridCells.closedCell_midpoint_dist n i hu
  have hpos:=GridCells.mesh_pos hn
  change ‖CubeCharts.chart j u-CubeCharts.chart j (GridCells.midpoint n i)‖≤_
  exact H.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

lemma near_cross_bound (α:ℝ) (ha:0<α) {L:ℝ} (hL:1≤L)
    (hLip:∀ j p q, p∈CubeCharts.square → q∈CubeCharts.square → ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤L*‖p-q‖)
    {n:ℕ} (hn:0<n) (j k:Fin 6) (i l:GridCells.CellIdx n)
    (μ ν:Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ u ∂μ,u∈GridCells.closedCell n i) (hν:∀ᵐ v ∂ν,v∈GridCells.closedCell n l)
    (hr:dist (chartSphere j (GridCells.midpoint n i)) (chartSphere k (GridCells.midpoint n l))≤16*L*GridCells.mesh n) :
    |crossEnergy α (μ.map (chartSphere j)) (ν.map (chartSphere k))|≤(18*L)^α*(GridCells.mesh n)^α := by
  have hmesh:=GridCells.mesh_pos hn
  rw [crossEnergy_map α ha.le (chartSphere_measurable j) (chartSphere_measurable k) μ ν,←Real.norm_eq_abs]
  have hAE : ∀ᵐ z ∂μ.prod ν, ‖chartKernel α (chartSphere j) (chartSphere k) z‖≤(18*L)^α*(GridCells.mesh n)^α := by
    have H : ∀ᵐ z ∂μ.prod ν,z∈GridCells.closedCell n i ×ˢ GridCells.closedCell n l :=
      (Measure.ae_prod_mem_iff_ae_ae_mem ((GridCells.closedCell_measurable n i).prod (GridCells.closedCell_measurable n l))).mpr <| by
        filter_upwards [hμ] with u hu
        filter_upwards [hν] with v hv
        exact ⟨hu,hv⟩
    filter_upwards [H] with z hz
    have h₁:=distance_chart_center hL hLip hn j i hz.1
    have h₂:=distance_chart_center hL hLip hn k l hz.2
    have hD:dist (chartSphere j z.1) (chartSphere k z.2) ≤ (18*L)*GridCells.mesh n := by
      have T₁:=dist_triangle (chartSphere j z.1) (chartSphere j (GridCells.midpoint n i)) (chartSphere k z.2)
      have T₂:=dist_triangle (chartSphere j (GridCells.midpoint n i)) (chartSphere k (GridCells.midpoint n l)) (chartSphere k z.2)
      rw [dist_comm (chartSphere k (GridCells.midpoint n l))] at T₂
      linarith
    rw [chartKernel,Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _),←Real.mul_rpow (by positivity) hmesh.le]
    exact Real.rpow_le_rpow dist_nonneg hD ha.le
  simpa using norm_integral_le_of_norm_le_const hAE

lemma far_symCentered_bound (α:ℝ) {B L:ℝ} (hL:1≤L)
    (hLip:∀ j p q, p∈CubeCharts.square → q∈CubeCharts.square → ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤L*‖p-q‖)
    (hMid:∀ j c a, c∈CubeCharts.square → c+a∈CubeCharts.square → c-a∈CubeCharts.square →
      ‖(1/2:ℝ) • (CubeCharts.chart j (c+a)+CubeCharts.chart j (c-a))-CubeCharts.chart j c‖≤L*‖a‖^2)
    (hpair:∀ (z e d f g:E3) (r h K:ℝ), ‖z‖=r → 0<r → r≤2 → 0<h → h≤1 → 1≤K →
      16*K*h<r → ‖e‖≤K*h^2 → ‖f‖≤K*h^2 → ‖d‖≤K*h → ‖g‖≤K*h →
      |symDiff e d (symDiff f g (powerNorm α)) z| ≤ B*K^4*h^4*r^(α-4))
    {n:ℕ} (hn:0<n) (j k:Fin 6) (i l:GridCells.CellIdx n)
    (hr:16*L*GridCells.mesh n<dist (chartSphere j (GridCells.midpoint n i)) (chartSphere k (GridCells.midpoint n l)))
    {u v:P} (hu:u∈GridCells.closedCell n i) (hv:v∈GridCells.closedCell n l) :
    |symCentered α (chartSphere j) (chartSphere k) (GridCells.midpoint n i) (GridCells.midpoint n l)
      (reflectParam (GridCells.midpoint n i)) (reflectParam (GridCells.midpoint n l)) (u,v)| ≤
      B*L^4*(GridCells.mesh n)^4*(dist (chartSphere j (GridCells.midpoint n i)) (chartSphere k (GridCells.midpoint n l)))^(α-4) := by
  let c:=GridCells.midpoint n i
  let d:=GridCells.midpoint n l
  let a:=CubeCharts.chart j c-CubeCharts.chart k d
  let e:=(1/2:ℝ) • (CubeCharts.chart j u+CubeCharts.chart j (reflectParam c u))-CubeCharts.chart j c
  let x:=(1/2:ℝ) • (CubeCharts.chart j u-CubeCharts.chart j (reflectParam c u))
  let f:=CubeCharts.chart k d-(1/2:ℝ) • (CubeCharts.chart k v+CubeCharts.chart k (reflectParam d v))
  let y:=(1/2:ℝ) • (CubeCharts.chart k (reflectParam d v)-CubeCharts.chart k v)
  let r:=‖a‖
  let h:=GridCells.mesh n
  have hh:0<h:=GridCells.mesh_pos hn
  change 16*L*h<r at hr
  have hr0:0<r := lt_of_le_of_lt (by positivity) hr
  have hr2:r≤2 := by
    dsimp [r,a]
    have H:=norm_sub_le (CubeCharts.chart j c) (CubeCharts.chart k d)
    rw [CubeCharts.chart_norm,CubeCharts.chart_norm] at H
    norm_num at H; exact H
  have h₁:=reflected_chart_displacement hL hh.le hLip hMid j c u (cell_center_sphere n i)
    (GridCells.closedCell_subset_square n i hu) (GridCells.closedCell_subset_square n i (reflect_closedCell i hu))
    (by have H:=GridCells.closedCell_midpoint_dist n i hu; dsimp [h,c]; linarith)
  have h₂:=reflected_chart_displacement hL hh.le hLip hMid k d v (cell_center_sphere n l)
    (GridCells.closedCell_subset_square n l hv) (GridCells.closedCell_subset_square n l (reflect_closedCell l hv))
    (by have H:=GridCells.closedCell_midpoint_dist n l hv; dsimp [h,d]; linarith)
  have he:‖e‖≤L*h^2:=h₁.1
  have hx:‖x‖≤L*h:=h₁.2
  have hf:‖f‖≤L*h^2 := by dsimp [f]; rw [norm_sub_rev]; exact h₂.1
  have hy:‖y‖≤L*h := by dsimp [y]; rw [norm_smul,norm_sub_rev,←norm_smul]; exact h₂.2
  rw [symCentered_eq_symDiff]
  change |symDiff e x (symDiff f y (powerNorm α)) a|≤B*L^4*h^4*r^(α-4)
  exact hpair a e x f y r h L rfl hr0 hr2 hh (mesh_le_one hn) hL hr he hf hx hy

/-- Actual near/far cell interactions between the two symmetric parameter laws
    in each cell. The factor h^4/36 is exactly the product of the two cell
    weights in the normalized spherical measure. Constants are uniform in the
    mesh, block, charts, and the particular symmetric probability measures. -/
theorem chart_weighted_pair_bound (α:ℝ) (ha:0<α) : ∃ L C:ℝ, 1≤L ∧ 0≤C ∧
    (∀ j p q, p∈CubeCharts.square → q∈CubeCharts.square → ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤L*‖p-q‖) ∧
    ∀ (n:ℕ) (_hn:0<n) (j k:Fin 6) (i l:GridCells.CellIdx n)
      (μ μ' ν ν':Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
      μ.map (reflectParam (GridCells.midpoint n i))=μ → μ'.map (reflectParam (GridCells.midpoint n i))=μ' →
      ν.map (reflectParam (GridCells.midpoint n l))=ν → ν'.map (reflectParam (GridCells.midpoint n l))=ν' →
      (∀ᵐ u ∂μ,u∈GridCells.closedCell n i) → (∀ᵐ u ∂μ',u∈GridCells.closedCell n i) →
      (∀ᵐ v ∂ν,v∈GridCells.closedCell n l) → (∀ᵐ v ∂ν',v∈GridCells.closedCell n l) →
      let h:=GridCells.mesh n
      let r:=dist (chartSphere j (GridCells.midpoint n i)) (chartSphere k (GridCells.midpoint n l))
      let E:=((h^2/6)^2)*mixedEnergy α (μ.map (chartSphere j)) (μ'.map (chartSphere j)) (ν.map (chartSphere k)) (ν'.map (chartSphere k))
      (r≤16*L*h → |E|≤C*h^(4+α)) ∧ (16*L*h<r → |E|≤C*h^8*r^(α-4)) := by
  obtain ⟨L₁,hL₁,hLip⟩:=CubeCharts.chart_lipschitz
  obtain ⟨L₂,hL₂,hMid⟩:=CubeCharts.chart_midpoint
  obtain ⟨B,hB,hpair⟩:=pair_power_bound (E:=E3) α
  let L:=max L₁ L₂
  have hL:1≤L:=hL₁.trans (le_max_left _ _)
  have hLip' (j:Fin 6) (p q:P) (hp:p∈CubeCharts.square) (hq:q∈CubeCharts.square) :=
    (hLip j p q hp hq).trans (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (norm_nonneg _))
  have hMid' (j:Fin 6) (c a:P) (hc:c∈CubeCharts.square) (hp:c+a∈CubeCharts.square) (hm:c-a∈CubeCharts.square) :=
    (hMid j c a hc hp hm).trans (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (sq_nonneg _))
  let C:=4*((18*L)^α+B*L^4)
  have hL0:0≤L:=by linarith
  have hC:0≤C:=by dsimp [C]; positivity
  refine ⟨L,C,hL,hC,hLip',?_⟩
  intro n hn j k i l μ μ' ν ν' _ _ _ _ hμ hμ' hν hν' hμU hμ'U hνV hν'V
  dsimp only
  let h:=GridCells.mesh n
  let r:=dist (chartSphere j (GridCells.midpoint n i)) (chartSphere k (GridCells.midpoint n l))
  let E:=mixedEnergy α (μ.map (chartSphere j)) (μ'.map (chartSphere j)) (ν.map (chartSphere k)) (ν'.map (chartSphere k))
  change (r≤16*L*h → |(h^2/6)^2*E|≤C*h^(4+α)) ∧ (16*L*h<r → |(h^2/6)^2*E|≤C*h^8*r^(α-4))
  have hh:0<h:=GridCells.mesh_pos hn
  have hweight:(h^2/6)^2≤h^4:=by nlinarith [sq_nonneg (h^2)]
  constructor
  · intro hr
    have b₁:=near_cross_bound α ha hL hLip' hn j k i l μ ν hμU hνV hr
    have b₂:=near_cross_bound α ha hL hLip' hn j k i l μ ν' hμU hν'V hr
    have b₃:=near_cross_bound α ha hL hLip' hn j k i l μ' ν hμ'U hνV hr
    have b₄:=near_cross_bound α ha hL hLip' hn j k i l μ' ν' hμ'U hν'V hr
    have H:|E|≤4*(18*L)^α*h^α := by
      dsimp [E,mixedEnergy]; rw [abs_le] at b₁ b₂ b₃ b₄ ⊢; dsimp [h]; constructor <;> linarith
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ h^4*(4*(18*L)^α*h^α) := mul_le_mul hweight H (abs_nonneg _) (by positivity)
      _ = 4*(18*L)^α*h^(4+α) := by
        rw [Real.rpow_add hh,show h^(4:ℝ)=h^4 by norm_num]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [mul_nonneg hB (show 0≤L^4 by positivity)]) (Real.rpow_nonneg hh.le _)
  · intro hr
    have H := mixed_bound_of_symCentered α ha.le (chartSphere_measurable j) (chartSphere_measurable k)
      μ μ' ν ν' (GridCells.midpoint n i) (GridCells.midpoint n l)
      (reflectParam_measurable _) (reflectParam_measurable _) hμ hμ' hν hν'
      (GridCells.closedCell_measurable n i) (GridCells.closedCell_measurable n l) hμU hμ'U hνV hν'V
      (B:=B*L^4*h^4*r^(α-4)) (by positivity) (fun u hu v hv =>
        far_symCentered_bound α hL hLip' hMid' hpair hn j k i l hr hu hv)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ h^4*(4*(B*L^4*h^4*r^(α-4))) := mul_le_mul hweight H (abs_nonneg _) (by positivity)
      _ = 4*(B*L^4)*h^8*r^(α-4) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith only [Real.rpow_nonneg (show 0≤18*L by positivity) α]

end SphereSequence
#print axioms SphereSequence.chart_weighted_pair_bound
