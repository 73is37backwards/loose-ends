module

public import problems.steinerberger_sphere_sequence.lean.PrefixLattice
public import problems.steinerberger_sphere_sequence.lean.CubeDerivative

@[expose] public section


noncomputable section
namespace SphereSequence
open CubeCharts Set Metric WithLp
open scoped ContDiff

lemma UV_smooth : ContDiff ℝ 1 UV := by
  have hU : ContDiff ℝ 1 U := by
    have H : ContDiff ℝ 1 (fun x:ℝ=>2+x^2) := by fun_prop
    have Hs:=H.sqrt (fun x=>by positivity)
    have Hr: ContDiff ℝ 1 (fun x:ℝ=>x/Real.sqrt (2+x^2)) := contDiff_id.div Hs (fun x=>by positivity)
    unfold U
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp Hr))
  have hV : ContDiff ℝ 1 (fun q:P => V q.1 q.2) := by
    have H : ContDiff ℝ 1 (fun q:P=>2+q.1^2) := by fun_prop
    have H' : ContDiff ℝ 1 (fun q:P=>1+q.1^2+q.2^2) := by fun_prop
    have Hs:=H.sqrt (fun q=>by positivity)
    have Hs':=H'.sqrt (fun q=>by positivity)
    unfold V
    exact contDiff_const.add ((Hs.mul contDiff_snd).div (contDiff_const.mul Hs') (fun q=>by positivity))
  exact (hU.comp contDiff_fst).prodMk hV

lemma UV_lipschitz : ∃ K:ℝ, 1≤K ∧ ∀ p q, p∈rawSquare → q∈rawSquare → ‖UV p-UV q‖≤K*‖p-q‖ := by
  have hc : IsCompact rawSquare:=isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ rawSquare:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hD : Continuous (fderiv ℝ UV) := UV_smooth.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩:=hc.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max B 1,le_max_right _ _,?_⟩
  intro p q hp hq
  exact hv.norm_image_sub_le_of_norm_fderiv_le (fun z _=>UV_smooth.contDiffAt.differentiableAt (by norm_num))
    (fun z hz=>(hB z hz).trans (le_max_left _ _)) hq hp

lemma L_le_two {p:P} (hp:p∈square) : L p≤2 := by
  have hu:=pow_le_pow_left₀ (abs_nonneg _) (u_bound hp) 2
  have hv:=pow_le_pow_left₀ (abs_nonneg _) (v_bound hp) 2
  rw [sq_abs] at hu hv
  have hL:=L_sq p
  nlinarith [L_pos p]

lemma base_primary {p:P} (hp:p∈square) : (1/2:ℝ)≤baseChart p 0 := by
  change (1/2:ℝ)≤1/L p
  apply (le_div_iff₀ (L_pos p)).mpr
  linarith [L_le_two hp]

lemma base_norm (p:P) : ‖baseChart p‖=1 := by
  have h := chart_norm 0 p
  simpa [chart,baseChart] using h

lemma base_coord_bound (p:P) (i:Fin 3) : |baseChart p i|≤1 := by
  simpa [Real.norm_eq_abs,base_norm] using (PiLp.norm_apply_le (baseChart p) i)

lemma ratio_lipschitz {a b c d ε:ℝ} (hb:1/2≤b) (hd:1/2≤d) (hc:|c|≤1)
    (hε:0≤ε) (h₁:|a-c|≤ε) (h₂:|b-d|≤ε) : |a/b-c/d|≤6*ε := by
  have hb0:0<b:=by linarith
  have hd0:0<d:=by linarith
  have h : a/b-c/d=(a-c)/b+c*(d-b)/(b*d) := by field_simp [hb0.ne',hd0.ne'];ring
  rw [h]
  have H₁: |(a-c)/b|≤2*ε := by
    rw [abs_div,abs_of_pos hb0]
    apply (div_le_iff₀ hb0).mpr
    nlinarith only [h₁,mul_nonneg hε (show 0≤b-1/2 by linarith)]
  have hbd : 1/4≤b*d := by nlinarith only [mul_nonneg (show 0≤b-1/2 by linarith) (show 0≤d-1/2 by linarith),hb,hd]
  have H₂: |c*(d-b)/(b*d)|≤4*ε := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hb0 hd0),abs_sub_comm d b]
    apply (div_le_iff₀ (mul_pos hb0 hd0)).mpr
    have H:=mul_le_mul hc h₂ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith only [H,mul_nonneg hε (sub_nonneg.mpr hbd)]
  linarith only [abs_add_le ((a-c)/b) (c*(d-b)/(b*d)),H₁,H₂]

lemma uv_base_ratio (p:P) : uv p=(baseChart p 1/baseChart p 0,baseChart p 2/baseChart p 0) := by
  have hL: L p≠0 := (L_pos p).ne'
  unfold uv baseChart
  apply Prod.ext
  · change u p=(u p/L p)/(1/L p); field_simp [hL]
  · change v p=(v p/L p)/(1/L p); field_simp [hL]

lemma uv_inverse_lipschitz {p q:P} (hp:p∈square) (hq:q∈square) :
    ‖uv p-uv q‖≤6*‖baseChart p-baseChart q‖ := by
  let ε:=‖baseChart p-baseChart q‖
  have H (i:Fin 3) : |baseChart p i-baseChart q i|≤ε := by
    simpa [ε,Real.norm_eq_abs] using (PiLp.norm_apply_le (baseChart p-baseChart q) i)
  have hp0:=base_primary hp
  have hq0:=base_primary hq
  rw [uv_base_ratio p,uv_base_ratio q,Prod.norm_def,max_le_iff]
  change |baseChart p 1/baseChart p 0-baseChart q 1/baseChart q 0|≤6*ε ∧
    |baseChart p 2/baseChart p 0-baseChart q 2/baseChart q 0|≤6*ε
  exact ⟨ratio_lipschitz hp0 hq0 (base_coord_bound q 1) (norm_nonneg _) (H 1) (H 0),
    ratio_lipschitz hp0 hq0 (base_coord_bound q 2) (norm_nonneg _) (H 2) (H 0)⟩

lemma chart_inverse_lipschitz {K:ℝ} (hK:1≤K) (hUV:∀ p q, p∈rawSquare → q∈rawSquare → ‖UV p-UV q‖≤K*‖p-q‖)
    (j:Fin 6) {p q:P} (hp:p∈square) (hq:q∈square) : ‖p-q‖≤6*K*‖chart j p-chart j q‖ := by
  have h:=hUV (uv p) (uv q) (uv_mem_raw hp) (uv_mem_raw hq)
  rw [UV_leftInv hp,UV_leftInv hq] at h
  have H:=mul_le_mul_of_nonneg_left (uv_inverse_lipschitz hp hq) (show 0≤K by linarith)
  have hs : ‖baseChart p-baseChart q‖=‖chart j p-chart j q‖ := by
    rw [← chartIso_apply j p,←chartIso_apply j q,←map_sub,(chartIso j).norm_map]
  rw [hs] at H
  linarith only [h,H]

lemma raw_boundary_margin {K δ:ℝ} (_hK:1≤K) (hUV:∀ p q, p∈rawSquare → q∈rawSquare →‖UV p-UV q‖≤K*‖p-q‖)
    {p:P} (hp:p∈square) (hδ:0≤δ) (h₁:δ≤p.1) (h₂:p.1≤1-δ) (h₃:δ≤p.2) (h₄:p.2≤1-δ) :
    δ≤K*(1-|u p|) ∧ δ≤K*(1-|v p|) := by
  have hr:=uv_mem_raw hp
  have hub:=abs_le.mp (u_bound hp)
  have hvb:=abs_le.mp (v_bound hp)
  constructor
  · by_cases hu:0≤u p
    · have hq:(1,v p)∈rawSquare := ⟨by norm_num,hr.2⟩
      have H:=hUV (uv p) (1,v p) hr hq
      rw [UV_leftInv hp] at H
      have H₁: δ≤‖p-UV (1,v p)‖ := by
        rw [Prod.norm_def]
        calc
          δ ≤ |p.1-1| := by rw [abs_of_nonpos (by linarith)]; linarith
          _ ≤ _ := by change |p.1-1|≤max |p.1-U 1| _; rw [U_one]; exact le_max_left _ _
      have H₂: ‖uv p-(1,v p)‖=1-|u p| := by
        rw [Prod.norm_def]; change max |u p-1| |v p-v p|=_
        rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),abs_of_nonpos (by linarith [hub.2]),abs_of_nonneg hu]
        ring
      rw [H₂] at H; exact H₁.trans H
    · have hu':u p<0:=lt_of_not_ge hu
      have hq:((-1:ℝ),v p)∈rawSquare := ⟨by norm_num,hr.2⟩
      have H:=hUV (uv p) ((-1:ℝ),v p) hr hq
      rw [UV_leftInv hp] at H
      have H₁: δ≤‖p-UV ((-1:ℝ),v p)‖ := by
        rw [Prod.norm_def]
        calc
          δ≤|p.1| := le_trans h₁ (le_abs_self _)
          _≤_ := by change |p.1|≤max |p.1-U (-1)| _; rw [U_neg_one,sub_zero]; exact le_max_left _ _
      have H₂: ‖uv p-((-1:ℝ),v p)‖=1-|u p| := by
        rw [Prod.norm_def]; change max |u p-(-1)| |v p-v p|=_
        rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),abs_of_nonneg (by linarith [hub.1]),abs_of_neg hu']
        ring
      rw [H₂] at H; exact H₁.trans H
  · by_cases hv:0≤v p
    · have hq:(u p,1)∈rawSquare := ⟨hr.1,by norm_num⟩
      have H:=hUV (uv p) (u p,1) hr hq
      rw [UV_leftInv hp] at H
      have H₁: δ≤‖p-UV (u p,1)‖ := by
        rw [Prod.norm_def]
        calc
          δ ≤ |p.2-1| := by rw [abs_of_nonpos (by linarith)]; linarith
          _ ≤ _ := by change |p.2-1|≤max _ |p.2-V (u p) 1|; rw [V_one]; exact le_max_right _ _
      have H₂: ‖uv p-(u p,1)‖=1-|v p| := by
        rw [Prod.norm_def]; change max |u p-u p| |v p-1|=_
        rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),abs_of_nonpos (by linarith [hvb.2]),abs_of_nonneg hv]
        ring
      rw [H₂] at H; exact H₁.trans H
    · have hv':v p<0:=lt_of_not_ge hv
      have hq:(u p,(-1:ℝ))∈rawSquare := ⟨hr.1,by norm_num⟩
      have H:=hUV (uv p) (u p,(-1:ℝ)) hr hq
      rw [UV_leftInv hp] at H
      have H₁: δ≤‖p-UV (u p,(-1:ℝ))‖ := by
        rw [Prod.norm_def]
        calc
          δ≤|p.2| := le_trans h₃ (le_abs_self _)
          _≤_ := by change |p.2|≤max _ |p.2-V (u p) (-1)|; rw [V_neg_one,sub_zero]; exact le_max_right _ _
      have H₂: ‖uv p-(u p,(-1:ℝ))‖=1-|v p| := by
        rw [Prod.norm_def]; change max |u p-u p| |v p-(-1)|=_
        rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),abs_of_nonneg (by linarith [hvb.1]),abs_of_neg hv']
        ring
      rw [H₂] at H; exact H₁.trans H

end SphereSequence
#print axioms SphereSequence.chart_inverse_lipschitz
#print axioms SphereSequence.raw_boundary_margin
