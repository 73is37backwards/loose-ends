module

public import problems.steinerberger_sphere_sequence.lean.ChartSeparation

@[expose] public section


noncomputable section
namespace SphereSequence
open CubeCharts Set Metric WithLp

lemma chart_primary_abs (j:Fin 6) {p:P} (hp:p∈square) : 1/2≤|chart j p (faceAxis j)| := by
  have h:=L_le_two hp
  have hL:=L_pos p
  have H: (1/2:ℝ)≤1/L p := by apply (le_div_iff₀ hL).mpr; linarith
  fin_cases j <;> simpa [chart,faceAxis,Matrix.cons_val_zero,abs_of_pos hL,abs_neg] using H

lemma chart_gap (j:Fin 6) (i:Fin 3) (hne:i≠faceAxis j) {p:P} (hp:p∈square)
    {δ K:ℝ} (hK:1≤K) (hδ:0≤δ) (hu:δ≤K*(1-|u p|)) (hv:δ≤K*(1-|v p|)) :
    δ/(2*K)≤|chart j p (faceAxis j)|-|chart j p i| := by
  have hK0:0<K:=by linarith
  have hL:=L_pos p
  have HH (z:ℝ) (hz:δ≤K*(1-|z|)) : δ/(2*K)≤1/L p-|z|/L p := by
    rw [←sub_div]
    apply (le_div_iff₀ hL).mpr
    have H₁: δ/(2*K)*L p ≤ δ/(2*K)*2 := mul_le_mul_of_nonneg_left (L_le_two hp) (by positivity)
    have H₂: δ/(2*K)*2=δ/K := by field_simp
    rw [H₂] at H₁
    exact H₁.trans ((div_le_iff₀ hK0).mpr (by linarith))
  have hu' := HH (u p) hu
  have hv' := HH (v p) hv
  fin_cases j <;> fin_cases i <;> simp [chart,faceAxis,Matrix.cons_val_zero,abs_div,abs_of_pos hL,abs_neg] at hne ⊢ <;>
    first | simpa [one_div] using hu' | simpa [one_div] using hv'

lemma coord_difference (x y:E3) (i:Fin 3) : |x i-y i|≤‖x-y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i

lemma different_face_separated {K δ:ℝ} (hK:1≤K) (hδ:0≤δ) (hδ1:δ≤1)
    (hUV:∀ p q, p∈rawSquare → q∈rawSquare → ‖UV p-UV q‖≤K*‖p-q‖)
    {j k:Fin 6} (hne:j≠k) {p q:P} (hp:p∈square) (hq:q∈square)
    (hp1:δ≤p.1) (hp2:p.1≤1-δ) (hp3:δ≤p.2) (hp4:p.2≤1-δ)
    (hq1:δ≤q.1) (hq2:q.1≤1-δ) (hq3:δ≤q.2) (hq4:q.2≤1-δ) :
    δ/(2*K)≤‖chart j p-chart k q‖ := by
  have hK0:0<K:=by linarith
  by_cases ha:faceAxis j=faceAxis k
  · have Hpos : facePositive j ↔ ¬ facePositive k := by
      fin_cases j <;> fin_cases k <;> simp [faceAxis,facePositive] at ha hne ⊢
    have A:=chart_primary_abs j hp
    have B:=chart_primary_abs k hq
    have hgap: (1:ℝ)≤|chart j p (faceAxis j)-chart k q (faceAxis j)| := by
      -- The signed primary coordinates have opposite signs by the chart formula.
      have Hp:=L_pos p
      have Hq:=L_pos q
      have H₁ : facePositive j → 0 < chart j p (faceAxis j) := by
        intro H; fin_cases j <;> simp [chart,faceAxis,facePositive,Matrix.cons_val_zero] at H ⊢ <;> positivity
      have H₂ : ¬facePositive j → chart j p (faceAxis j)<0 := by
        intro H; fin_cases j <;> simp [chart,faceAxis,facePositive,Matrix.cons_val_zero] at H ⊢ <;> positivity
      have H₃ : facePositive k → 0 < chart k q (faceAxis k) := by
        intro H; fin_cases k <;> simp [chart,faceAxis,facePositive,Matrix.cons_val_zero] at H ⊢ <;> positivity
      have H₄ : ¬facePositive k → chart k q (faceAxis k)<0 := by
        intro H; fin_cases k <;> simp [chart,faceAxis,facePositive,Matrix.cons_val_zero] at H ⊢ <;> positivity
      by_cases hj:facePositive j
      · have P:=H₁ hj
        have Q:=H₄ (Hpos.mp hj)
        rw [←ha] at Q B
        rw [abs_of_pos P] at A; rw [abs_of_neg Q] at B
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hk:facePositive k := by by_contra hk; exact hj (Hpos.mpr hk)
        have P:=H₂ hj
        have Q:=H₃ hk
        rw [←ha] at Q B
        rw [abs_of_neg P] at A; rw [abs_of_pos Q] at B
        rw [abs_of_nonpos (by linarith)]; linarith
    have H:=hgap.trans (coord_difference (chart j p) (chart k q) (faceAxis j))
    exact ((div_le_iff₀ (by positivity:0<2*K)).mpr (by linarith)).trans H
  · obtain ⟨hu,hv⟩:=raw_boundary_margin hK hUV hp hδ hp1 hp2 hp3 hp4
    obtain ⟨hu',hv'⟩:=raw_boundary_margin hK hUV hq hδ hq1 hq2 hq3 hq4
    have A:=chart_gap j (faceAxis k) (Ne.symm ha) hp hK hδ hu hv
    have B:=chart_gap k (faceAxis j) ha hq hK hδ hu' hv'
    have C:= (abs_sub_abs_le_abs_sub (chart j p (faceAxis j)) (chart k q (faceAxis j))).trans
      (coord_difference (chart j p) (chart k q) (faceAxis j))
    have D:= (abs_sub_abs_le_abs_sub (chart k q (faceAxis k)) (chart j p (faceAxis k))).trans
      (coord_difference (chart k q) (chart j p) (faceAxis k))
    rw [norm_sub_rev] at D
    linarith only [A,B,C,D]

lemma sphere_block_separation : ∃ K:ℝ, 1≤K ∧
    ∀ m a b:ℕ, a<6*4^(m+1) → b<6*4^(m+1) → a≠b →
      1/(18*K*((2^m:ℕ):ℝ))≤dist (point a) (point b) := by
  obtain ⟨K,hK,hUV⟩:=UV_lipschitz
  refine ⟨K,hK,?_⟩
  intro m a b ha hb hne
  have ha':a/6<4^(m+1):=by omega
  have hb':b/6<4^(m+1):=by omega
  let δ:=1/(3*((2^m:ℕ):ℝ))
  have hδ:0≤δ:=by dsimp [δ];positivity
  have hδ1:δ≤1:=by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    have Hn:0<(2^m:ℕ):=by positivity
    have H:(1:ℝ)≤((2^m:ℕ):ℝ):=by exact_mod_cast Hn
    linarith
  have htarget:1/(18*K*((2^m:ℕ):ℝ))=δ/(6*K):=by dsimp [δ]; field_simp; norm_num
  rw [htarget]
  change δ/(6*K)≤‖chart (face a) (parameterReal (a/6))-chart (face b) (parameterReal (b/6))‖
  by_cases hface:face a=face b
  · have hab:a/6≠b/6 := by
      intro H; have hv:=congrArg Fin.val hface; change a%6=b%6 at hv; omega
    have H:=parameter_prefix_separation m (a/6) (b/6) ha' hb' hab
    have H':=chart_inverse_lipschitz hK hUV (face a) (parameter_mem_square (a/6)) (parameter_mem_square (b/6))
    rw [←hface]
    exact (div_le_iff₀ (by positivity)).mpr (by dsimp [δ] at *; linarith only [H,H'])
  · obtain ⟨hp1,hp2,hp3,hp4⟩:=parameter_prefix_margin m (a/6) ha'
    obtain ⟨hq1,hq2,hq3,hq4⟩:=parameter_prefix_margin m (b/6) hb'
    have H:=different_face_separated hK hδ hδ1 hUV hface (parameter_mem_square (a/6)) (parameter_mem_square (b/6))
      hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
    have hK0:0<K:=by linarith
    exact (div_le_div_of_nonneg_left hδ (by positivity : 0<2*K) (by linarith : 2*K≤6*K)).trans H

end SphereSequence
#print axioms SphereSequence.different_face_separated
#print axioms SphereSequence.sphere_block_separation
