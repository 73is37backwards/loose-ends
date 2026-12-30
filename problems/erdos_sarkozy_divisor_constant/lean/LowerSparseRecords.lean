module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem sparse_records {A:Set ℕ} (hA:Tendsto (H A) atTop atTop)
    (hlarge:∃ᶠ n in atTop,sqrt (ell n)<log (H A n)) :
    ∃ᶠ y in atTop,sqrt (ell y)/2<log (H A y) ∧
      ∀ x≥y,densityRatio A x≤2*densityRatio A y := by
  have he : ∀ᶠ n in atTop,0<densityRatio A n ∧ densityRatio A n≤2 ∧ 0<ell n :=
    (densityRatio_bound hA |>.and ((logH_top hA).eventually_gt_atTop 0) |>.and (ell_top.eventually_gt_atTop 0)).mono
      (fun _ H=>⟨div_pos H.1.2 H.2,H.1.1.2,H.2⟩)
  have he' : ∀ᶠ n in atTop,2≤n := eventually_ge_atTop 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and he')
  rw [frequently_atTop] at hlarge ⊢
  intro k
  obtain ⟨z,hz,hzlarge⟩ := hlarge (max N k)
  let S : Set ℝ := {r | ∃ n≥z,r=densityRatio A n}
  have hS : S.Nonempty := ⟨densityRatio A z,z,le_rfl,rfl⟩
  have hSbdd : BddAbove S := ⟨2,fun r hr=>by obtain ⟨n,hn,rfl⟩ := hr; exact (hN n ((le_max_left N k).trans (hz.trans hn))).1.2.1⟩
  let δ := sSup S
  have hzN : N≤z := (le_max_left _ _).trans hz
  have hzpos := (hN z hzN).1.1
  have hzδ : densityRatio A z≤δ := le_csSup hSbdd ⟨z,le_rfl,rfl⟩
  have hδ : 0<δ := hzpos.trans_le hzδ
  obtain ⟨r,hr,hrδ⟩ := exists_lt_of_lt_csSup hS (show δ/2<δ by linarith)
  obtain ⟨y,hy,rfl⟩ := hr
  have hyN : N≤y := hzN.trans hy
  have hly := (hN y hyN).1.2.2
  have hlz := (hN z hzN).1.2.2
  have hz2 := (hN z hzN).2
  have hlell : ell z≤ell y := by
    have H := Real.log_le_log (show (0:ℝ)<z by exact_mod_cast (show 0<z by omega)) (show (z:ℝ)≤y by exact_mod_cast hy)
    exact Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1<z by omega))) H
  have hratio : sqrt (ell z)/(ell z)<2*densityRatio A y := by
    have H := div_lt_div_of_pos_right hzlarge hlz
    change sqrt (ell z)/ell z<densityRatio A z at H
    linarith
  have hsq : sqrt (ell y)>0 := sqrt_pos.2 hly
  have hsz : sqrt (ell z)>0 := sqrt_pos.2 hlz
  have hss := Real.sqrt_le_sqrt hlell
  have hE : sqrt (ell y)/ell y≤sqrt (ell z)/ell z := by
    have hyE : sqrt (ell y)/ell y=1/sqrt (ell y) := by
      field_simp [hly.ne',hsq.ne']; exact Real.sq_sqrt hly.le
    have hzE : sqrt (ell z)/ell z=1/sqrt (ell z) := by
      field_simp [hlz.ne',hsz.ne']; exact Real.sq_sqrt hlz.le
    rw [hyE,hzE]
    exact one_div_le_one_div_of_le hsz hss
  refine ⟨y,(le_max_right N k).trans (hz.trans hy),?_,?_⟩
  · have H := hE.trans_lt hratio
    unfold densityRatio at H
    have J := (div_lt_div_iff_of_pos_right hly).mp (by rwa [←mul_div_assoc] at H)
    linarith
  · intro x hx
    have H : densityRatio A x≤δ := le_csSup hSbdd ⟨x,hy.trans hx,rfl⟩
    linarith

end ErdosSarkozySharp
