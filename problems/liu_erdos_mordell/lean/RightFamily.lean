module
public import problems.liu_erdos_mordell.lean.Counterexample
set_option warningAsError true
@[expose] public section

namespace LiuGeometry

noncomputable def Cright (t : ℝ) : Point := (1,t)
noncomputable def eright (t : ℝ) : ℝ := 1/(1000*t^2)
noncomputable def Pright (t : ℝ) : Point := (1-eright t/2,t*(1-eright t))
noncomputable def br (t : ℝ) : ℝ := len (Cright t) A
noncomputable def ur (t : ℝ) : ℝ := 2*med A B (Cright t)
noncomputable def vr (t : ℝ) : ℝ := (br t+1)/ur t

theorem right_sides {t : ℝ} (ht : 7≤t) :
    len B (Cright t)=t ∧ br t = Real.sqrt (t^2+1) ∧ ur t=Real.sqrt (t^2+4) ∧ len A B=1 := by
  have ht0 : 0<t := by linarith
  constructor
  · norm_num [len,B,Cright,Real.sqrt_sq_eq_abs,abs_of_pos ht0]
  constructor
  · rw [br,len,A,Cright]
    congr 1
    ring
  constructor
  · have hh := len_sq A (midpoint B (Cright t))
    have hh2 : (ur t)^2=t^2+4 := by
      unfold ur med
      rw [mul_pow,hh]
      simp only [A,B,Cright,midpoint]
      ring
    have hu : 0≤ur t := by unfold ur med; exact mul_nonneg (by norm_num) (len_nonneg _ _)
    have hq : 0≤t^2+4 := by positivity
    nlinarith [Real.sqrt_nonneg (t^2+4),Real.sq_sqrt hq]
  · norm_num [len,A,B]

theorem right_widths {t : ℝ} (ht : 7≤t) :
    t<br t ∧ t<ur t ∧ br t≤t+1/(2*t) ∧ ur t≤t+2/t := by
  have ht0 : 0<t := by linarith
  obtain ⟨_,heb,heu,_⟩ := right_sides ht
  have hb2 : (br t)^2=t^2+1 := by rw [heb,Real.sq_sqrt (by positivity)]
  have hu2 : (ur t)^2=t^2+4 := by rw [heu,Real.sq_sqrt (by positivity)]
  have hb0 : 0≤br t := by rw [heb]; positivity
  have hu0 : 0≤ur t := by rw [heu]; positivity
  have hb' : t<br t := by nlinarith
  have hu' : t<ur t := by nlinarith
  have hbnd : br t-t≤1/(2*t) := by
    apply (le_div_iff₀ (by positivity : 0<2*t)).mpr
    nlinarith [sq_nonneg (br t-t)]
  have hubnd : ur t-t≤2/t := by
    apply (le_div_iff₀ ht0).mpr
    nlinarith [sq_nonneg (ur t-t)]
  exact ⟨hb',hu',by linarith,by linarith⟩

theorem right_exradii_sum {t : ℝ} (ht : 7≤t) :
    exradius B (Cright t) A + exradius (Cright t) A B=br t+1 := by
  have ht0 : 0<t := by linarith
  obtain ⟨hb,_,hbu,huu⟩ := right_widths ht
  have hside := (right_sides ht).1
  have hAB := (right_sides ht).2.2.2
  have hb2 : (br t)^2=t^2+1 := by rw [(right_sides ht).2.1,Real.sq_sqrt (by positivity)]
  have h1 : area B (Cright t) A=t/2 := by norm_num [area,cross,A,B,Cright,abs_of_pos ht0]
  have h2 : area (Cright t) A B=t/2 := by norm_num [area,cross,A,B,Cright,abs_of_pos ht0]
  have hd : br t-t<1 := by
    have hh : (1:ℝ)/(2*t)<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hp : 0<t+1-br t := by linarith
  have hq : 0<t+br t-1 := by linarith
  rw [exradius,exradius,h1,h2,semiperim,semiperim,hAB,hside]
  change t/2/((br t+1+t)/2-br t) + t/2/((1+t+br t)/2-1)=_
  rw [show (br t+1+t)/2-br t=(t+1-br t)/2 by ring,
      show (1+t+br t)/2-1=(t+br t-1)/2 by ring]
  field_simp
  have hz : (br t+1)*(br t^2-t^2-1)=0 := by rw [hb2]; ring
  nlinarith

theorem right_family_rhs {t : ℝ} (ht : 7≤t) :
    2+51/(100*t^2) < ur t/(br t+1)+(br t+1)/ur t := by
  have ht0 : 0<t := by linarith
  obtain ⟨hb,hu,hbu,huu⟩ := right_widths ht
  have hb2 : (br t)^2=t^2+1 := by rw [(right_sides ht).2.1,Real.sq_sqrt (by positivity)]
  have hu2 : (ur t)^2=t^2+4 := by rw [(right_sides ht).2.2.1,Real.sq_sqrt (by positivity)]
  have hs : 0<ur t+br t := by linarith
  have hd : ur t-br t=3/(ur t+br t) := (eq_div_iff hs.ne').mpr (by nlinarith)
  have hdub : ur t-br t<3/(2*t) := by
    rw [hd]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hx : 3/(2*t)≤3/14 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have hw : 11/14<br t+1-ur t := by linarith
  have hw2 : (11/14:ℝ)^2<(br t+1-ur t)^2 := (sq_lt_sq₀ (by norm_num) (by linarith)).mpr hw
  have h1t : 2/t≤(2/49)*t := by
    apply (div_le_iff₀ ht0).mpr
    nlinarith
  have hu' : ur t≤(1+2/49)*t := by linarith
  have h2t : 1+1/(2*t)≤(1/7+1/98)*t := by
    have h1 : (1:ℝ)≤(1/7)*t := by linarith
    have hh : (1:ℝ)/(2*t)≤(1/98)*t := by
      apply (div_le_iff₀ (by positivity : 0<2*t)).mpr
      nlinarith
    linarith
  have hb' : br t+1≤(1+1/7+1/98)*t := by linarith
  have hp : ur t*(br t+1)≤(1+2/49)*(1+1/7+1/98)*t^2 := by
    calc
      _ ≤ ((1+2/49)*t)*((1+1/7+1/98)*t) := mul_le_mul hu' hb' (by linarith) (by positivity)
      _ = _ := by ring
  have hprodpos : 0<ur t*(br t+1) := mul_pos (by linarith) (by linarith)
  have hcoeff : (51/(100*t^2))*(ur t*(br t+1)) < (br t+1-ur t)^2 := by
    calc
      _ ≤ (51/(100*t^2))*((1+2/49)*(1+1/7+1/98)*t^2) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (51/100)*(1+2/49)*(1+1/7+1/98) := by field_simp
      _ < (11/14)^2 := by norm_num
      _ < _ := hw2
  have he : ur t/(br t+1)+(br t+1)/ur t=2+(br t+1-ur t)^2/(ur t*(br t+1)) := by
    have hup : 0<ur t := by linarith
    have hbp : 0<br t+1 := by linarith
    field_simp [hup.ne',hbp.ne']
    ring
  rw [he]
  have hh := (lt_div_iff₀ hprodpos).mpr hcoeff
  linarith

end LiuGeometry

namespace LiuGeometry

theorem right_eps {t : ℝ} (ht : 7≤t) : 0<eright t ∧ eright t<1/100 := by
  have ht0 : 0<t := by linarith
  constructor
  · unfold eright
    positivity
  · unfold eright
    apply (div_lt_iff₀ (by positivity : 0<1000*t^2)).mpr
    nlinarith

theorem right_inside {t : ℝ} (ht : 7≤t) : Interior A B (Cright t) (Pright t) := by
  obtain ⟨hp,hq⟩ := right_eps ht
  refine ⟨eright t/2,eright t/2,1-eright t,by positivity,by positivity,by linarith,by ring,?_⟩
  apply Prod.ext <;> simp only [A,B,Cright,Pright] <;> ring

theorem right_family_left {t : ℝ} (ht : 7≤t) :
    ratio A B (Cright t) (Pright t) < 2+51/(100*t^2) := by
  have ht0 : 0<t := by linarith
  obtain ⟨hp,hq⟩ := right_eps ht
  obtain ⟨hb,hu,hbub,huub⟩ := right_widths ht
  have hxA : 0≤1-eright t/2 := by linarith
  have hxxA : 1-eright t/2≤1 := by linarith
  have hy : 0≤t*(1-eright t) := mul_nonneg ht0.le (by linarith)
  have hyy : t*(1-eright t)≤t := by nlinarith
  have hPA : len (Pright t) A ≤ br t := by
    rw [(right_sides ht).2.1,len]
    apply Real.sqrt_le_sqrt
    change (1-eright t/2-0)^2+(t*(1-eright t)-0)^2≤t^2+1
    have h1 := (sq_le_sq₀ hxA (by norm_num : (0:ℝ)≤1)).mpr hxxA
    have h2 := (sq_le_sq₀ hy ht0.le).mpr hyy
    nlinarith
  have hPB : len (Pright t) B ≤ t := by
    apply (sq_le_sq₀ (len_nonneg _ _) ht0.le).mp
    rw [len_sq]
    change (1-eright t/2-1)^2+(t*(1-eright t)-0)^2≤t^2
    have h1 : t*(1-eright t)+eright t/2≤t := by nlinarith
    have h2 := (sq_le_sq₀ (by positivity : 0≤t*(1-eright t)+eright t/2) ht0.le).mpr h1
    nlinarith [mul_nonneg hy (show 0≤eright t/2 by positivity)]
  have hPC : len (Pright t) (Cright t) ≤ eright t*(t+1) := by
    apply (sq_le_sq₀ (len_nonneg _ _) (by positivity)).mp
    rw [len_sq]
    change (1-eright t/2-1)^2+(t*(1-eright t)-t)^2≤(eright t*(t+1))^2
    have h1 : t^2+1/4≤(t+1)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left h1 (sq_nonneg (eright t))
    nlinarith
  have hAB : lineDist A B (Pright t)=t*(1-eright t) := by
    norm_num [lineDist,cross,len,A,B,Pright,abs_of_nonneg hy]
  have hBC : 0≤lineDist B (Cright t) (Pright t) := div_nonneg (abs_nonneg _) (len_nonneg _ _)
  have hCA : 0≤lineDist (Cright t) A (Pright t) := div_nonneg (abs_nonneg _) (len_nonneg _ _)
  have hden : 0<t*(1-eright t) := mul_pos ht0 (by linarith)
  have HB : (2+51/(100*t^2))*(t*(1-eright t)) > 2*t+1/(2*t)+eright t*(t+1) := by
    unfold eright
    field_simp
    nlinarith [sq_nonneg (t-7)]
  unfold ratio
  rw [hAB]
  apply (div_lt_iff₀ (by linarith : 0<lineDist B (Cright t) (Pright t)+lineDist (Cright t) A (Pright t)+t*(1-eright t))).mpr
  have hc : 0<2+51/(100*t^2) := by positivity
  have HD := mul_le_mul_of_nonneg_left (show t*(1-eright t) ≤ lineDist B (Cright t) (Pright t)+lineDist (Cright t) A (Pright t)+t*(1-eright t) by linarith) hc.le
  linarith

/-- All right triangles of the family t≥7 have explicit strictly interior counterexamples. -/
theorem right_family_refutation {t : ℝ} (ht : 7≤t) :
    0<area A B (Cright t) ∧ Interior A B (Cright t) (Pright t) ∧
    ratio A B (Cright t) (Pright t) <
      2*med A B (Cright t)/(exradius B (Cright t) A+exradius (Cright t) A B)+
        (exradius B (Cright t) A+exradius (Cright t) A B)/(2*med A B (Cright t)) ∧
    ratio A B (Cright t) (Pright t) <
      med A B (Cright t)*lineDist B (Cright t) A/(exradius B (Cright t) A*exradius (Cright t) A B)+
        exradius B (Cright t) A*exradius (Cright t) A B/(med A B (Cright t)*lineDist B (Cright t) A) := by
  have ht0 : 0<t := by linarith
  have hS : 0<area A B (Cright t) := by norm_num [area,cross,A,B,Cright,abs_of_pos ht0]; linarith
  have hp := right_family_left ht
  have hq := right_family_rhs ht
  have he := hp.trans hq
  have h1 : ratio A B (Cright t) (Pright t) <
      2*med A B (Cright t)/(exradius B (Cright t) A+exradius (Cright t) A B)+
        (exradius B (Cright t) A+exradius (Cright t) A B)/(2*med A B (Cright t)) := by
    rw [right_exradii_sum ht]
    exact he
  refine ⟨hS,right_inside ht,h1,?_⟩
  obtain ⟨hb,hu,hbub,_⟩ := right_widths ht
  have hsmall : br t-t<1 := by
    have hh : (1:ℝ)/(2*t)<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hab := (right_sides ht).2.2.2
  have hbc := (right_sides ht).1
  have hsemi : semiperim A B (Cright t)=(t+br t+1)/2 := by rw [semiperim,hab,hbc]; rfl
  have hb' : 0<semiperim A B (Cright t)-len (Cright t) A := by rw [hsemi,← show br t=len (Cright t) A by rfl]; linarith
  have hc' : 0<semiperim A B (Cright t)-len A B := by rw [hsemi,hab]; linarith
  have hm : 0<med A B (Cright t) := by change t<2*med A B (Cright t) at hu; linarith
  rw [← rhs_equiv_general hS (by rw [hbc]; exact ht0) hb' hc' hm]
  exact h1

end LiuGeometry
