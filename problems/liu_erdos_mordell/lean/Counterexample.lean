module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
set_option warningAsError true
@[expose] public section

namespace LiuGeometry
abbrev Point := ℝ × ℝ
noncomputable def len (A B : Point) : ℝ := Real.sqrt ((A.1-B.1)^2+(A.2-B.2)^2)
noncomputable def cross (A B P : Point) : ℝ := (B.1-A.1)*(P.2-A.2)-(B.2-A.2)*(P.1-A.1)
noncomputable def lineDist (A B P : Point) : ℝ := |cross A B P| / len A B
def affineLine (A B : Point) (t : ℝ) : Point := (A.1+t*(B.1-A.1),A.2+t*(B.2-A.2))

theorem len_nonneg (A B : Point) : 0 ≤ len A B := Real.sqrt_nonneg _
theorem len_sq (A B : Point) : len A B ^ 2 = (A.1-B.1)^2+(A.2-B.2)^2 := by
  rw [len,Real.sq_sqrt (by positivity)]
theorem len_pos {A B : Point} (h : A ≠ B) : 0 < len A B := by
  have hh := len_sq A B
  by_contra! hno
  have hz : len A B=0 := le_antisymm hno (len_nonneg A B)
  rw [hz] at hh
  have h1 : A.1=B.1 := by nlinarith [sq_nonneg (A.2-B.2)]
  have h2 : A.2=B.2 := by nlinarith [sq_nonneg (A.1-B.1)]
  exact h (Prod.ext h1 h2)

/-- The determinant expression is the actual minimal Euclidean distance to the affine side-line. -/
theorem lineDist_minimum {A B P : Point} (hab : A≠B) :
    (∀ t : ℝ, lineDist A B P ≤ len P (affineLine A B t)) ∧
      ∃ t : ℝ, lineDist A B P = len P (affineLine A B t) := by
  let L := len A B
  let w := (B.1-A.1)*(P.1-A.1)+(B.2-A.2)*(P.2-A.2)
  have hL : 0<L := len_pos hab
  have hL2 : L^2=(B.1-A.1)^2+(B.2-A.2)^2 := by change len A B^2 = _; rw [len_sq]; ring
  have ident (t : ℝ) : L^2 * len P (affineLine A B t)^2 =
      (cross A B P)^2+(w-t*L^2)^2 := by
    rw [hL2,len_sq]
    simp only [affineLine,cross,w]
    ring
  have hline2 : L^2 * lineDist A B P ^ 2 = (cross A B P)^2 := by
    change L^2*(|cross A B P|/L)^2=_
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hL.ne'),sq_abs]
  have hnon : 0 ≤ lineDist A B P := div_nonneg (abs_nonneg _) hL.le
  constructor
  · intro t
    have h := ident t
    rw [← hline2] at h
    have hh : L^2 * lineDist A B P ^ 2 ≤ L^2 * len P (affineLine A B t)^2 := by nlinarith [sq_nonneg (w-t*L^2)]
    have hs := le_of_mul_le_mul_left hh (sq_pos_of_pos hL)
    nlinarith [len_nonneg P (affineLine A B t)]
  · refine ⟨w/L^2,?_⟩
    have h := ident (w/L^2)
    have hw : w/L^2*L^2=w := div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')
    rw [hw,sub_self,zero_pow (by decide : 2≠0),add_zero,←hline2] at h
    have hs := mul_left_cancel₀ (pow_ne_zero _ hL.ne') h
    nlinarith [len_nonneg P (affineLine A B (w/L^2))]

noncomputable def area (A B C : Point) : ℝ := |cross A B C|/2
noncomputable def midpoint (A B : Point) : Point := ((A.1+B.1)/2,(A.2+B.2)/2)
noncomputable def semiperim (A B C : Point) : ℝ := (len B C+len C A+len A B)/2
noncomputable def exradius (A B C : Point) : ℝ := area A B C/(semiperim A B C-len B C)
noncomputable def med (A B C : Point) : ℝ := len A (midpoint B C)
noncomputable def ratio (A B C P : Point) : ℝ :=
  (len P A+len P B+len P C)/(lineDist B C P+lineDist C A P+lineDist A B P)
def Interior (A B C P : Point) : Prop :=
  ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ x+y+z=1 ∧
    P=(x*A.1+y*B.1+z*C.1,x*A.2+y*B.2+z*C.2)

def A : Point := (0,0)
def B : Point := (1,0)
def C : Point := (2,16)
noncomputable def P : Point := (39997/20000,16*9999/10000)

theorem inside : Interior A B C P := by
  refine ⟨1/20000,1/20000,9999/10000,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  norm_num [A,B,C,P]

end LiuGeometry

namespace LiuGeometry

noncomputable def a : ℝ := len B C
noncomputable def b : ℝ := len C A
noncomputable def u : ℝ := 2*med A B C
noncomputable def rb : ℝ := exradius B C A
noncomputable def rc : ℝ := exradius C A B
noncomputable def ha : ℝ := lineDist B C A
noncomputable def v : ℝ := (rb+rc)/u

theorem sides_exact : a=Real.sqrt 257 ∧ b=Real.sqrt 260 ∧ len A B=1 ∧ len B A=1 ∧
    len A C=b ∧ len C B=a := by
  norm_num [a,b,len,A,B,C]
theorem u_exact : u=Real.sqrt 265 := by
  unfold u med
  have he := len_sq A (midpoint B C)
  norm_num [A,B,C,midpoint] at he ⊢
  nlinarith [len_nonneg (0,0) (3/2,8),Real.sqrt_nonneg 265,Real.sq_sqrt (by norm_num : (0:ℝ)≤265)]

theorem radii_formulas : rb=16/(1+a-b) ∧ rc=16/(a+b-1) ∧ ha=16/a := by
  have ⟨hea,heb,hex,hex',hab,hba⟩ := sides_exact
  have e1 : area B C A=8 := by norm_num [area,cross,A,B,C]
  have e2 : area C A B=8 := by norm_num [area,cross,A,B,C]
  have e3 : |cross B C A|=16 := by norm_num [cross,A,B,C]
  constructor
  · rw [rb,exradius,e1,semiperim,hex,← show len B C=a by rfl,← show len C A=b by rfl]
    change 8/((b+1+a)/2-b)=16/(1+a-b)
    rw [show (b+1+a)/2-b = (1+a-b)/2 by ring,div_div_eq_mul_div]
    ring
  constructor
  · rw [rc,exradius,e2,semiperim,hex,← show len B C=a by rfl,← show len C A=b by rfl]
    change 8/((1+a+b)/2-1)=16/(a+b-1)
    rw [show (1+a+b)/2-1 = (a+b-1)/2 by ring,div_div_eq_mul_div]
    ring
  · rw [ha,lineDist,e3]
    rfl

theorem widths : 16<a ∧ 16<b ∧ 16<u ∧ a≤513/32 ∧ b≤129/8 ∧ u≤521/32 := by
  have ⟨h1,h2,_,_,_,_⟩ := sides_exact
  have h3 := u_exact
  have ha2 : a^2=257 := by rw [h1,Real.sq_sqrt (by norm_num)]
  have hb2 : b^2=260 := by rw [h2,Real.sq_sqrt (by norm_num)]
  have hu2 : u^2=265 := by rw [h3,Real.sq_sqrt (by norm_num)]
  have ha0 : 0≤a := by rw [h1]; positivity
  have hb0 : 0≤b := by rw [h2]; positivity
  have hu0 : 0≤u := by rw [h3]; positivity
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem v_bound : (10:ℝ)/9 < v := by
  obtain ⟨ha',hb',hu',haub,bbub,huub⟩ := widths
  have hs : 32<a+b := by linarith
  have hsub : a+b <129/4 := by linarith
  have hs2 : a+b-1>0 := by linarith
  have ha2 : a^2=257 := by rw [sides_exact.1,Real.sq_sqrt (by norm_num)]
  have hb2 : b^2=260 := by rw [sides_exact.2.1,Real.sq_sqrt (by norm_num)]
  have hdiff : b-a=3/(a+b) := by
    apply (eq_div_iff (by positivity : a+b≠0)).mpr
    nlinarith
  have hdlo : 4/43<b-a := by rw [hdiff]; apply (lt_div_iff₀ (by positivity : 0<a+b)).mpr; linarith
  have hdhi : b-a<1 := by rw [hdiff]; apply (div_lt_iff₀ (by positivity : 0<a+b)).mpr; linarith
  have hp : 0<1+a-b := by linarith
  have hc : 43/39 < 1/(1+a-b) := by
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hc' : 4/125 < 1/(a+b-1) := by
    apply (lt_div_iff₀ hs2).mpr
    linarith
  have hfac : 49/50 < 16/u := by
    apply (lt_div_iff₀ (by positivity : 0<u)).mpr
    linarith
  have hsum : (43:ℝ)/39+4/125 < 1/(1+a-b)+1/(a+b-1) := add_lt_add hc hc'
  have heq : v=(16/u)*(1/(1+a-b)+1/(a+b-1)) := by
    rw [v,radii_formulas.1,radii_formulas.2.1]
    ring
  rw [heq]
  calc
    (10:ℝ)/9 < (49/50)*(43/39+4/125) := by norm_num
    _ < (16/u)*(1/(1+a-b)+1/(a+b-1)) :=
      mul_lt_mul hfac hsum.le (by norm_num) (by positivity)

theorem left_bound : ratio A B C P < (181:ℝ)/90 := by
  have hPA : len P A < (129:ℝ)/8 := by
    have hh : len P A^2 = 103979281033/400000000 := by rw [len_sq]; norm_num [P,A]
    nlinarith [len_nonneg P A]
  have hPB : len P B < (513:ℝ)/32 := by
    have hh : len P B^2 = 102779401033/400000000 := by rw [len_sq]; norm_num [P,B]
    nlinarith [len_nonneg P B]
  have hPC : len P C < (17:ℝ)/10000 := by
    have hh : len P C^2 = 1033/400000000 := by rw [len_sq]; norm_num [P,C]
    nlinarith [len_nonneg P C]
  have hAB : lineDist A B P=16*9999/10000 := by
    norm_num [lineDist,cross,len,A,B,P]
  have hBC : 0≤lineDist B C P := div_nonneg (abs_nonneg _) (len_nonneg B C)
  have hCA : 0≤lineDist C A P := div_nonneg (abs_nonneg _) (len_nonneg C A)
  unfold ratio
  rw [hAB]
  apply (div_lt_iff₀ (by linarith : 0<lineDist B C P+lineDist C A P+16*9999/10000)).mpr
  linarith

theorem right_bound : (181:ℝ)/90 < u/(rb+rc)+(rb+rc)/u := by
  have hv := v_bound
  have huv := widths.2.2.1
  have hu : 0<u := by linarith
  have he : u/(rb+rc)+(rb+rc)/u=1/v+v := by
    rw [v]
    field_simp
  rw [he]
  have hv0 : 0<v := by linarith
  have h : 0<(v-10/9)*(v-9/10) := mul_pos (by linarith) (by linarith)
  have h' : (181:ℝ)/90*v < 1+v^2 := by nlinarith
  calc
    (181:ℝ)/90 < (1+v^2)/v := (lt_div_iff₀ hv0).mpr h'
    _ = _ := by field_simp

theorem rhs_equiv : u/(rb+rc)+(rb+rc)/u = med A B C*ha/(rb*rc)+(rb*rc)/(med A B C*ha) := by
  have ⟨hrb,hrc,hha⟩ := radii_formulas
  obtain ⟨ha',hb',hu',_,_,_⟩ := widths
  have ha2 : a^2=257 := by rw [sides_exact.1,Real.sq_sqrt (by norm_num)]
  have hb2 : b^2=260 := by rw [sides_exact.2.1,Real.sq_sqrt (by norm_num)]
  have hd : b-a=3/(a+b) := (eq_div_iff (by positivity)).mpr (by nlinarith)
  have hdhi : b-a<1 := by rw [hd]; apply (div_lt_iff₀ (by positivity : 0<a+b)).mpr; linarith
  have hb0 : 0<1+a-b := by linarith
  have hc0 : 0<a+b-1 := by linarith
  have har : 0<ha := by rw [hha]; positivity
  have hbr : 0<rb := by rw [hrb]; positivity
  have hcr : 0<rc := by rw [hrc]; positivity
  have hmr : 0<med A B C := by change 16<2*med A B C at hu'; linarith
  have hsum : rb+rc=2*rb*rc/ha := by
    rw [hrb,hrc,hha]
    field_simp
    ring
  have hmed : u=2*med A B C := rfl
  rw [hsum,hmed]
  field_simp

theorem refutation : Interior A B C P ∧
    ratio A B C P < 2*med A B C/(exradius B C A+exradius C A B)+(exradius B C A+exradius C A B)/(2*med A B C) ∧
    ratio A B C P < med A B C*(lineDist B C A)/(exradius B C A*exradius C A B)+(exradius B C A*exradius C A B)/(med A B C*(lineDist B C A)) := by
  refine ⟨inside,?_,?_⟩
  · exact left_bound.trans right_bound
  · have hh := left_bound.trans right_bound
    rw [rhs_equiv] at hh
    exact hh

end LiuGeometry

namespace LiuGeometry

theorem len_comm (A B : Point) : len A B = len B A := by
  unfold len
  congr 1; ring

theorem area_cyclic (A B C : Point) : area A B C = area B C A := by
  have hc : cross A B C = cross B C A := by unfold cross; ring
  unfold area
  rw [hc]

theorem semiperim_cyclic (A B C : Point) : semiperim A B C = semiperim B C A := by
  unfold semiperim
  ring

/-- The two proposed sharpenings are equivalent for every nondegenerate triangle.
The positive semiperimeter differences are the standard strict triangle inequalities. -/
theorem rhs_equiv_general {A B C : Point} (harea : 0<area A B C)
    (hlen : 0<len B C) (hb : 0<semiperim A B C-len C A)
    (hc : 0<semiperim A B C-len A B) (hm : 0<med A B C) :
    2*med A B C/(exradius B C A+exradius C A B)+(exradius B C A+exradius C A B)/(2*med A B C) =
      med A B C*lineDist B C A/(exradius B C A*exradius C A B)+(exradius B C A*exradius C A B)/(med A B C*lineDist B C A) := by
  let S := area A B C
  let a := len B C
  let b := len C A
  let c := len A B
  let s := semiperim A B C
  have hs : s=(a+b+c)/2 := rfl
  have e1 : exradius B C A=S/(s-b) := by
    unfold exradius
    rw [←area_cyclic A B C,←semiperim_cyclic A B C]
  have e2 : exradius C A B=S/(s-c) := by
    unfold exradius
    rw [←area_cyclic B C A,←area_cyclic A B C,←semiperim_cyclic B C A,←semiperim_cyclic A B C]
  have e3 : lineDist B C A = 2*S/a := by
    have hh : cross B C A = cross A B C := by unfold cross; ring
    rw [lineDist,hh]
    change |cross A B C| / a = _
    unfold S area
    ring
  have he : exradius B C A+exradius C A B = 2*exradius B C A*exradius C A B/lineDist B C A := by
    rw [e1,e2,e3]
    change 0<S at harea
    change 0<a at hlen
    change 0<s-b at hb
    change 0<s-c at hc
    field_simp
    linarith
  have h1 : 0<exradius B C A := by rw [e1]; exact div_pos harea hb
  have h2 : 0<exradius C A B := by rw [e2]; exact div_pos harea hc
  have h3 : 0<lineDist B C A := by rw [e3]; positivity
  rw [he]
  field_simp

end LiuGeometry

namespace LiuGeometry
theorem nondegenerate : 0<area A B C := by norm_num [area,cross,A,B,C]
theorem literal_refutation :
    ∃ (A B C P : Point), 0<area A B C ∧ Interior A B C P ∧
      ratio A B C P < 2*med A B C/(exradius B C A+exradius C A B)+(exradius B C A+exradius C A B)/(2*med A B C) ∧
      ratio A B C P < med A B C*lineDist B C A/(exradius B C A*exradius C A B)+(exradius B C A*exradius C A B)/(med A B C*lineDist B C A) :=
  ⟨A,B,C,P,nondegenerate,refutation⟩
end LiuGeometry
