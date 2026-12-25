module

public import problems.steinerberger_distance_variance.lean.HighDimLaw
public import problems.steinerberger_distance_variance.lean.HighDimPair
public import problems.steinerberger_distance_variance.lean.HighDimTransfer
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 1500000
noncomputable section
namespace DistanceVariance.HighDimExpectation
open MeasureTheory Set HighDimPair HighDimRadial HighDimLaw
abbrev Pair := ℝ×ℝ

theorem pair_integrable {L : ℝ} (hL : 0<L) (f : Pair→ℝ) (hf : Continuous f) :
    Integrable f ((radLaw L).prod (radLaw L)) := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  let S := (Icc (0:ℝ) L) ×ˢ (Icc (0:ℝ) L)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact S).exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.of_bound hf.aestronglyMeasurable M
  filter_upwards [rad_pair_support L hL] with p hp
  exact hM p ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩

theorem integral_fst_pow {L : ℝ} (hL : 0<L) (k : ℕ) :
    (∫ p : Pair,p.1^k ∂(radLaw L).prod (radLaw L)) = moment L k := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  rw [←rad_moments L hL]
  calc
    _ = ∫ p : Pair,p.1^k*(1:ℝ) ∂(radLaw L).prod (radLaw L) := by simp
    _ = _ := by
      rw [show (∫ p : Pair,p.1^k*(1:ℝ) ∂(radLaw L).prod (radLaw L)) = (∫ t:ℝ,t^k ∂radLaw L)*(∫ _:ℝ,(1:ℝ) ∂radLaw L) from integral_prod_mul (μ:=radLaw L) (ν:=radLaw L) (fun t:ℝ=>t^k) (fun _ : ℝ => (1:ℝ))]; simp

theorem integral_snd_pow {L : ℝ} (hL : 0<L) (k : ℕ) :
    (∫ p : Pair,p.2^k ∂(radLaw L).prod (radLaw L)) = moment L k := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  rw [←rad_moments L hL]
  calc
    _ = ∫ p : Pair, (1:ℝ)*p.2^k ∂(radLaw L).prod (radLaw L) := by simp
    _ = _ := by
      rw [show (∫ p : Pair,(1:ℝ)*p.2^k ∂(radLaw L).prod (radLaw L)) = (∫ _:ℝ,(1:ℝ) ∂radLaw L)*(∫ t:ℝ,t^k ∂radLaw L) from integral_prod_mul (μ:=radLaw L) (ν:=radLaw L) (fun _ : ℝ => (1:ℝ)) (fun t:ℝ=>t^k)]; simp

theorem integral_cross {L : ℝ} (hL : 0<L) :
    (∫ p : Pair,p.1*p.2 ∂(radLaw L).prod (radLaw L)) = (moment L 1)^2 := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  rw [pow_two]
  have h := integral_prod_mul (μ:=radLaw L) (ν:=radLaw L) (fun x : ℝ=>x) (fun x:ℝ=>x)
  rw [h,←rad_moments L hL]
  simp

theorem integral_A {L : ℝ} (hL : 0<L) :
    (∫ p : Pair,A p.1 p.2 ∂(radLaw L).prod (radLaw L)) = moment L 1 := by
  dsimp [A]
  rw [integral_div]
  have i1 := pair_integrable hL (fun p=>p.1) continuous_fst
  have i2 := pair_integrable hL (fun p=>p.2) continuous_snd
  rw [integral_add i1 i2]
  have h1 := integral_fst_pow hL 1; simp at h1
  have h2 := integral_snd_pow hL 1; simp at h2
  rw [h1,h2]; ring

theorem integral_B {L : ℝ} (hL : 0<L) :
    (∫ p : Pair,B p.1 p.2 ∂(radLaw L).prod (radLaw L)) = (3*moment L 2-(moment L 1)^2)/4 := by
  dsimp [B]
  rw [integral_div]
  have i1 := pair_integrable hL (fun p=>3*p.1^2) (by fun_prop)
  have i2 := pair_integrable hL (fun p=>3*p.2^2) (by fun_prop)
  have i3 := pair_integrable hL (fun p=>2*p.1*p.2) (by fun_prop)
  have e1 : (∫ p : Pair,3*p.1^2+3*p.2^2-2*p.1*p.2 ∂(radLaw L).prod (radLaw L)) =
      (∫ p : Pair,3*p.1^2+3*p.2^2 ∂(radLaw L).prod (radLaw L))-(∫ p : Pair,2*p.1*p.2 ∂(radLaw L).prod (radLaw L)) := integral_sub (i1.add i2) i3
  rw [e1,integral_add i1 i2]
  simp only [integral_const_mul,show (fun p : Pair => 2*p.1*p.2)=(fun p=>2*(p.1*p.2)) by funext p; ring]
  rw [integral_fst_pow hL,integral_snd_pow hL,integral_cross hL]; ring

/-- Polynomial radial error majorant, uniform in every truncation length L≥δ. -/
theorem error_moment_uniform {δ L : ℝ} (hδ : 0<δ) (hL : δ≤L) :
    (∫ p : Pair, 1+W p.1 p.2+(W p.1 p.2)^2+(W p.1 p.2)^3 ∂(radLaw L).prod (radLaw L))
      ≤ 10*(1+2*((4:ℝ)^4*(6:ℝ)/Z δ)) := by
  have hl := hδ.trans_le hL
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hl
  let f : Pair→ℝ := fun p=>1+W p.1 p.2+(W p.1 p.2)^2+(W p.1 p.2)^3
  let g : Pair→ℝ := fun p=>10*(1+p.1^3+p.2^3)
  have iF := pair_integrable hl f (by dsimp [f,W]; fun_prop)
  have iG := pair_integrable hl g (by dsimp [g]; fun_prop)
  have point (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      1+x+y+(x+y)^2+(x+y)^3≤10*(1+x^3+y^3) := by
    have H (z : ℝ) (hz : 0≤z) : z≤1+z^3 ∧ z^2≤1+z^3 := by
      by_cases hh : z≤1
      · constructor <;> nlinarith [pow_nonneg hz 3,mul_nonneg hz (sub_nonneg.mpr hh)]
      · have hh' : 1≤z := by linarith
        have hsq : z≤z^2 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hh')]
        have hcb : z^2≤z^3 := by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hh')]
        constructor <;> linarith
    have hc : (x+y)^3≤4*(x^3+y^3) := by nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]
    nlinarith [(H x hx).1,(H x hx).2,(H y hy).1,(H y hy).2,sq_nonneg (x-y)]
  have he := integral_mono_ae iF iG (by
    filter_upwards [rad_pair_support L hl] with p hp
    dsimp [f,g,W]; have hp' := point p.1 p.2 hp.1 hp.2.2.1; linarith)
  have i1 := pair_integrable hl (fun p=>p.1^3) (by fun_prop)
  have i2 := pair_integrable hl (fun p=>p.2^3) (by fun_prop)
  have i0 : Integrable (fun _ : Pair => (1:ℝ)) ((radLaw L).prod (radLaw L)) := integrable_const 1
  have hg : (∫ p, g p ∂(radLaw L).prod (radLaw L))=10*(1+2*moment L 3) := by
    dsimp [g]
    rw [integral_const_mul]
    have e1 : (∫ p : Pair,1+p.1^3+p.2^3 ∂(radLaw L).prod (radLaw L)) =
      (∫ p : Pair,1+p.1^3 ∂(radLaw L).prod (radLaw L))+(∫ p : Pair,p.2^3 ∂(radLaw L).prod (radLaw L)) := integral_add (i0.add i1) i2
    rw [e1,integral_add i0 i1,
      integral_fst_pow hl,integral_snd_pow hl]
    simp; ring
  have h3 := rad_moment_uniform hδ hL 3
  rw [rad_moments L hl] at h3; norm_num at h3 ⊢
  change (∫ p,f p ∂(radLaw L).prod (radLaw L)) ≤ _
  rw [hg] at he
  linarith

def invD (n : ℕ) : ℝ := 1/((n:ℝ)+3)
def kernel (h : ℝ) (p : Pair) (z : ℝ) :=
  Real.sqrt ((coord p.1 h+coord p.2 h)/2-Real.sqrt (coord p.1 h*coord p.2 h)*z)
def pairMean (n : ℕ) (p : Pair) := ∫ z,kernel (invD n) p z ∂HighDimBeta.weightedLaw n
def pairPolynomial (n : ℕ) (p : Pair) :=
  1-(A p.1 p.2+1/8)*invD n+(B p.1 p.2+A p.1 p.2/8-15/128)*(invD n)^2

theorem kernel_factor (t u h z : ℝ) :
    kernel h (t,u) z=F t u h / Real.sqrt (C t u h)*Real.sqrt (C t u h-z) := by
  have ht := coord_pos t h
  have hu := coord_pos u h
  have hp := Real.sqrt_pos.mpr (mul_pos ht hu)
  have hc : 0<C t u h := lt_of_lt_of_le zero_lt_one (C_ge_one t u h)
  have he : (coord t h+coord u h)/2=Real.sqrt (coord t h*coord u h)*C t u h := by unfold C; field_simp
  have hh : F t u h/Real.sqrt (C t u h)=Real.sqrt (Real.sqrt (coord t h*coord u h)) := by
    unfold F
    rw [←Real.sqrt_div' _ hc.le,he]
    rw [mul_div_cancel_right₀ _ hc.ne']
  change Real.sqrt ((coord t h+coord u h)/2-Real.sqrt (coord t h*coord u h)*z)=_
  rw [he,←mul_sub,Real.sqrt_mul hp.le,hh]

theorem pairMean_eq (n : ℕ) (t u : ℝ) :
    pairMean n (t,u)= F t u (invD n)*
      ((∫ z,Real.sqrt (C t u (invD n)-z) ∂HighDimBeta.weightedLaw n)/Real.sqrt (C t u (invD n))) := by
  dsimp only [pairMean]
  simp_rw [kernel_factor]
  rw [integral_const_mul]; ring

theorem pairMean_measurable (n : ℕ) : StronglyMeasurable (pairMean n) := by
  let _ : IsProbabilityMeasure (HighDimBeta.weightedLaw n) := HighDimBeta.law_prob n
  have H : Continuous (fun q : Pair×ℝ => kernel (invD n) q.1 q.2) := by dsimp [kernel,coord]; fun_prop
  exact H.stronglyMeasurable.integral_prod_right'

theorem pairMean_integrable {L : ℝ} (hL : 0<L) (n : ℕ) :
    Integrable (pairMean n) ((radLaw L).prod (radLaw L)) := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  let _ : IsProbabilityMeasure (HighDimBeta.weightedLaw n) := HighDimBeta.law_prob n
  apply Integrable.of_bound (pairMean_measurable n).aestronglyMeasurable 1
  filter_upwards [rad_pair_support L hL] with p hp
  obtain ⟨t,u⟩ := p
  have h0 : 0≤ invD n := by dsimp [invD]; positivity
  obtain ⟨hf0,hf1,_⟩ := F_bounds hp.1 hp.2.2.1 h0
  have hc := C_ge_one t u (invD n)
  have hcp : 0<C t u (invD n) := by linarith
  have H := (HighDimBeta.beta_angular_bound n _ hc).1
  have hk : 0≤(∫ z,Real.sqrt (C t u (invD n)-z) ∂HighDimBeta.weightedLaw n)/Real.sqrt (C t u (invD n)) := by
    apply div_nonneg
    · exact integral_nonneg (fun z=>Real.sqrt_nonneg _)
    · positivity
  have hk1 : (∫ z,Real.sqrt (C t u (invD n)-z) ∂HighDimBeta.weightedLaw n)/Real.sqrt (C t u (invD n))≤1 := by
    have H₁ : 0≤1/(8*((n:ℝ)+3)*(C t u (invD n))^2) := by positivity
    have H₂ : 0≤15/(128*((n:ℝ)+3)*((n:ℝ)+3+2)*(C t u (invD n))^4) := by positivity
    linarith
  rw [pairMean_eq,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hf0 hk)]
  simpa using mul_le_mul hf1 hk1 hk zero_le_one

theorem integral_pairPolynomial {L : ℝ} (hl : 0<L) (n : ℕ) :
    (∫ p,pairPolynomial n p ∂(radLaw L).prod (radLaw L)) =
      1+HighDimTransfer.a (moment L 1)*invD n+
        HighDimTransfer.b (moment L 1) (moment L 2)*(invD n)^2 := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hl
  have e : pairPolynomial n=(fun p=>1+( -(A p.1 p.2)-1/8)*invD n+
      (B p.1 p.2+A p.1 p.2/8-15/128)*(invD n)^2) := by
    funext p; dsimp [pairPolynomial]; ring
  rw [e]
  let i1f : Pair→ℝ := fun p=>1+(-(A p.1 p.2)-1/8)*invD n
  let i2f : Pair→ℝ := fun p=>(B p.1 p.2+A p.1 p.2/8-15/128)*(invD n)^2
  have i1 := pair_integrable hl i1f (by dsimp [i1f,A,invD]; fun_prop)
  have i2 := pair_integrable hl i2f (by dsimp [i2f,A,B,invD]; fun_prop)
  change (∫ p,i1f p+i2f p ∂(radLaw L).prod (radLaw L)) = _
  rw [integral_add i1 i2]
  have iA := pair_integrable hl (fun p=> A p.1 p.2) (by dsimp [A]; fun_prop)
  have iB := pair_integrable hl (fun p=> B p.1 p.2) (by dsimp [B]; fun_prop)
  let M := (radLaw L).prod (radLaw L)
  have J1 : (∫ p,i1f p ∂M)=1+(-(moment L 1)-1/8)*invD n := by
    dsimp [i1f]
    rw [show (∫ p : Pair,1+(-(A p.1 p.2)-1/8)*invD n ∂M)
      = (∫ _:Pair,(1:ℝ) ∂M)+(∫ p:Pair,(-(A p.1 p.2)-1/8)*invD n ∂M)
      from integral_add (integrable_const _) ((iA.neg.sub (integrable_const _)).mul_const _)]
    rw [integral_mul_const]
    have iAn : Integrable (fun p:Pair=> -A p.1 p.2) M := iA.neg
    rw [integral_sub iAn (integrable_const _),integral_neg,integral_A hl]
    simp
  have J2 : (∫ p,i2f p ∂M)=((3*moment L 2-(moment L 1)^2)/4+moment L 1/8-15/128)*(invD n)^2 := by
    dsimp [i2f]
    rw [integral_mul_const]
    rw [show (∫ p : Pair,B p.1 p.2+A p.1 p.2/8-15/128 ∂M)
      = (∫ p : Pair,B p.1 p.2+A p.1 p.2/8 ∂M)-(∫ _:Pair,(15/128:ℝ) ∂M)
      from integral_sub (iB.add (iA.div_const _)) (integrable_const _)]
    rw [integral_add iB (iA.div_const _),integral_div,integral_A hl,integral_B hl]
    simp
  change (∫ p,i1f p ∂M)+(∫ p,i2f p ∂M)=_
  rw [J1,J2]; dsimp [HighDimTransfer.a,HighDimTransfer.b]; ring

def errorConstant (δ : ℝ) : ℝ := 250*(1+2*((4:ℝ)^4*6/Z δ))

theorem mean_uniform_bound {δ L : ℝ} (hδ : 0<δ) (hL : δ≤L) (n : ℕ) :
    |(∫ p,pairMean n p ∂(radLaw L).prod (radLaw L))-
      (1+HighDimTransfer.a (moment L 1)*invD n+
        HighDimTransfer.b (moment L 1) (moment L 2)*(invD n)^2)|
      ≤ errorConstant δ*(invD n)^3 := by
  have hl := hδ.trans_le hL
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hl
  let M := (radLaw L).prod (radLaw L)
  have i1 := pairMean_integrable hl n
  have i2 := pair_integrable hl (pairPolynomial n) (by unfold pairPolynomial A B invD; fun_prop)
  have i3 := pair_integrable hl (fun p=>25*(1+W p.1 p.2+W p.1 p.2^2+W p.1 p.2^3)*(invD n)^3)
    (by dsimp [W,invD]; fun_prop)
  have H := integral_mono_ae (i1.sub i2).norm i3 (by
    filter_upwards [rad_pair_support L hl] with p hp
    obtain ⟨t,u⟩ := p
    rw [Real.norm_eq_abs]
    change |pairMean n (t,u)-pairPolynomial n (t,u)| ≤ _
    rw [pairMean_eq]
    exact integrated_pair n hp.1 hp.2.2.1)
  have J := norm_integral_le_integral_norm (μ:=M) (fun p=>pairMean n p-pairPolynomial n p)
  rw [Real.norm_eq_abs,integral_sub i1 i2,integral_pairPolynomial hl] at J
  have hP := error_moment_uniform hδ hL
  change (∫ p, ‖pairMean n p-pairPolynomial n p‖ ∂M) ≤ (∫ p,25*(1+W p.1 p.2+W p.1 p.2^2+W p.1 p.2^3)*(invD n)^3 ∂M) at H
  rw [integral_mul_const,integral_const_mul] at H
  have hp : 0≤(invD n)^3 := by dsimp [invD]; positivity
  unfold errorConstant
  nlinarith [mul_le_mul_of_nonneg_right hP hp]

#print axioms mean_uniform_bound
def secondRaw (n : ℕ) (L : ℝ) := ∫ t,coord t (invD n) ∂radLaw L
theorem second_raw_uniform {δ L : ℝ} (hδ : 0<δ) (hL : δ≤L) (n : ℕ) :
    |secondRaw n L-(1-2*moment L 1*invD n+2*moment L 2*(invD n)^2)|
      ≤ (2*(4:ℝ)^4*6/Z δ)*(invD n)^3 := by
  have hl := hδ.trans_le hL
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hl
  let h := invD n
  let P : ℝ → ℝ := fun t => 1-2*t*h+2*t^2*h^2
  have h0 : 0<h := by dsimp [h,invD]; positivity
  have i1 : Integrable (fun t=>coord t h) (radLaw L) := by
    apply Integrable.of_bound (by dsimp [coord]; fun_prop) 1
    filter_upwards [rad_support L] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (coord_pos t h)]
    exact coord_le_one ht.1 h0.le
  have ipow := rad_power_integrable hl
  have i2 : Integrable P (radLaw L) := by
    have H := ((integrable_const (1:ℝ)).sub (((ipow 1).const_mul 2).mul_const h)).add (((ipow 2).const_mul 2).mul_const (h^2))
    simp only [pow_one] at H; exact H
  have ip : (∫ t,P t ∂radLaw L) = 1-2*moment L 1*h+2*moment L 2*h^2 := by
    have ia : Integrable (fun t:ℝ=>2*t*h) (radLaw L) := by simpa using ((ipow 1).const_mul 2).mul_const h
    have ib : Integrable (fun t:ℝ=>2*t^2*h^2) (radLaw L) := ((ipow 2).const_mul 2).mul_const _
    rw [show (∫ t, P t ∂radLaw L)=(∫ t, 1-2*t*h ∂radLaw L)+(∫ t, 2*t^2*h^2 ∂radLaw L) from integral_add ((integrable_const 1).sub ia) ib]
    rw [integral_sub (integrable_const 1) ia,integral_mul_const,integral_mul_const,integral_const_mul,integral_const_mul]
    have h1 := rad_moments L hl 1; simp at h1
    rw [h1,rad_moments L hl 2]
    simp
  have i3 : Integrable (fun t=>2*t^3*h^3) (radLaw L) := ((ipow 3).const_mul 2).mul_const _
  have HE := integral_mono_ae (i1.sub i2).norm i3 (by
    filter_upwards [rad_support L] with t ht
    have H := HighDimTaylor.exp_neg_second (2*t*h) (mul_nonneg (mul_nonneg (by norm_num) ht.1) h0.le)
    rw [show -(2*t*h)=-2*t*h by ring] at H
    dsimp [P,coord]
    rw [abs_le]
    constructor <;> nlinarith only [H.1,H.2,mul_nonneg (pow_nonneg ht.1 3) (pow_nonneg h0.le 3)])
  have HH := norm_integral_le_integral_norm (μ:=radLaw L) (fun t=>coord t h-P t)
  rw [Real.norm_eq_abs,integral_sub i1 i2,ip] at HH
  have hm := rad_moment_uniform hδ hL 3
  change (∫ t, ‖coord t h-P t‖ ∂radLaw L) ≤ _ at HE
  rw [integral_mul_const,integral_const_mul] at HE
  have hm1 := mul_le_mul_of_nonneg_right hm (pow_nonneg h0.le 3)
  change |(∫ t,coord t h ∂radLaw L)-(1-2*moment L 1*h+2*moment L 2*h^2)|≤ (2*(4:ℝ)^4*6/Z δ)*h^3
  norm_num at hm1 ⊢
  rw [show (3072:ℝ)/Z δ=2*(1536/Z δ) by ring]
  nlinarith only [HH,HE,hm1]

theorem exp_positive_first (x : ℝ) (hx : 0≤x) :
    0≤ Real.exp x-1-x ∧ Real.exp x-1-x≤x^2*Real.exp x := by
  have h₁ := Real.add_one_le_exp x
  have h₂ := Real.add_one_le_exp (-x)
  have he : Real.exp (-x)*Real.exp x=1 := by rw [←Real.exp_add]; simp
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos x).le
  rw [he] at h₃
  have h₄ : Real.exp x-1≤x*Real.exp x := by nlinarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ hx
  constructor <;> nlinarith

theorem normalize_scale_uniform {δ L : ℝ} (hδ : 0<δ) (hL : δ≤L) (n : ℕ) :
    |Real.exp (-2*invD n*Real.log (Z L))-(1-2*Real.log (Z L)*invD n)|
      ≤ 4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))*(invD n)^2 := by
  let h := invD n
  have h0 : 0<h := by dsimp [h,invD]; positivity
  have h1 : h≤1 := by dsimp [h,invD]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have z1 : 0<Z L := Z_pos (hδ.trans_le hL)
  have z2 : 0<Z δ := Z_pos hδ
  have z3 : Z L≤1 := by dsimp [Z]; linarith [Real.exp_pos (-L)]
  have z4 : Z δ≤Z L := by dsimp [Z]; have := Real.exp_le_exp.mpr (neg_le_neg hL); linarith
  have lgL : Real.log (Z L)≤0 := Real.log_nonpos z1.le z3
  have lgD : Real.log (Z δ)≤ Real.log (Z L) := Real.log_le_log z2 z4
  let x := -2*h*Real.log (Z L)
  have hx : 0≤x := by dsimp [x]; nlinarith
  have hx' : x≤-2*Real.log (Z δ) := by
    have e1 := mul_le_mul_of_nonneg_left (neg_le_neg lgD) (show 0≤2*h by positivity)
    have e2 := mul_le_mul_of_nonneg_right h1 (show 0≤-2*Real.log (Z δ) by linarith)
    dsimp [x]; nlinarith
  have hs : x^2≤4*(Real.log (Z δ))^2*h^2 := by
    have e1' : x≤ -2*Real.log (Z δ)*h := by dsimp [x]; nlinarith
    have := pow_le_pow_left₀ hx e1' 2
    nlinarith
  obtain ⟨H,J⟩ := exp_positive_first x hx
  have ee : Real.exp x ≤ Real.exp (-2*Real.log (Z δ)) := Real.exp_le_exp.mpr hx'
  have hb := mul_le_mul hs ee (Real.exp_pos x).le (show 0≤4*(Real.log (Z δ))^2*h^2 by positivity)
  have eq : Real.exp (-2*h*Real.log (Z L))-(1-2*Real.log (Z L)*h)=Real.exp x-1-x := by dsimp [x]; ring
  change |Real.exp (-2*h*Real.log (Z L))-(1-2*Real.log (Z L)*h)|≤_
  rw [eq,abs_of_nonneg H]
  nlinarith

#print axioms second_raw_uniform
#print axioms normalize_scale_uniform
def meanRaw (n : ℕ) (L : ℝ) :=
  ∫ p,pairMean n p ∂(radLaw L).prod (radLaw L)
def volumeScale (n : ℕ) (L : ℝ) := Real.exp (-2*invD n*Real.log (Z L))
def modelVariance (n : ℕ) (L : ℝ) := volumeScale n L*2*(secondRaw n L-(meanRaw n L)^2)

def modelM0 (δ : ℝ) : ℝ :=
  1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
    4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
def modelM (δ : ℝ) : ℝ := 100*(modelM0 δ)^2
def modelProfile (L : ℝ) := -Real.log (Z L)-moment L 1+moment L 2-(moment L 1)^2

/-- Uniform second-order expansion for the concrete radial-beta model,
with an explicit constant independent of the truncation length L≥δ and of n.
The remaining geometric identification with annular sampling is separate. -/
theorem model_variance_uniform {δ L : ℝ} (hδ : 0<δ) (hL : δ≤L) (n : ℕ) :
    |modelVariance n L-(invD n/2+(7/16+modelProfile L)*(invD n)^2)|
      ≤ 100*(modelM δ)^3*(invD n)^3 := by
  let h := invD n
  let m := moment L 1
  let s := moment L 2
  let l := Real.log (Z L)
  let r := (meanRaw n L-(1+HighDimTransfer.a m*h+HighDimTransfer.b m s*h^2))/h^3
  let u := (secondRaw n L-(1-2*m*h+2*s*h^2))/h^3
  let v := (volumeScale n L-(1-2*l*h))/h^2
  let M0 := modelM0 δ
  let M := modelM δ
  have h0 : 0<h := by dsimp [h,invD]; positivity
  have h1 : h≤1 := by dsimp [h,invD]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hZ := Z_pos hδ
  have hl := hδ.trans_le hL
  have er : meanRaw n L=1+HighDimTransfer.a m*h+HighDimTransfer.b m s*h^2+r*h^3 := by dsimp only [r]; field_simp; ring
  have eu : secondRaw n L=1-2*m*h+2*s*h^2+u*h^3 := by dsimp only [u]; field_simp; ring
  have ev : volumeScale n L=1-2*l*h+v*h^2 := by dsimp only [v]; field_simp; ring
  have hr : |r|≤errorConstant δ := by
    dsimp [r,meanRaw]; rw [abs_div,abs_of_nonneg (pow_nonneg h0.le _)]
    apply (div_le_iff₀ (pow_pos h0 _)).mpr
    exact mean_uniform_bound hδ hL n
  have hu : |u|≤3072/Z δ := by
    dsimp [u]; rw [abs_div,abs_of_nonneg (pow_nonneg h0.le _)]
    apply (div_le_iff₀ (pow_pos h0 _)).mpr
    norm_num [h,m,s] at ⊢
    have H := second_raw_uniform hδ hL n; norm_num at H; exact H
  have hv : |v|≤4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ)) := by
    dsimp [v,volumeScale]; rw [abs_div,abs_of_nonneg (sq_nonneg h)]
    apply (div_le_iff₀ (sq_pos_of_pos h0)).mpr
    exact normalize_scale_uniform hδ hL n
  have hml : 0≤m := by
    change 0≤moment L 1
    rw [←rad_moments L hl]
    simp only [pow_one]
    exact integral_nonneg_of_ae ((rad_support L).mono fun _ ht => ht.1)
  have hsl : 0≤s := by
    change 0≤moment L 2
    rw [←rad_moments L hl]
    exact integral_nonneg fun _ => sq_nonneg _
  have hm : |m|≤16/Z δ := by
    rw [abs_of_nonneg hml]; change moment L 1≤_; rw [←rad_moments L hl]
    have H := rad_moment_uniform hδ hL 1; norm_num at H ⊢; exact H
  have hs : |s|≤128/Z δ := by
    rw [abs_of_nonneg hsl]; change moment L 2≤_; rw [←rad_moments L hl]
    have H := rad_moment_uniform hδ hL 2; norm_num at H; exact H
  have ZL : 0<Z L := Z_pos hl
  have z1 : Z L≤1 := by dsimp [Z]; linarith [Real.exp_pos (-L)]
  have z2 : Z δ≤Z L := by dsimp [Z]; have := Real.exp_le_exp.mpr (neg_le_neg hL); linarith
  have lgL : l≤0 := Real.log_nonpos ZL.le z1
  have lgD : Real.log (Z δ)≤l := Real.log_le_log hZ z2
  have hlg : |l|≤|Real.log (Z δ)| := by
    rw [abs_of_nonpos lgL,abs_of_nonpos (lgD.trans lgL)]; linarith
  have H16 : 0≤16/Z δ := by positivity
  have H128 : 0≤128/Z δ := by positivity
  have H3072 : 0≤3072/Z δ := by positivity
  have He : 0≤errorConstant δ := by unfold errorConstant; positivity
  have Hl : 0≤|Real.log (Z δ)| := abs_nonneg _
  have Hv0 : 0≤4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ)) := by positivity
  have M0_ge : 1≤M0 := by
    change 1≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [H16,H128,He,H3072,Hl,Hv0]
  have M0_nonneg : 0≤M0 := by linarith
  have Hm : |m|≤M0 := by
    change |m|≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [hm,H128,He,H3072,Hl,Hv0]
  have Hs : |s|≤M0 := by
    change |s|≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [hs,H16,He,H3072,Hl,Hv0]
  have Hlg : |l|≤M0 := by
    change |l|≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [hlg,H16,H128,He,H3072,Hv0]
  have Hr : |r|≤M0 := by
    change |r|≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [hr,H16,H128,H3072,Hl,Hv0]
  have Hu : |u|≤M0 := by
    change |u|≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [hu,H16,H128,He,Hl,Hv0]
  have Hv : |v|≤M0 := by
    change |v|≤1+16/Z δ+128/Z δ+errorConstant δ+3072/Z δ+|Real.log (Z δ)|+
      4*(Real.log (Z δ))^2*Real.exp (-2*Real.log (Z δ))
    linarith only [hv,H16,H128,He,H3072,Hl]
  have HM : M0≤M := by change M0≤100*M0^2; nlinarith only [M0_ge,mul_nonneg M0_nonneg (sub_nonneg.mpr M0_ge)]
  have hB : |HighDimTransfer.b m s|≤M := by
    have Hm' := abs_le.mp Hm
    have Hs' := abs_le.mp Hs
    have hsq : m^2≤M0^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr Hm'.2) (show 0≤M0+m by linarith)]
    dsimp [HighDimTransfer.b]
    change |(3*s-m^2)/4+m/8-15/128|≤100*M0^2
    rw [abs_le]
    constructor <;> nlinarith only [Hm'.1,Hm'.2,Hs'.1,Hs'.2,hsq,sq_nonneg m,M0_ge,mul_nonneg M0_nonneg (sub_nonneg.mpr M0_ge)]
  have ha : |HighDimTransfer.a m|≤M := by
    obtain ⟨hl,hu⟩ := abs_le.mp Hm
    dsimp [HighDimTransfer.a]
    change |-(m+1/8)|≤100*M0^2
    rw [abs_le]
    constructor <;> nlinarith only [hl,hu,M0_ge,mul_nonneg M0_nonneg (sub_nonneg.mpr M0_ge)]
  have hBB : |HighDimTransfer.radialB m s|≤M := by
    have Hm' := abs_le.mp Hm
    have Hs' := abs_le.mp Hs
    have hsq : m^2≤M0^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr Hm'.2) (show 0≤M0+m by linarith)]
    change |7/16+s-m^2-m|≤100*M0^2
    rw [abs_le]
    constructor <;> nlinarith only [Hm'.1,Hm'.2,Hs'.1,Hs'.2,hsq,sq_nonneg m,M0_ge,mul_nonneg M0_nonneg (sub_nonneg.mpr M0_ge)]
  have T := HighDimTransfer.normalized_remainder_bound h (HighDimTransfer.a m) (HighDimTransfer.b m s) (HighDimTransfer.radialB m s) r u l v M
    (by rw [abs_of_nonneg h0.le]; exact h1) (M0_ge.trans HM) ha hB hBB (Hr.trans HM) (Hu.trans HM) (Hlg.trans HM) (Hv.trans HM)
  dsimp only at T
  have H := HighDimTransfer.normalized_error h m s r u l v
  have H0 : (7/16+modelProfile L)=HighDimTransfer.radialB m s-l := by dsimp [modelProfile,HighDimTransfer.radialB,m,s,l]; ring
  unfold modelVariance
  rw [ev,eu,er,H0]
  change |(1-2*l*h+v*h^2)*2*((1-2*m*h+2*s*h^2+u*h^3)-(1+HighDimTransfer.a m*h+HighDimTransfer.b m s*h^2+r*h^3)^2)
      -(h/2+(HighDimTransfer.radialB m s-l)*h^2)|≤100*M^3*h^3
  rw [H]
  rw [show h/2+(HighDimTransfer.radialB m s-l)*h^2+
      (HighDimTransfer.R h m s r u-2*l*HighDimTransfer.radialB m s+v/2+
          h*(-2*l*HighDimTransfer.R h m s r u+v*HighDimTransfer.radialB m s)+h^2*v*HighDimTransfer.R h m s r u)*h^3-
      (h/2+(HighDimTransfer.radialB m s-l)*h^2) =
      (HighDimTransfer.R h m s r u-2*l*HighDimTransfer.radialB m s+v/2+
          h*(-2*l*HighDimTransfer.R h m s r u+v*HighDimTransfer.radialB m s)+h^2*v*HighDimTransfer.R h m s r u)*h^3 by ring,
      abs_mul,abs_of_nonneg (pow_nonneg h0.le 3)]
  exact mul_le_mul_of_nonneg_right T (pow_nonneg h0.le _)

theorem conditional_square (n : ℕ) (p : Pair) :
    (∫ z, (kernel (invD n) p z)^2 ∂HighDimBeta.weightedLaw n) =
      (coord p.1 (invD n)+coord p.2 (invD n))/2 := by
  let ν := HighDimBeta.weightedLaw n
  let _ : IsProbabilityMeasure ν := HighDimBeta.law_prob n
  let q := coord p.1 (invD n)
  let r := coord p.2 (invD n)
  let a := (q+r)/2
  let b := Real.sqrt (q*r)
  have hq := coord_pos p.1 (invD n)
  have hr := coord_pos p.2 (invD n)
  have hb : 0≤b := Real.sqrt_nonneg _
  have hab : b≤a := by
    have hc := C_ge_one p.1 p.2 (invD n)
    change 1≤(q+r)/(2*b) at hc
    have hbp : 0<b := Real.sqrt_pos.mpr (mul_pos hq hr)
    have hh := (le_div_iff₀ (show 0<2*b by positivity)).mp hc
    dsimp [a]; linarith
  have he : (∫ z,(kernel (invD n) p z)^2 ∂ν)=(∫ z,a-b*z ∂ν) := by
    apply integral_congr_ae
    filter_upwards [HighDimBeta.law_support n] with z hz
    change (Real.sqrt (a-b*z))^2 = a-b*z
    apply Real.sq_sqrt
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hb
    linarith
  rw [he,integral_sub (integrable_const a) ((by simpa using HighDimAngular.power_integrable ν (HighDimBeta.law_support n) 1 : Integrable (fun z:ℝ=>z) ν).const_mul b),
    integral_const_mul]
  change ((∫ _ : ℝ,a ∂ν)-b*(∫ z:ℝ,z ∂ν))=a
  rw [HighDimBeta.law_mean_zero]
  simp

theorem secondRaw_eq_nested {L : ℝ} (hL : 0<L) (n : ℕ) :
    (∫ p : Pair, (∫ z, (kernel (invD n) p z)^2 ∂HighDimBeta.weightedLaw n) ∂(radLaw L).prod (radLaw L))
      = secondRaw n L := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hL
  simp_rw [conditional_square]
  rw [integral_div]
  have i1 := pair_integrable hL (fun p=>coord p.1 (invD n)) (by dsimp [coord]; fun_prop)
  have i2 := pair_integrable hL (fun p=>coord p.2 (invD n)) (by dsimp [coord]; fun_prop)
  rw [integral_add i1 i2]
  let M := (radLaw L).prod (radLaw L)
  have H1 : (∫ p : Pair, coord p.1 (invD n) ∂M)=secondRaw n L := by
    calc
      _ = ∫ p:Pair, coord p.1 (invD n)*1 ∂M := by simp
      _ = _ := by
        have h := integral_prod_mul (μ:=radLaw L) (ν:=radLaw L) (fun t:ℝ=>coord t (invD n)) (fun _:ℝ=>(1:ℝ))
        rw [h]; simp [secondRaw]
  have H2 : (∫ p : Pair, coord p.2 (invD n) ∂M)=secondRaw n L := by
    calc
      _ = ∫ p:Pair, (1:ℝ)*coord p.2 (invD n) ∂M := by simp
      _ = _ := by
        have h := integral_prod_mul (μ:=radLaw L) (ν:=radLaw L) (fun _:ℝ=>(1:ℝ)) (fun t:ℝ=>coord t (invD n))
        rw [h]; simp [secondRaw]
  change ((∫ p : Pair, coord p.1 (invD n) ∂M)+(∫ p : Pair, coord p.2 (invD n) ∂M))/2=_
  rw [H1,H2]; ring

/-- This records the actual first and second moment variance of the model's normalized
distance kernel, without relying on an assumed second-moment identity. -/
theorem modelVariance_eq_nested {L : ℝ} (hL : 0<L) (n : ℕ) :
    modelVariance n L=volumeScale n L*2*
      ((∫ p : Pair, (∫ z, (kernel (invD n) p z)^2 ∂HighDimBeta.weightedLaw n) ∂(radLaw L).prod (radLaw L))-
        (∫ p : Pair, (∫ z,kernel (invD n) p z ∂HighDimBeta.weightedLaw n) ∂(radLaw L).prod (radLaw L))^2) := by
  rw [modelVariance,secondRaw_eq_nested hL,meanRaw]
  rfl

#print axioms modelVariance_eq_nested
#print axioms model_variance_uniform
end DistanceVariance.HighDimExpectation
