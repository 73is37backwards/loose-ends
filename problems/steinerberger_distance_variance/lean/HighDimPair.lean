module

public import problems.steinerberger_distance_variance.lean.HighDimTaylor
public import problems.steinerberger_distance_variance.lean.HighDimBeta
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimPair
open MeasureTheory
def coord (t h : ℝ) : ℝ := Real.exp (-2*t*h)
def W (t u : ℝ) : ℝ := t+u
def A (t u : ℝ) : ℝ := (t+u)/2
def B (t u : ℝ) : ℝ := (3*t^2+3*u^2-2*t*u)/8
def F (t u h : ℝ) : ℝ := Real.sqrt ((coord t h+coord u h)/2)
def C (t u h : ℝ) : ℝ := (coord t h+coord u h)/(2*Real.sqrt (coord t h*coord u h))
def G (t u h : ℝ) : ℝ := (C t u h)⁻¹
theorem coord_pos (t h : ℝ) : 0<coord t h := Real.exp_pos _
theorem coord_le_one {t h : ℝ} (ht : 0≤t) (hh : 0≤h) : coord t h≤1 := by
  dsimp [coord]
  rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
theorem C_ge_one (t u h : ℝ) : 1≤C t u h := by
  have ht := coord_pos t h
  have hu := coord_pos u h
  have hs : 0<Real.sqrt (coord t h*coord u h) := Real.sqrt_pos.mpr (by positivity)
  have he := Real.sq_sqrt (mul_nonneg ht.le hu.le)
  unfold C
  apply (le_div_iff₀ (by positivity)).2
  have hh : (2*Real.sqrt (coord t h*coord u h))^2≤(coord t h+coord u h)^2 := by
    nlinarith [sq_nonneg (coord t h-coord u h)]
  nlinarith [sq_nonneg (2*Real.sqrt (coord t h*coord u h)-(coord t h+coord u h))]
theorem G_bounds (t u h : ℝ) : 0≤G t u h ∧ G t u h≤1 := by
  have hc := C_ge_one t u h
  have hcp : 0<C t u h := by linarith
  exact ⟨inv_nonneg.mpr hcp.le, inv_le_one_of_one_le₀ hc⟩

theorem coord_diff_le {t u h : ℝ} (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) :
    |coord t h-coord u h|≤2*W t u*h*(coord t h+coord u h) := by
  have one_sided (p q : ℝ) (hp : 0≤p) (hpq : p≤q) :
      0≤coord p h-coord q h ∧ coord p h-coord q h ≤ 2*(p+q)*h*(coord p h+coord q h) := by
    have hh' : 0≤2*(q-p)*h := by positivity
    have e : coord q h=coord p h*Real.exp (- (2*(q-p)*h)) := by
      dsimp [coord]; rw [←Real.exp_add]; congr 1; ring
    obtain ⟨h0,h1⟩ := HighDimTaylor.exp_neg_zero _ hh'
    have hpos := coord_pos p h
    have hposq := coord_pos q h
    constructor
    · rw [e]; nlinarith [mul_nonneg h0 hpos.le]
    · have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h3 : 2*(q-p)*h*coord p h ≤ 2*(p+q)*h*(coord p h+coord q h) := by
        have hpp : 0≤q := hp.trans hpq
        have hhpp : 2*(q-p)*h≤2*(p+q)*h := by nlinarith
        gcongr; linarith
      rw [e] at *
      nlinarith only [h2,h3]
  rcases le_total t u with htu|hut
  · obtain ⟨h1,h2⟩ := one_sided t u ht htu
    simpa [abs_of_nonneg h1,W] using h2
  · obtain ⟨h1,h2⟩ := one_sided u t hu hut
    have he : |coord t h-coord u h|=coord u h-coord t h := by rw [←abs_neg,neg_sub,abs_of_nonneg h1]
    rw [he]; simpa [W,add_comm] using h2

theorem G_sq_error {t u h : ℝ} (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) :
    0≤1-(G t u h)^2 ∧ 1-(G t u h)^2≤4*(W t u)^2*h^2 := by
  obtain ⟨hg0,hg1⟩ := G_bounds t u h
  have ht' := coord_pos t h
  have hu' := coord_pos u h
  have hsum : 0<coord t h+coord u h := add_pos ht' hu'
  have hs := Real.sq_sqrt (mul_nonneg ht'.le hu'.le)
  have he : 1-(G t u h)^2=((coord t h-coord u h)/(coord t h+coord u h))^2 := by
    unfold G C; rw [inv_div,div_pow,mul_pow,hs]
    field_simp [hsum.ne']; ring
  have hdiff : |coord t h-coord u h|/(coord t h+coord u h)≤2*W t u*h := (div_le_iff₀ hsum).mpr ?_
  · have hh' : 0≤2*W t u*h := by dsimp [W]; positivity
    have hbound : |(coord t h-coord u h)/(coord t h+coord u h)|≤2*W t u*h := by
      rw [abs_div,abs_of_pos hsum]; exact hdiff
    have hh'' := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs] at hh''
    rw [he]; constructor
    · positivity
    · nlinarith
  · simpa [mul_assoc] using coord_diff_le ht hu hh

theorem F_bounds {t u h : ℝ} (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) :
    0≤F t u h ∧ F t u h≤1 ∧ 1-F t u h≤W t u*h := by
  have hp := coord_pos t h
  have hq := coord_pos u h
  have hf0 : 0≤F t u h := Real.sqrt_nonneg _
  have hf1 : F t u h≤1 := Real.sqrt_le_one.mpr (by linarith [coord_le_one ht hh,coord_le_one hu hh])
  have hs : (F t u h)^2=(coord t h+coord u h)/2 := Real.sq_sqrt (by positivity)
  have H := HighDimTaylor.exp_neg_zero (2*t*h) (by positivity)
  have J := HighDimTaylor.exp_neg_zero (2*u*h) (by positivity)
  refine ⟨hf0,hf1,?_⟩
  have H0 : (F t u h)^2≤F t u h := by nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hf1)]
  dsimp [coord] at hs
  rw [show -(2*t*h)= -2*t*h by ring] at H
  rw [show -(2*u*h)= -2*u*h by ring] at J
  dsimp [W]; linarith

theorem F_taylor {t u h : ℝ} (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) :
    |F t u h-(1-A t u*h+B t u*h^2)|≤4*(W t u)^3*h^3 :=
  HighDimTaylor.radial_pair_second t u h ht hu hh

theorem F_G2_first {t u h : ℝ} (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) (hh1 : h≤1) :
    |F t u h*(G t u h)^2-(1-A t u*h)|≤(5*(W t u)^2+4*(W t u)^3)*h^2 := by
  let f := F t u h
  let g := G t u h
  let w := W t u
  have hw : 0≤w := by dsimp [w,W]; linarith
  obtain ⟨hf0,hf1,hf⟩ := F_bounds ht hu hh
  obtain ⟨hg0,hg1⟩ := G_sq_error ht hu hh
  have hfg : |f*g^2-f|≤4*w^2*h^2 := by
    have h : f*g^2-f=-(f*(1-g^2)) := by ring
    rw [h,abs_neg,abs_of_nonneg (mul_nonneg hf0 hg0)]
    exact (mul_le_mul_of_nonneg_right hf1 hg0).trans (by simpa using hg1)
  have hB : 0≤B t u ∧ B t u≤w^2 := by dsimp [B,w,W]; constructor <;> nlinarith [sq_nonneg (t-u),mul_nonneg ht hu]
  have hr := F_taylor ht hu hh
  have hu1 : |B t u*h^2|≤w^2*h^2 := by
    rw [abs_of_nonneg (mul_nonneg hB.1 (sq_nonneg h))]; gcongr; exact hB.2
  have hh2 : 4*w^3*h^3≤4*w^3*h^2 := by
    have H : h^3≤h^2 := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
    gcongr
  calc
    _ ≤ |f*g^2-f| + |f-(1-A t u*h)| := abs_sub_le _ _ _
    _ ≤ _ := by
      have hex : |f-(1-A t u*h)|≤|f-(1-A t u*h+B t u*h^2)|+|B t u*h^2| := by
        rw [show f-(1-A t u*h)=f-(1-A t u*h+B t u*h^2)+B t u*h^2 by ring]
        exact abs_add_le _ _
      change |f-(1-A t u*h+B t u*h^2)|≤4*w^3*h^3 at hr
      nlinarith

theorem F_G4_zero {t u h : ℝ} (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) (hh1 : h≤1) :
    |F t u h*(G t u h)^4-1|≤(W t u+8*(W t u)^2)*h := by
  let f := F t u h
  let g := G t u h
  let w := W t u
  have hw : 0≤w := by dsimp [w,W]; linarith
  obtain ⟨hf0,hf1,hf⟩ := F_bounds ht hu hh
  obtain ⟨hg0,hg1⟩ := G_sq_error ht hu hh
  have hg4 : 0≤g^4 ∧ g^4≤1 := by
    have hhg := G_bounds t u h
    exact ⟨by positivity,pow_le_one₀ hhg.1 hhg.2⟩
  have h1 : 0≤1-f*g^4 := by
    nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hg4.2)]
  have he : |f*g^4-1| = 1-f*g^4 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have h2 : 1-g^4≤2*(1-g^2) := by nlinarith [sq_nonneg (1-g^2)]
  have h3 : f*(1-g^4)≤1-g^4 := by
    exact (mul_le_mul_of_nonneg_right hf1 (sub_nonneg.mpr hg4.2)).trans_eq (one_mul _)
  have h4 : 8*w^2*h^2≤8*w^2*h := by gcongr; nlinarith [mul_nonneg hh (sub_nonneg.mpr hh1)]
  change 1-f≤w*h at hf
  change 1-g^2≤4*w^2*h^2 at hg1
  change |f*g^4-1|≤_
  rw [he]
  nlinarith

set_option maxHeartbeats 600000 in
/-- The angular integration of a single normalized radial pair, with a uniform cubic
error in reciprocal dimension. No restriction on the magnitudes of t and u. -/
theorem integrated_pair (n : ℕ) {t u : ℝ} (ht : 0≤t) (hu : 0≤u) :
    let d := (n:ℝ)+3
    let h := 1/d
    let c := C t u h
    let f := F t u h
    let k := (∫ z,Real.sqrt (c-z) ∂HighDimBeta.weightedLaw n)/Real.sqrt c
    |f*k-(1-(A t u+1/8)*h+(B t u+A t u/8-15/128)*h^2)|
      ≤ 25*(1+W t u+W t u^2+W t u^3)*h^3 := by
  let d := (n:ℝ)+3
  let h := 1/d
  let c := C t u h
  let f := F t u h
  let g := G t u h
  let k := (∫ z,Real.sqrt (c-z) ∂HighDimBeta.weightedLaw n)/Real.sqrt c
  let w := W t u
  have hd : 0<d := by dsimp [d]; positivity
  have h0 : 0<h := by dsimp [h]; positivity
  have h1 : h≤1 := by dsimp [h]; rw [div_le_one hd]; dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hc : 1≤c := C_ge_one t u h
  have hcp : 0<c := by linarith
  obtain ⟨hf0,hf1,_⟩ := F_bounds ht hu h0.le
  obtain ⟨hg0,hg1⟩ := G_bounds t u h
  have hw : 0≤w := by dsimp [w,W]; linarith
  let p := 1-1/(8*d*c^2)-15/(128*d*(d+2)*c^4)
  have he := HighDimBeta.beta_angular_bound n c hc
  change 0≤p-k ∧ p-k≤15/d^3 at he
  have ed : 15/d^3=15*h^3 := by dsimp [h]; rw [div_pow]; ring
  have herr : |f*k-f*p|≤15*h^3 := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hf0]
    have heq : |k-p|=p-k := by rw [abs_of_nonpos (by linarith [he.1])]; ring
    rw [heq]
    have HH := mul_le_mul_of_nonneg_right hf1 he.1
    rw [ed] at he
    linarith
  let Q := 15/(128*d*(d+2))
  have p_eq : p=1-h/8*g^2-Q*g^4 := by dsimp [p,h,Q,g,G,c]; field_simp
  have q_eq : Q=(15/128)*h^2/(1+2*h) := by dsimp [Q,h]; field_simp
  have q_bound : |Q-(15/128)*h^2|≤h^3 := by
    rw [q_eq]
    have hpos : 0<1+2*h := by linarith
    have hh : (15/128:ℝ)*h^2/(1+2*h)-(15/128)*h^2 = -(30/128)*h^3/(1+2*h) := by field_simp; ring
    rw [hh,abs_div,abs_of_nonneg hpos.le,abs_of_nonpos (by nlinarith [pow_nonneg h0.le 3])]
    apply (div_le_iff₀ hpos).2
    nlinarith [pow_nonneg h0.le 3,pow_nonneg h0.le 4]
  have htg := F_G2_first ht hu h0.le h1
  have ht4 := F_G4_zero ht hu h0.le h1
  have htF := F_taylor ht hu h0.le
  change |f*g^2-(1-A t u*h)|≤(5*w^2+4*w^3)*h^2 at htg
  change |f*g^4-1|≤(w+8*w^2)*h at ht4
  change |f-(1-A t u*h+B t u*h^2)|≤4*w^3*h^3 at htF
  have hfg : 0≤f*g^4 ∧ f*g^4≤1 := by
    exact ⟨mul_nonneg hf0 (pow_nonneg hg0 _),(mul_le_mul hf1 (pow_le_one₀ hg0 hg1) (pow_nonneg hg0 _) zero_le_one).trans_eq (one_mul _)⟩
  have hQ : |Q*(f*g^4)-(15/128)*h^2|≤h^3+(15/128)*(w+8*w^2)*h^3 := by
    rw [show Q*(f*g^4)-(15/128)*h^2=(Q-(15/128)*h^2)*(f*g^4)+(15/128)*h^2*(f*g^4-1) by ring]
    have H := abs_add_le ((Q-(15/128)*h^2)*(f*g^4)) ((15/128)*h^2*(f*g^4-1))
    have hA : |(Q-(15/128)*h^2)*(f*g^4)|≤h^3 := by
      rw [abs_mul,abs_of_nonneg hfg.1]; exact (mul_le_mul q_bound hfg.2 hfg.1 (by positivity)).trans_eq (mul_one _)
    have hB : |(15/128)*h^2*(f*g^4-1)|≤(15/128)*(w+8*w^2)*h^3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(15/128:ℝ)*h^2)]
      nlinarith [mul_le_mul_of_nonneg_left ht4 (show 0≤(15/128:ℝ)*h^2 by positivity)]
    linarith
  let goal := 1-(A t u+1/8)*h+(B t u+A t u/8-15/128)*h^2
  have H : f*p-goal=(f-(1-A t u*h+B t u*h^2))-h/8*(f*g^2-(1-A t u*h))-(Q*(f*g^4)-(15/128)*h^2) := by
    rw [p_eq]; dsimp [goal]; ring
  have hmid : |f*p-goal|≤4*w^3*h^3+(5*w^2+4*w^3)*h^3/8+(h^3+(15/128)*(w+8*w^2)*h^3) := by
    rw [H]
    have j1 := abs_sub (f-(1-A t u*h+B t u*h^2)) (h/8*(f*g^2-(1-A t u*h)))
    have j2 := abs_sub ((f-(1-A t u*h+B t u*h^2))-h/8*(f*g^2-(1-A t u*h))) (Q*(f*g^4)-(15/128)*h^2)
    have j3 : |h/8*(f*g^2-(1-A t u*h))|≤(5*w^2+4*w^3)*h^3/8 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤h/8)]
      nlinarith [mul_le_mul_of_nonneg_left htg (show 0≤h/8 by positivity)]
    linarith
  change |f*k-goal|≤25*(1+w+w^2+w^3)*h^3
  have hh := abs_sub_le (f*k) (f*p) goal
  nlinarith [mul_nonneg hw (pow_nonneg h0.le 3),
    mul_nonneg (sq_nonneg w) (pow_nonneg h0.le 3),
    mul_nonneg (pow_nonneg hw 3) (pow_nonneg h0.le 3),pow_nonneg h0.le 3]

#print axioms integrated_pair
#print axioms G_sq_error
#print axioms F_G2_first
#print axioms F_G4_zero
end DistanceVariance.HighDimPair
