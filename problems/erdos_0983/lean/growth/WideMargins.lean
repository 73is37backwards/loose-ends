module
public import problems.erdos_0983.lean.growth.WideScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology
theorem wide_low_rate_gap {a β η:ℝ} (ha:1/2≤a)
    (hη:0<η) (hηa:4*η≤a-1/2) (hηβ:4*η≤β-polyExponent a) (d:ℕ) :
    4*η≤a+(d:ℝ)*β-1+1/((d:ℝ)+2) := by
  by_cases hd:d=0
  · subst d
    norm_num
    linarith
  have hdpos : 0<d := by omega
  have hdR : (0:ℝ)<d := by exact_mod_cast hdpos
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hdpos
  have H := wideRate_le_exponent ha (d:=d+2) (by omega)
  unfold polyRate at H
  push_cast at H
  rw [show (d:ℝ)+2-2=(d:ℝ) by ring] at H
  have H' := (div_le_iff₀ hdR).mp H
  have J := mul_le_mul_of_nonneg_right hηβ hdR.le
  nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hd1)]

theorem wide_union_rate_gap {a β η:ℝ} (ha:1/2≤a)
    (hη:0<η) (hηa:4*η≤a-1/2) (hηβ:4*η≤β-polyExponent a) (d:ℕ) :
    4*η≤a-2*(1-a)+2*(1-a)/((d:ℝ)+2)+(d:ℝ)*β := by
  by_cases hd:d=0
  · subst d
    norm_num
    linarith
  have hdpos : 0<d := by omega
  have hdR : (0:ℝ)<d := by exact_mod_cast hdpos
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hdpos
  have H := wideRate_le_exponent ha (d:=d+2) (by omega)
  unfold polyRate at H
  push_cast at H
  rw [show (d:ℝ)+2-2=(d:ℝ) by ring] at H
  have H' := (div_le_iff₀ hdR).mp H
  have J := mul_le_mul_of_nonneg_right hηβ hdR.le
  have hden : 0<(d:ℝ)+2 := by positivity
  have hA : 0≤2*a-1 := by linarith
  have hden1 : 0≤(d:ℝ)+1 := by positivity
  have J' : 0≤2*a-1+(1-2*a)/((d:ℝ)+2) := by
    apply (mul_le_mul_iff_right₀ hden).mp
    field_simp [hden.ne']
    nlinarith [mul_nonneg hA hden1]
  have J'' : 0≤2*a-1+2*(1-a)/((d:ℝ)+2)-1/((d:ℝ)+2) := by
    convert J' using 1
    field_simp
    ring
  nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hd1)]

theorem wide_low_margin_eventual {a β η:ℝ} {m D:ℕ→ℕ} {K:ℕ→ℝ} {D0:ℕ}
    (ha:1/2≤a) (hη:0<η) (hηa:4*η≤a-1/2) (hηβ:4*η≤β-polyExponent a)
    (hm:Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 a))
    (hK:Tendsto (fun n=>log (K n)/X n) atTop (𝓝 β))
    (hD:Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η)) :
    ∀ᶠ n in atTop, ∀ d≤D0,
      2*(log (m n:ℝ)+(d:ℝ)*log (K n)-X n+X n/((d:ℝ)+2)-(d:ℝ)*log 2)>
        2*(log 4096+log (D n:ℝ)) := by
  let ε := η/(4*((D0:ℝ)+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε' : ε*((D0:ℝ)+1)=η/4 := by dsimp [ε]; field_simp
  have hεsmall : ε≤η/4 := by
    have H := mul_nonneg hε.le (show 0≤(D0:ℝ) by positivity)
    nlinarith only [H,hε']
  filter_upwards [hm.eventually_const_lt (show a-ε<a by linarith),
    hK.eventually_const_lt (show β-ε<β by linarith),
    hD.eventually_lt_const (show η<2*η by linarith),
    X_tendsto.eventually_gt_atTop 0,
    X_tendsto.eventually_gt_atTop (((D0:ℝ)*log 2+log 4096)/η)] with n hm' hK' hD' hX hlarge
  intro d hd
  have hdR : (d:ℝ)≤D0 := by exact_mod_cast hd
  have Hm := (lt_div_iff₀ hX).mp hm'
  have HK := (lt_div_iff₀ hX).mp hK'
  have HD := (div_lt_iff₀ hX).mp hD'
  have HL := (div_lt_iff₀ hη).mp hlarge
  have Hgap := wide_low_rate_gap ha hη hηa hηβ d
  have Hgap' := mul_le_mul_of_nonneg_right Hgap hX.le
  have Heps := mul_le_mul_of_nonneg_left (show (d:ℝ)+1≤(D0:ℝ)+1 by linarith) hε.le
  rw [hε'] at Heps
  have HE := mul_le_mul_of_nonneg_right Heps hX.le
  have Hlog := mul_le_mul_of_nonneg_right hdR (Real.log_nonneg (by norm_num: (1:ℝ)≤2))
  have HK' := mul_le_mul_of_nonneg_left HK.le (show 0≤(d:ℝ) by positivity)
  have heq : (a+(d:ℝ)*β-1+1/((d:ℝ)+2))*X n =
      a*X n+(d:ℝ)*(β*X n)-X n+X n/((d:ℝ)+2) := by field_simp
  rw [heq] at Hgap'
  nlinarith only [Hm,HK',HD,HL,Hgap',HE,Hlog,mul_pos hη hX]

theorem wide_high_margin_eventual {a β η b:ℝ} {m B D:ℕ→ℕ} {K:ℕ→ℝ}
    (ha:1/2≤a) (hη:0<η) (hηa:16*η≤a-1/2) (hηβ:16*η≤β-polyExponent a)
    (hb:a-η<b)
    (hm:Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 a))
    (hB:Tendsto (fun n=>log (B n:ℝ)/X n) atTop (𝓝 b))
    (hK:Tendsto (fun n=>log (K n)/X n) atTop (𝓝 β))
    (hD:Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η)) :
    ∀ᶠ n in atTop, ∀ d:ℕ,
      log 4096+log (D n:ℝ)<
      log (m n:ℝ)-2*(X n-log (B n:ℝ))+2*(X n-log (B n:ℝ))/((d:ℝ)+2)+
        (d:ℝ)*(log (K n)-log 2) := by
  have hb' : a-2*η<b := by linarith
  filter_upwards [hm.eventually_const_lt (show a-η<a by linarith),
    hB.eventually_const_lt hb',
    hK.eventually_const_lt (show β-η/2<β by linarith),
    hD.eventually_lt_const (show η<2*η by linarith),
    X_tendsto.eventually_gt_atTop 0,
    X_tendsto.eventually_gt_atTop (log 4096/η),
    X_tendsto.eventually_gt_atTop (log 2/(η/2))] with n hm' hB' hK' hD' hX hC h2
  intro d
  have Hm := (lt_div_iff₀ hX).mp hm'
  have HB := (lt_div_iff₀ hX).mp hB'
  have HK := (lt_div_iff₀ hX).mp hK'
  have HD := (div_lt_iff₀ hX).mp hD'
  have HC := (div_lt_iff₀ hη).mp hC
  have H2 := (div_lt_iff₀ (show 0<η/2 by positivity)).mp h2
  have hKlo : (β-η)*X n≤log (K n)-log 2 := by nlinarith only [HK,H2]
  have HdK := mul_le_mul_of_nonneg_left hKlo (show 0≤(d:ℝ) by positivity)
  have Hgap := wide_union_rate_gap (β:=β-η) (η:=2*η) ha (by positivity)
    (by linarith) (by linarith) d
  have Hgap' := mul_le_mul_of_nonneg_right Hgap hX.le
  have heq : (a-2*(1-a)+2*(1-a)/((d:ℝ)+2)+(d:ℝ)*(β-η))*X n =
      a*X n-2*(X n-a*X n)+2*(X n-a*X n)/((d:ℝ)+2)+(d:ℝ)*((β-η)*X n) := by
    field_simp
  rw [heq] at Hgap'
  let h := X n-log (B n:ℝ)
  let h0 := X n-a*X n
  have Hh : h≤h0+2*η*X n := by dsimp [h,h0]; nlinarith only [HB]
  have hp : 0<(d:ℝ)+2 := by positivity
  have hcoef : 0≤2-2/((d:ℝ)+2) := by
    have H : (2:ℝ)/((d:ℝ)+2)≤2 := (div_le_iff₀ hp).mpr (by nlinarith [show 0≤(d:ℝ) by positivity])
    linarith
  have Hh' := mul_le_mul_of_nonneg_right Hh hcoef
  have Hloss : -2*h0+2*h0/((d:ℝ)+2)-4*η*X n≤-2*h+2*h/((d:ℝ)+2) := by
    have hpos : 0≤4*η*X n/((d:ℝ)+2) := by positivity
    rw [show (h0+2*η*X n)*(2-2/((d:ℝ)+2)) =
        2*h0-2*h0/((d:ℝ)+2)+4*η*X n-4*η*X n/((d:ℝ)+2) by ring] at Hh'
    rw [show h*(2-2/((d:ℝ)+2))=2*h-2*h/((d:ℝ)+2) by ring] at Hh'
    linarith only [Hh',hpos]
  change log 4096+log (D n:ℝ)<log (m n:ℝ)-2*h+2*h/((d:ℝ)+2)+(d:ℝ)*(log (K n)-log 2)
  have Hgap'' : 8*η*X n≤a*X n-2*h0+2*h0/((d:ℝ)+2)+(d:ℝ)*((β-η)*X n) := by
    dsimp [h0]
    convert Hgap' using 1; ring
  nlinarith only [Hm,HD,HC,Hgap'',Hloss,HdK,mul_pos hη hX]


#print axioms wide_low_rate_gap
#print axioms wide_union_rate_gap
#print axioms wide_low_margin_eventual
#print axioms wide_high_margin_eventual
end Erdos983Intermediate.Growth
