module
public import problems.erdos_0983.lean.growth.MiddleScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem middle_zero_margin_eventual {a β η:ℝ} {m D:ℕ→ℕ} {K:ℕ→ℝ}
    (ha:a≤1/2) (hη:0<η) (hβ:2/3-a+32*η≤β)
    (hm:Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 a))
    (hK:Tendsto (fun n=>log (K n)/X n) atTop (𝓝 β))
    (hD:Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η)) :
    ∀ᶠ n in atTop,∀ d:ℕ,1≤d→
       log 4096+log (D n:ℝ)<
       log (m n:ℝ)+(d:ℝ)*log (K n)-X n+X n/((d:ℝ)+2)-(d:ℝ)*log 2 := by
  filter_upwards [hm.eventually_const_lt (show a-η<a by linarith),
    hK.eventually_const_lt (show β-η<β by linarith),
    hD.eventually_lt_const (show η<2*η by linarith),
    X_tendsto.eventually_gt_atTop 0,
    X_tendsto.eventually_gt_atTop (log 4096/η),
    X_tendsto.eventually_gt_atTop (log 2/η)] with n hm' hK' hD' hX hC h2
  intro d hd
  have Hm := (lt_div_iff₀ hX).mp hm'
  have HK := (lt_div_iff₀ hX).mp hK'
  have HD := (div_lt_iff₀ hX).mp hD'
  have HC := (div_lt_iff₀ hη).mp hC
  have H2 := (div_lt_iff₀ hη).mp h2
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have hKlo : (2/3-a+30*η)*X n≤log (K n)-log 2 := by nlinarith only [HK,H2,mul_le_mul_of_nonneg_right hβ hX.le]
  have HdK := mul_le_mul_of_nonneg_left hKlo (show 0≤(d:ℝ) by positivity)
  have Hgap := mul_nonneg (middle_zero_base ha hd) hX.le
  have heq : (a+(d:ℝ)*(2/3-a)-1+1/((d:ℝ)+2))*X n =
      a*X n+(d:ℝ)*((2/3-a)*X n)-X n+X n/((d:ℝ)+2) := by field_simp
  rw [heq] at Hgap
  nlinarith only [Hm,HD,HC,HdK,Hgap,mul_nonneg (mul_nonneg hη.le hX.le) (show 0≤(d:ℝ)-1 by linarith),mul_pos hη hX]

theorem middle_union_margin_eventual {a β η b:ℝ} {m B D:ℕ→ℕ} {K:ℕ→ℝ}
    (ha:1/3≤a) (ha':a≤1/2) (hη:0<η) (hb:a-8*η<b)
    (hβ:3/4-5*a/4+32*η≤β)
    (hm:Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 a))
    (hB:Tendsto (fun n=>log (B n:ℝ)/X n) atTop (𝓝 b))
    (hK:Tendsto (fun n=>log (K n)/X n) atTop (𝓝 β))
    (hD:Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η)) :
    ∀ᶠ n in atTop,∀ d:ℕ,2≤d→
       log 4096+log (D n:ℝ)<
       log (m n:ℝ)-2*(X n-log (B n:ℝ))+2*(X n-log (B n:ℝ))/((d:ℝ)+2)+
       (d:ℝ)*(log (K n)-log 2) := by
  filter_upwards [hm.eventually_const_lt (show a-η<a by linarith),
    hB.eventually_const_lt (show a-9*η<b by linarith),
    hK.eventually_const_lt (show β-η<β by linarith),
    hD.eventually_lt_const (show η<2*η by linarith),
    X_tendsto.eventually_gt_atTop 0,
    X_tendsto.eventually_gt_atTop (log 4096/η),
    X_tendsto.eventually_gt_atTop (log 2/η)] with n hm' hB' hK' hD' hX hC h2
  intro d hd
  have Hm := (lt_div_iff₀ hX).mp hm'
  have HB := (lt_div_iff₀ hX).mp hB'
  have HK := (lt_div_iff₀ hX).mp hK'
  have HD := (div_lt_iff₀ hX).mp hD'
  have HC := (div_lt_iff₀ hη).mp hC
  have H2 := (div_lt_iff₀ hη).mp h2
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hKlo : (3/4-5*a/4+30*η)*X n≤log (K n)-log 2 := by nlinarith only [HK,H2,mul_le_mul_of_nonneg_right hβ hX.le]
  have HdK := mul_le_mul_of_nonneg_left hKlo (show 0≤(d:ℝ) by positivity)
  have Hgap := mul_nonneg (middle_union_base ha ha' hd) hX.le
  have heq : (a-2*(1-a)+2*(1-a)/((d:ℝ)+2)+(d:ℝ)*(3/4-5*a/4))*X n =
      a*X n-2*(X n-a*X n)+2*(X n-a*X n)/((d:ℝ)+2)+(d:ℝ)*((3/4-5*a/4)*X n) := by field_simp
  rw [heq] at Hgap
  let c := 2-2/((d:ℝ)+2)
  have hc : 0≤c := by
    dsimp [c]
    have H : 2/((d:ℝ)+2)≤2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hc2 : c≤2 := by
    dsimp [c]
    have H : 0≤2/((d:ℝ)+2) := by positivity
    linarith
  have Hcost : (X n-log (B n:ℝ))*c≤(X n-a*X n)*c+18*η*X n := by
    have H := mul_le_mul_of_nonneg_right (show X n-log (B n:ℝ)≤X n-a*X n+9*η*X n by nlinarith only [HB]) hc
    have J := mul_le_mul_of_nonneg_left hc2 (by positivity : 0≤9*η*X n)
    nlinarith only [H,J]
  have hcosteq (x:ℝ) : x*c=2*x-2*x/((d:ℝ)+2) := by dsimp [c]; ring
  rw [hcosteq,hcosteq] at Hcost
  nlinarith only [Hm,HD,HC,HdK,Hgap,Hcost,mul_nonneg (mul_nonneg hη.le hX.le) (show 0≤(d:ℝ)-2 by linarith),mul_pos hη hX]

theorem middle_triple_margin_eventual {a β η b:ℝ} {m B D:ℕ→ℕ} {K:ℕ→ℝ}
    (hη:0<η) (hb:a-8*η<b)
    (hβ:3/4-5*a/4+32*η≤β)
    (hm:Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 a))
    (hB:Tendsto (fun n=>log (B n:ℝ)/X n) atTop (𝓝 b))
    (hK:Tendsto (fun n=>log (K n)/X n) atTop (𝓝 β))
    (hD:Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η)) :
    ∀ᶠ n in atTop,
       log 4096+log (D n:ℝ)<log (m n:ℝ)+log (K n)-(3*X n-log (B n:ℝ))/4 := by
  filter_upwards [hm.eventually_const_lt (show a-η<a by linarith),
    hB.eventually_const_lt (show a-9*η<b by linarith),
    hK.eventually_const_lt (show β-η<β by linarith),
    hD.eventually_lt_const (show η<2*η by linarith),
    X_tendsto.eventually_gt_atTop 0,
    X_tendsto.eventually_gt_atTop (log 4096/η)] with n hm' hB' hK' hD' hX hC
  have Hm := (lt_div_iff₀ hX).mp hm'
  have HB := (lt_div_iff₀ hX).mp hB'
  have HK := (lt_div_iff₀ hX).mp hK'
  have HD := (div_lt_iff₀ hX).mp hD'
  have HC := (div_lt_iff₀ hη).mp hC
  nlinarith only [Hm,HB,HK,HD,HC,mul_le_mul_of_nonneg_right hβ hX.le,mul_pos hη hX]

theorem middle_parameters {a c:ℝ} (ha:1/3<a) (ha':a<1/2)
    (hc:max (2/3-a) (5/4-9*a/4)<c) :
    ∃ η b β₀ β₁ γ:ℝ,
      0<η ∧ 1/3<b ∧ a-8*η<b ∧ b+2*η<a ∧
      0<β₀ ∧ 2/3-a+32*η≤β₀ ∧ β₀+2*η<b ∧ β₀<c ∧
      0<β₁ ∧ 3/4-5*a/4+32*η≤β₁ ∧ β₁+2*η<b ∧ 1-2*b<β₁ ∧
      1/2-b<γ ∧ γ+β₁<c := by
  have hc0 : 2/3-a<c := (le_max_left _ _).trans_lt hc
  have hc1 : 5/4-9*a/4<c := (le_max_right _ _).trans_lt hc
  let e := min (a-1/3) (min (c-(2/3-a)) (c-(5/4-9*a/4)))
  have he : 0<e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have haE : e≤a-1/3 := min_le_left _ _
  have hcE : e≤c-(2/3-a) := (min_le_right _ _).trans (min_le_left _ _)
  have hcE' : e≤c-(5/4-9*a/4) := (min_le_right _ _).trans (min_le_right _ _)
  let η := e/1000
  let b := a-4*η
  refine ⟨η,b,2/3-a+32*η,3/4-5*a/4+32*η,1/2-b+η,?_⟩
  dsimp [η,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms middle_zero_margin_eventual
#print axioms middle_union_margin_eventual
#print axioms middle_triple_margin_eventual
#print axioms middle_parameters
end Erdos983Intermediate.Growth
