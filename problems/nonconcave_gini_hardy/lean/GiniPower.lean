module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic
set_option warningAsError true
@[expose] public section

open Set
open scoped BigOperators
namespace GiniHardy

noncomputable def C (u v : ℝ) : ℝ := ((v+1)/(u+1)) ^ (1/(v-u))
noncomputable def a (u v : ℝ) : ℝ := (v+1)/(v-u)
noncomputable def b (u v : ℝ) : ℝ := (u+1)/(v-u)
noncomputable def K (u v : ℝ) : ℝ := 1/((v+1)*(C u v)^u)
noncomputable def F (u v z : ℝ) : ℝ := a u v * z^(u+1) - b u v*z^(v+1)
noncomputable def H (u v z : ℝ) : ℝ := z + K u v * F u v z
noncomputable def ratio (u v A B : ℝ) : ℝ := (A/B)^(1/(v-u))
noncomputable def V (u v A B : ℝ) : ℝ := K u v * A^(a u v) * B^(-(b u v))

variable {u v : ℝ} (hu : 0 < u) (huv : u < v)

include hu huv in
theorem C_gt_one : 1 < C u v := by
  unfold C
  have hh : 1 < (v+1)/(u+1) := (lt_div_iff₀ (by linarith)).2 (by linarith)
  have he : 0 < 1/(v-u) := by positivity
  simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) hh he

include hu huv in
theorem C_power : C u v ^ (v-u) = (v+1)/(u+1) := by
  have hp : 0 ≤ (v+1)/(u+1) := div_nonneg (by linarith) (by linarith)
  unfold C
  rw [← Real.rpow_mul hp, one_div_mul_cancel (sub_ne_zero.mpr huv.ne'), Real.rpow_one]

include hu huv in
theorem K_pos : 0 < K u v := by
  unfold K
  have hC : 0 < C u v := lt_trans (by norm_num) (C_gt_one hu huv)
  exact one_div_pos.mpr (mul_pos (by linarith) (Real.rpow_pos_of_pos hC u))

theorem a_b_coeff : a u v * (u+1) = b u v * (v+1) := by
  unfold a b
  ring

theorem a_sub_one (huv : u<v) : a u v - 1 = b u v := by
  unfold a b
  field_simp [sub_ne_zero.mpr huv.ne']
  ring

theorem b_add_one (huv : u<v) : b u v + 1 = a u v := by
  linarith [a_sub_one huv]

include hu huv in
theorem coeff_pos : 0 < a u v*(u+1) := by
  unfold a
  exact mul_pos (div_pos (by linarith) (sub_pos.mpr huv)) (by linarith)

theorem F_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (F u v) (a u v * (u+1) * (z^u-z^v)) z := by
  have h₁ := (Real.hasDerivAt_rpow_const (x:=z) (p:=u+1) (Or.inl hz.ne')).const_mul (a u v)
  have h₂ := (Real.hasDerivAt_rpow_const (x:=z) (p:=v+1) (Or.inl hz.ne')).const_mul (b u v)
  have hd := h₁.sub h₂
  unfold F
  convert hd using 1
  rw [show u+1-1=u by ring, show v+1-1=v by ring]
  unfold a b
  ring

theorem H_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (H u v) (1+K u v*(a u v*(u+1))*(z^u-z^v)) z := by
  have hh := (hasDerivAt_id z).add ((F_deriv (u:=u) (v:=v) hz).const_mul (K u v))
  unfold H
  convert hh using 1
  · rfl
  · ring

include hu huv in
theorem critical_identity : K u v*(a u v*(u+1))*(C u v^v - C u v^u)=1 := by
  have hc : 0<C u v := lt_trans (by norm_num) (C_gt_one hu huv)
  have he : C u v^v = C u v^u*((v+1)/(u+1)) := by
    rw [← C_power hu huv, ← Real.rpow_add hc]; congr 1; ring
  rw [he,K,a]
  have hcu := Real.rpow_pos_of_pos hc u
  field_simp [hcu.ne',show v+1≠0 by linarith,show u+1≠0 by linarith,sub_ne_zero.mpr huv.ne']
  ring

include hu huv in
theorem H_at_C : H u v (C u v) = C u v := by
  have hc : 0<C u v := lt_trans (by norm_num) (C_gt_one hu huv)
  have he : C u v^(v+1) = C u v^(u+1)*((v+1)/(u+1)) := by
    rw [← C_power hu huv, ← Real.rpow_add hc]; congr 1; ring
  unfold H F
  rw [he]
  have hh : a u v * C u v^(u+1)-b u v*(C u v^(u+1)*((v+1)/(u+1)))=0 := by
    unfold a b
    field_simp [show u+1≠0 by linarith,sub_ne_zero.mpr huv.ne']
    ring
  rw [hh,mul_zero,add_zero]

include hu huv in
theorem diff_mono : MonotoneOn (fun z : ℝ => z^v-z^u) (Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
  have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
  have fact (z:ℝ) (hz:0<z) : z^v-z^u=z^u*(z^(v-u)-1) := by
    have hh : z^v=z^u*z^(v-u) := by rw [← Real.rpow_add hz]; congr 1; ring
    rw [hh]; ring
  change x^v-x^u≤y^v-y^u
  rw [fact x hx0,fact y hy0]
  have h1 : 0≤x^(v-u)-1 := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) (mem_Ici.mp hx) (sub_nonneg.mpr huv.le)
    rw [Real.one_rpow] at h; linarith
  exact mul_le_mul (Real.rpow_le_rpow hx0.le hxy hu.le)
    (sub_le_sub_right (Real.rpow_le_rpow hx0.le hxy (sub_nonneg.mpr huv.le)) _)
    h1 (Real.rpow_nonneg hy0.le _)

include hu huv in
theorem H_max {z : ℝ} (hz : 0 < z) : H u v z ≤ C u v := by
  have hc := C_gt_one hu huv
  have hk := K_pos hu huv
  have hcoef := coeff_pos hu huv
  have hcrit := critical_identity hu huv
  have hcont {l r : ℝ} (hl:0<l) : ContinuousOn (H u v) (Icc l r) := by
    intro x hx
    exact (H_deriv (u:=u) (v:=v) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff {l r : ℝ} (hl:0<l) : DifferentiableOn ℝ (H u v) (Ioo l r) := by
    intro x hx
    exact (H_deriv (u:=u) (v:=v) (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  by_cases hzc : z < C u v
  · obtain ⟨w, hw, hder⟩ := exists_deriv_eq_slope (H u v) hzc (hcont hz) (hdiff hz)
    have hw0 : 0<w := by linarith [hw.1]
    rw [(H_deriv (u:=u) (v:=v) hw0).deriv] at hder
    have hd : 0≤1+K u v*(a u v*(u+1))*(w^u-w^v) := by
      by_cases hw1 : w≤1
      · have hh := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 huv.le
        have hprod : 0≤K u v*(a u v*(u+1))*(w^u-w^v) := by positivity
        linarith
      · have hh := diff_mono hu huv (show w∈Ici 1 from le_of_not_ge hw1)
            (show C u v∈Ici 1 from hc.le) hw.2.le
        have hmul := mul_le_mul_of_nonneg_left hh (mul_nonneg hk.le hcoef.le)
        nlinarith only [hmul,hcrit]
    rw [hder] at hd
    have hh := (le_div_iff₀ (sub_pos.mpr hzc)).mp hd
    rw [H_at_C hu huv] at hh
    linarith
  · have hcz : C u v ≤ z := le_of_not_gt hzc
    rcases eq_or_lt_of_le hcz with heq|hcz'
    · rw [← heq,H_at_C hu huv]
    · have hc0 : 0<C u v := by linarith
      obtain ⟨w,hw,hder⟩ := exists_deriv_eq_slope (H u v) hcz' (hcont hc0) (hdiff hc0)
      have hw0 : 0<w := by linarith [hw.1]
      rw [(H_deriv (u:=u) (v:=v) hw0).deriv] at hder
      have hh := diff_mono hu huv (show C u v∈Ici 1 from hc.le)
        (show w∈Ici 1 from hc.le.trans hw.1.le) hw.1.le
      have hmul := mul_le_mul_of_nonneg_left hh (mul_nonneg hk.le hcoef.le)
      have hd : 1+K u v*(a u v*(u+1))*(w^u-w^v)≤0 := by
        nlinarith only [hmul,hcrit]
      rw [hder] at hd
      have hh' := (div_le_iff₀ (sub_pos.mpr hcz')).mp hd
      rw [H_at_C hu huv] at hh'
      linarith

include hu huv in
theorem F_le_one {z : ℝ} (hz : 0 < z) (hz1 : z≤1) : F u v z≤1 := by
  have h1 : F u v 1=1 := by
    unfold F
    simp only [Real.one_rpow,mul_one]
    linarith [a_sub_one huv]
  rcases eq_or_lt_of_le hz1 with h|h
  · rw [h,h1]
  · have hcont : ContinuousOn (F u v) (Icc z 1) := by
      intro x hx
      exact (F_deriv (u:=u) (v:=v) (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (F u v) (Ioo z 1) := by
      intro x hx
      exact (F_deriv (u:=u) (v:=v) (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    obtain ⟨w,hw,hder⟩ := exists_deriv_eq_slope (F u v) h hcont hdiff
    have hw0 : 0<w := by linarith [hw.1]
    rw [(F_deriv (u:=u) (v:=v) hw0).deriv] at hder
    have hpow := Real.rpow_le_rpow_of_exponent_ge hw0 hw.2.le huv.le
    have hd : 0≤a u v*(u+1)*(w^u-w^v) := mul_nonneg (coeff_pos hu huv).le (sub_nonneg.mpr hpow)
    rw [hder] at hd
    have hh := (le_div_iff₀ (sub_pos.mpr h)).mp hd
    rw [h1] at hh
    linarith

include hu huv in
theorem one_add_K_le_C : 1+K u v≤C u v := by
  have hh := H_max hu huv (by norm_num : (0:ℝ)<1)
  unfold H F at hh
  simp only [Real.one_rpow,mul_one] at hh
  have he : a u v-b u v=1 := by linarith [a_sub_one huv]
  rw [he,mul_one] at hh
  exact hh

end GiniHardy

namespace GiniHardy
variable {u v : ℝ} (hu : 0 < u) (huv : u < v)

theorem ratio_pos {A B : ℝ} (hA:0<A) (hB:0<B) : 0<ratio u v A B := by
  unfold ratio; positivity

theorem ratio_rpow {A B : ℝ} (hA:0<A) (hB:0<B) (s:ℝ) :
    ratio u v A B ^ s = (A/B) ^ (s/(v-u)) := by
  unfold ratio
  rw [← Real.rpow_mul (div_nonneg hA.le hB.le)]
  congr 1; ring

theorem ratio_power {A B : ℝ} (hA:0<A) (hB:0<B) (huv:u<v) :
    ratio u v A B ^ (v-u)=A/B := by
  rw [ratio_rpow hA hB,div_self (sub_ne_zero.mpr huv.ne'),Real.rpow_one]

theorem f_power {A B y : ℝ} (hA:0<A) (hB:0<B) (hy:0<y) (s:ℝ) :
    (y*ratio u v A B)^s = y^s * (A^(s/(v-u))/B^(s/(v-u))) := by
  rw [Real.mul_rpow hy.le (ratio_pos hA hB).le,ratio_rpow hA hB,Real.div_rpow hA.le hB.le]

theorem V_eq {A B : ℝ} (hA:0<A) (hB:0<B) (huv:u<v) :
    V u v A B = K u v*A*(ratio u v A B)^(u+1) := by
  rw [ratio_rpow hA hB]
  change K u v * A^(a u v) * B^(-(b u v)) = K u v * A * (A/B)^(b u v)
  rw [← b_add_one huv, Real.rpow_add hA, Real.rpow_one,
    Real.div_rpow hA.le hB.le,Real.rpow_neg hB.le]
  ring

theorem r_step_deriv {A B y t : ℝ} (hA:0<A+t*y^u) (hB:0<B+t*y^v) (hy:0<y) (huv:u<v) :
    HasDerivAt (fun t => V u v (A+t*y^u) (B+t*y^v))
      (K u v*F u v (y*ratio u v (A+t*y^u) (B+t*y^v))/y) t := by
  have ha : HasDerivAt (fun t : ℝ => A+t*y^u) (y^u) t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (y^u)).const_add A
  have hb : HasDerivAt (fun t : ℝ => B+t*y^v) (y^v) t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (y^v)).const_add B
  have h₁ := ((ha.rpow_const (p:=a u v) (Or.inl hA.ne')).const_mul (K u v))
  have h₂ := hb.rpow_const (p:=-(b u v)) (Or.inl hB.ne')
  have hh := h₁.mul h₂
  unfold V
  convert hh using 1
  unfold F
  rw [f_power hA hB hy (u+1),f_power hA hB hy (v+1)]
  change K u v * (a u v * (y^(u+1)*((A+t*y^u)^(b u v)/(B+t*y^v)^(b u v))) -
    b u v * (y^(v+1)*((A+t*y^u)^(a u v)/(B+t*y^v)^(a u v))))/y = _
  rw [Real.rpow_add hy u 1,Real.rpow_add hy v 1,Real.rpow_one,
    a_sub_one huv,show -(b u v)-1 = -(a u v) by linarith [b_add_one huv],
    Real.rpow_neg hB.le,Real.rpow_neg hB.le]
  field_simp [hy.ne', (Real.rpow_pos_of_pos hB (a u v)).ne', (Real.rpow_pos_of_pos hB (b u v)).ne']
  ring

include hu huv in
theorem step {A B y : ℝ} (hA:0<A) (hB:0<B) (hy:0<y) :
    ratio u v (A+y^u) (B+y^v) +
      V u v (A+y^u) (B+y^v) - V u v A B ≤ C u v/y := by
  let f := fun t:ℝ => V u v (A+t*y^u) (B+t*y^v)
  let r := fun t:ℝ => ratio u v (A+t*y^u) (B+t*y^v)
  have hApos {t:ℝ} (ht:0≤t) : 0<A+t*y^u := by positivity
  have hBpos {t:ℝ} (ht:0≤t) : 0<B+t*y^v := by positivity
  have hh (t:ℝ) (ht:0≤t) : HasDerivAt f (K u v*F u v (y*r t)/y) t :=
    r_step_deriv (hApos ht) (hBpos ht) hy huv
  have hcont : ContinuousOn f (Icc 0 1) := fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 1) := fun t ht => (hh t ht.1.le).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,htder⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ)<1) hcont hdiff
  rw [(hh t ht.1.le).deriv,sub_zero,div_one] at htder
  have hrt : 0<r t := ratio_pos (hApos ht.1.le) (hBpos ht.1.le)
  have hr1 : 0<r 1 := ratio_pos (hApos zero_le_one) (hBpos zero_le_one)
  have hgoal : r 1+f 1-f 0≤C u v/y := by
    rw [add_sub_assoc,←htder]
    have hmul := H_max hu huv (mul_pos hy hrt)
    unfold H at hmul
    by_cases h : B*y^u≤A*y^v
    · have hrat : r 1 ≤ r t := by
        unfold r ratio
        apply Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        apply (div_le_div_iff₀ (hBpos zero_le_one) (hBpos ht.1.le)).2
        simp only [one_mul]
        have hprod := mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr h)
        nlinarith only [hprod]
      apply (le_div_iff₀ hy).mpr
      rw [add_mul,div_mul_cancel₀ _ hy.ne']
      have hmul' := mul_le_mul_of_nonneg_right hrat hy.le
      linarith
    · have h' : A*y^v≤B*y^u := le_of_not_ge h
      have hz1 (s:ℝ) (hs:0≤s) : y*r s≤1 := by
        by_contra! hno
        have hp := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) hno (sub_pos.mpr huv)
        rw [Real.one_rpow,Real.mul_rpow hy.le (ratio_pos (hApos hs) (hBpos hs)).le] at hp
        change 1<y^(v-u)*(ratio u v (A+s*y^u) (B+s*y^v))^(v-u) at hp
        rw [ratio_power (hApos hs) (hBpos hs) huv,Real.rpow_sub hy] at hp
        have hp' : y^v*(A+s*y^u)>y^u*(B+s*y^v) := by
          have hx := (lt_div_iff₀ (hBpos hs)).mp (show 1<(y^v/y^u*(A+s*y^u))/(B+s*y^v) by simpa [mul_div_assoc] using hp)
          have huPos := Real.rpow_pos_of_pos hy u
          rw [div_mul_eq_mul_div] at hx
          simpa only [mul_comm (y^u) (B+s*y^v)] using (lt_div_iff₀ huPos).mp (by simpa using hx)
        nlinarith only [hp',h']
      have hf := F_le_one hu huv (mul_pos hy hrt) (hz1 t ht.1.le)
      have hr := hz1 1 zero_le_one
      have hk := K_pos hu huv
      have hfk := mul_le_mul_of_nonneg_left hf hk.le
      apply (le_div_iff₀ hy).mpr
      rw [add_mul,div_mul_cancel₀ _ hy.ne']
      linarith [one_add_K_le_C hu huv]
  simpa [f,r] using hgoal

include hu huv in
theorem first_step {y : ℝ} (hy:0<y) :
    ratio u v (y^u) (y^v) + V u v (y^u) (y^v) ≤ C u v/y := by
  have hpow : ratio u v (y^u) (y^v)=y⁻¹ := by
    unfold ratio
    rw [← Real.rpow_sub hy,← Real.rpow_mul hy.le,show (u-v)*(1/(v-u))=(-1:ℝ) by field_simp [sub_ne_zero.mpr huv.ne']; ring,
      Real.rpow_neg_one]
  rw [V_eq (Real.rpow_pos_of_pos hy u) (Real.rpow_pos_of_pos hy v) huv,hpow,
    Real.inv_rpow hy.le,Real.rpow_add hy u 1,Real.rpow_one]
  have h1 : K u v*y^u*(y^u*y)⁻¹=K u v/y := by
    field_simp [(Real.rpow_pos_of_pos hy u).ne',hy.ne']
  rw [h1,← one_div,← add_div]
  exact div_le_div_of_nonneg_right (one_add_K_le_C hu huv) hy.le

end GiniHardy

namespace GiniHardy

noncomputable def S (u : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x i ^ (-u)
noncomputable def G (u v : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ratio u v (S u x n) (S v x n)

theorem S_pos {x : ℕ → ℝ} (hx : ∀ i, 0<x i) (u : ℝ) {n : ℕ} (hn:0<n) :
    0<S u x n := by
  unfold S
  apply Finset.sum_pos
  · intro i _
    exact Real.rpow_pos_of_pos (hx i) _
  · exact ⟨0,Finset.mem_range.mpr hn⟩

theorem V_at_zero {u v : ℝ} (hu : 0<u) (huv:u<v) : V u v 0 0 = 0 := by
  have ha : 0<a u v := by
    unfold a
    exact div_pos (by linarith) (sub_pos.mpr huv)
  unfold V
  rw [Real.zero_rpow ha.ne',mul_zero,zero_mul]

theorem V_nonneg {u v A B : ℝ} (hu:0<u) (huv:u<v) (hA:0≤A) (hB:0≤B) :
    0≤V u v A B := by
  unfold V
  exact mul_nonneg (mul_nonneg (K_pos hu huv).le (Real.rpow_nonneg hA _))
    (Real.rpow_nonneg hB _)

theorem finite_power_bound_with_V {u v : ℝ} (hu : 0<u) (huv : u<v)
    (x : ℕ → ℝ) (hx : ∀ i, 0<x i) (N : ℕ) :
    (∑ i ∈ Finset.range N, G u v x (i+1)) + V u v (S u x N) (S v x N) ≤
      C u v * (∑ i ∈ Finset.range N, x i) := by
  induction N with
  | zero =>
    simp [S,V_at_zero hu huv]
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
    have he (w:ℝ) : S w x (N+1)=S w x N+(x N)⁻¹^w := by
      unfold S
      rw [Finset.sum_range_succ,Real.rpow_neg (hx N).le,Real.inv_rpow (hx N).le]
    have hstep : G u v x (N+1)+V u v (S u x (N+1)) (S v x (N+1)) -
        V u v (S u x N) (S v x N) ≤ C u v*x N := by
      unfold G
      rw [he u,he v]
      have hxi : 0<(x N)⁻¹ := inv_pos.mpr (hx N)
      cases N with
      | zero =>
        simp only [S,Finset.range_zero,Finset.sum_empty,zero_add,V_at_zero hu huv,sub_zero]
        simpa only [div_inv_eq_mul] using first_step hu huv hxi
      | succ N =>
        simpa only [div_inv_eq_mul] using step hu huv
          (S_pos hx u (Nat.zero_lt_succ N)) (S_pos hx v (Nat.zero_lt_succ N)) hxi
    linarith

theorem finite_power_bound {u v : ℝ} (hu : 0<u) (huv : u<v)
    (x : ℕ → ℝ) (hx : ∀ i, 0<x i) (N : ℕ) :
    ∑ i ∈ Finset.range N, G u v x (i+1) ≤ C u v * ∑ i ∈ Finset.range N, x i := by
  have hh := finite_power_bound_with_V hu huv x hx N
  have hS (w:ℝ) : 0≤S w x N := by
    unfold S
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _
  linarith [V_nonneg hu huv (hS u) (hS v)]

end GiniHardy
