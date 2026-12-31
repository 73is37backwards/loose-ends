module
public import problems.erdos_sarkozy_divisor_constant.lean.GoodEvents
public import problems.erdos_sarkozy_divisor_constant.lean.ProfileAlgebra
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace ErdosSarkozySharp
open Finset Real Filter
open scoped BigOperators Topology

theorem normalize_two_moments {R U ε η x y v:ℝ}
    (hR:0≤R) (hU:0≤U) (hη0:0≤η) (hη:η≤1/2)
    (hx:|x-R|≤2*η) (hy:|y-U|≤2*η)
    (hv:1-η≤v) (hv1:v≤1)
    (hε₁:2*(R+2)*η≤ε) (hε₂:8*(U+1)*η≤ε) :
    |x/v-R|≤ε ∧ |y/v^2-U|≤ε := by
  have hv0:0<v:=by linarith
  have hvhalf:(1:ℝ)/2≤v:=by linarith
  have hv2:(1:ℝ)/4≤v^2:=by nlinarith only [hvhalf,mul_nonneg (sub_nonneg.mpr hvhalf) (show 0≤v+(1:ℝ)/2 by positivity)]
  have hdiff:0≤1-v:=by linarith
  have hdiffη:1-v≤η:=by linarith
  have hv2le:v^2≤1:=by nlinarith only [mul_nonneg hdiff (by linarith : 0≤1+v)]
  have hdiff2:1-v^2≤2*η:=by
    calc
      _=(1-v)*(1+v):=by ring
      _≤η*2:=mul_le_mul hdiffη (by linarith) (by linarith) hη0
      _=2*η:=by ring
  constructor
  · have H : x/v-R=((x-R)+R*(1-v))/v := by field_simp; ring
    rw [H,abs_div,abs_of_pos hv0]
    apply (div_le_iff₀ hv0).mpr
    have H' : |x-R+R*(1-v)|≤2*η+R*η := by
      calc
        _≤|x-R|+|R*(1-v)| := abs_add_le _ _
        _=|x-R|+R*(1-v) := by rw [abs_mul,abs_of_nonneg hR,abs_of_nonneg hdiff]
        _≤_ := add_le_add hx (mul_le_mul_of_nonneg_left hdiffη hR)
    have hε0:0≤ε:= (by positivity : 0≤2*(R+2)*η).trans hε₁
    have J := mul_le_mul_of_nonneg_left hvhalf hε0
    nlinarith only [H',hε₁,J]
  · have H : y/v^2-U=((y-U)+U*(1-v^2))/v^2 := by field_simp; ring
    rw [H,abs_div,abs_of_pos (sq_pos_of_pos hv0)]
    apply (div_le_iff₀ (sq_pos_of_pos hv0)).mpr
    have H' : |y-U+U*(1-v^2)|≤2*η+U*(2*η) := by
      calc
        _≤|y-U|+|U*(1-v^2)| := abs_add_le _ _
        _=|y-U|+U*(1-v^2) := by rw [abs_mul,abs_of_nonneg hU,abs_of_nonneg (by linarith [hv2le] : 0≤1-v^2)]
        _≤_ := add_le_add hy (mul_le_mul_of_nonneg_left hdiff2 hU)
    have hε0:0≤ε:= (by positivity : 0≤8*(U+1)*η).trans hε₂
    have J := mul_le_mul_of_nonneg_left hv2 hε0
    nlinarith only [H',hε₂,J]

theorem ell_pos_of_three_le {n:ℕ} (hn:3≤n) : 0<ell n := by
  have H := Real.exp_one_lt_three.trans_le (show (3:ℝ)≤n by exact_mod_cast hn)
  exact Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity : 0<(n:ℝ))).mpr H)

theorem ell_mono_of_three_le {m n:ℕ} (hm:3≤m) (hmn:m≤n) : ell m≤ell n := by
  have hm' : (1:ℝ)<m := by exact_mod_cast (show 1<m by omega)
  exact Real.log_le_log (Real.log_pos hm') (Real.log_le_log (by linarith : (0:ℝ)<m) (by exact_mod_cast hmn))

noncomputable def sampleCoordinate (n p:ℕ) : ℝ := ell p/ell n
noncomputable def profileTilt (a:ℝ) (n p:ℕ) : ℝ := rho a (sampleCoordinate n p)
noncomputable def sampleTail (η:ℝ) (n p:ℕ) : ℝ := if 1-η≤sampleCoordinate n p then 1 else 0

theorem sampleCoordinate_bounds {n p:ℕ} (hp:3≤p) (hpn:p≤n) :
    0≤sampleCoordinate n p ∧ sampleCoordinate n p≤1 := by
  have hL:=ell_pos_of_three_le (hp.trans hpn)
  exact ⟨div_nonneg (ell_pos_of_three_le hp).le hL.le,
    (div_le_one hL).mpr (ell_mono_of_three_le hp hpn)⟩

theorem log_profileTilt (a:ℝ) (n p:ℕ) : log (profileTilt a n p)=-2+a*sampleCoordinate n p := by
  simp [profileTilt,rho]

theorem sample_product_bound {U:Finset ℕ} {n:ℕ} (hp:∀ p∈U,Nat.Prime p)
    (hn:0<n) (h: (∑ p∈U,log (p:ℝ))<log n) : primeProduct U≤n := by
  have H : log (primeProduct U:ℝ)=∑ p∈U,log (p:ℝ) := by
    rw [primeProduct,Nat.cast_prod,Real.log_prod (fun p h=>by exact_mod_cast (hp p h).ne_zero)]
  rw [←H] at h
  exact le_of_lt (by exact_mod_cast ((Real.log_lt_log_iff (by exact_mod_cast primeProduct_pos hp) (by exact_mod_cast hn)).mp h))

theorem sample_tail_lower {n:ℕ} {U:Finset ℕ} {η:ℝ}
    (hp:∀ p∈U,Nat.Prime p ∧ 3≤p) (hn:3≤n) (_hη:η≤1/2)
    (hTail:0<selectedSum (sampleTail η n) U) :
    3≤primeProduct U ∧ 1-η≤ell (primeProduct U)/ell n := by
  classical
  obtain ⟨p,hpU,ht⟩ : ∃ p∈U,1-η≤sampleCoordinate n p := by
    by_contra! h
    have H: selectedSum (sampleTail η n) U=0 := by
      unfold selectedSum sampleTail
      apply sum_eq_zero
      intro p hpU
      simp [not_le_of_gt (h p hpU)]
    linarith
  have hpn : p≤primeProduct U := Nat.le_of_dvd (primeProduct_pos (fun p h=>(hp p h).1)) (Finset.dvd_prod_of_mem id hpU)
  exact ⟨(hp p hpU).2.trans hpn,ht.trans (div_le_div_of_nonneg_right (ell_mono_of_three_le (hp p hpU).2 hpn) (ell_pos_of_three_le hn).le)⟩

theorem sample_profile_transfer {a ε η:ℝ} {n:ℕ} {U:Finset ℕ}
    (ha:IsRoot a) (hn:3≤n) (hη0:0≤η) (hη:η≤1/2)
    (hε₁:2*(profileR a+2)*η≤ε) (hε₂:8*(profileU a+1)*η≤ε)
    (hp:∀ p∈U,Nat.Prime p ∧ 3≤p)
    (hsize:primeProduct U≤n) (htail:0<selectedSum (sampleTail η n) U)
    (hcount:|(U.card:ℝ)/ell n-profileR a|≤2*η)
    (hmoment:|selectedSum (sampleCoordinate n) U/ell n-profileU a|≤2*η) :
    primeProduct U∈ProfileSet a ε := by
  have hL:=ell_pos_of_three_le hn
  obtain ⟨h3,hv⟩:=sample_tail_lower hp hn hη htail
  have hL' := ell_pos_of_three_le h3
  have hv1 : ell (primeProduct U)/ell n≤1 := (div_le_one hL).mpr (ell_mono_of_three_le h3 hsize)
  have hR : 0≤profileR a := by
    unfold profileR profileCum
    apply div_nonneg _ (by linarith [ha.1])
    apply sub_nonneg.mpr
    exact Real.exp_le_exp.mpr (by linarith [ha.1])
  have hUm : 0≤profileU a := by
    have H:=profile_moment_relation ha
    by_contra! h
    have J:=mul_neg_of_pos_of_neg (show 0<a by linarith [ha.1]) h
    linarith
  obtain ⟨H,J⟩:=normalize_two_moments hR hUm hη0 hη hcount hmoment hv hv1 hε₁ hε₂
  have heq:=primeProduct_factors (fun p h=>(hp p h).1)
  refine ⟨primeProduct_squarefree (fun p h=>(hp p h).1),hL',?_,?_,?_⟩
  · rw [heq]
    exact fun p h=>(hp p h).2
  · rw [heq]
    convert H using 2
    field_simp
  · rw [heq]
    unfold selectedSum sampleCoordinate at J
    rw [←sum_div] at J
    convert J using 2
    field_simp

theorem scaled_mean_close {m x R L η:ℝ} (hL:0<L)
    (hx:|x-m|<η*L) (hm:|m/L-R|≤η) : |x/L-R|≤2*η := by
  have H : x/L-R=(x-m)/L+(m/L-R) := by ring
  rw [H]
  have J := abs_add_le ((x-m)/L) (m/L-R)
  rw [abs_div,abs_of_pos hL] at J
  have K := (div_lt_iff₀ hL).mpr hx
  linarith

/-- The exponentially profileTilted finite sample gives a large harmonic mass of
squarefree integers satisfying the two exact moment tolerances. -/
theorem tilted_profile_lower_finite {a ε η:ℝ} {n:ℕ} (ha:IsRoot a)
    (hn:3≤n) (hη0:0<η) (hη:η≤1/2)
    (hε₁:2*(profileR a+2)*η≤ε) (hε₂:8*(profileU a+1)*η≤ε)
    (P:Finset ℕ) (hp:∀ p∈P,Nat.Prime p ∧ 3≤p ∧ p≤n)
    (hmean₁:|meanSum P (profileTilted (profileTilt a n)) (fun _=>1)/ell n-profileR a|≤η)
    (hmean₂:|meanSum P (profileTilted (profileTilt a n)) (sampleCoordinate n)/ell n-profileU a|≤η)
    (hvariance:meanSum P (profileTilted (profileTilt a n)) (fun _=>1)/(η*ell n)^2≤1/8)
    (hsize:meanSum P (profileTilted (profileTilt a n)) (fun p=>log (p:ℝ))/log n≤1/8)
    (htail:8≤meanSum P (profileTilted (profileTilt a n)) (sampleTail η n)) :
    (profileDelta a-9*η)*ell n-log 2≤log (H (ProfileSet a ε) n) := by
  classical
  let r:=profileTilt a n
  let w:=profileTilted r
  let c₁ : ℕ→ℝ:=fun _=>1
  let c₂:=sampleCoordinate n
  let c₃:=fun p:ℕ=>log (p:ℝ)
  let c₄:=sampleTail η n
  let L:=ell n
  have hL:0<L:=ell_pos_of_three_le hn
  have hlogn:0<log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hRpos : ∀ p∈P,0<r p:=fun p _=>exp_pos _
  have hw:=profileTilted_bounds (fun p hp'=>(hp p hp').1.pos) hRpos
  have hce : ∀ p∈P,0≤c₂ p ∧ c₂ p≤1 := fun p h=>sampleCoordinate_bounds (hp p h).2.1 (hp p h).2.2
  have hc₃ : ∀ p∈P,0≤c₃ p := fun p h=>Real.log_nonneg (by exact_mod_cast (show 1≤p from (hp p h).1.pos))
  have h₁:(∑ p∈P,(c₁ p)^2*w p)/(η*L)^2≤1/8 := by simpa [c₁,meanSum,r,w,L] using hvariance
  have h₂:(∑ p∈P,(c₂ p)^2*w p)/(η*L)^2≤1/8 := by
    apply le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hvariance
    change _≤∑ p∈P,1*w p
    apply sum_le_sum
    intro p h
    apply mul_le_mul_of_nonneg_right _ (hw p h).1
    have H:=hce p h
    nlinarith only [H.1,H.2,mul_nonneg H.1 (sub_nonneg.mpr H.2)]
  have h₄pos:0<meanSum P w c₄ := by change 0<meanSum P (profileTilted (profileTilt a n)) (sampleTail η n); linarith
  have h₄:(∑ p∈P,(c₄ p)^2*w p)/(meanSum P w c₄)^2≤1/8 := by
    have H : ∀ p:ℕ,(c₄ p)^2=c₄ p := by intro p; unfold c₄ sampleTail; split <;> norm_num
    rw [show (∑ p∈P,(c₄ p)^2*w p)=meanSum P w c₄ from sum_congr rfl (fun p _=>by rw [H])]
    have he : meanSum P w c₄/(meanSum P w c₄)^2=1/meanSum P w c₄:=by field_simp [h₄pos.ne']
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) htail
  let G := fun U => |selectedSum c₁ U-meanSum P w c₁|<η*L ∧
      |selectedSum c₂ U-meanSum P w c₂|<η*L ∧ selectedSum c₃ U<log n ∧ 0<selectedSum c₄ U
  have hGmass : (1/2:ℝ)≤eventMass P w G := four_good_events P w c₁ c₂ c₃ c₄ hw (by positivity) (by positivity) hlogn hc₃ h₁ h₂ hsize h₄pos h₄
  let K := (-2*profileR a+a*profileU a+8*η)*L
  have hG : ∀ U⊆P,G U→primeProduct U≤n ∧ primeProduct U∈ProfileSet a ε ∧ ∑ p∈U,log (r p)≤K := by
    intro U hU hG
    have hprime : ∀ p∈U,Nat.Prime p ∧ 3≤p := fun p h=>⟨(hp p (hU h)).1,(hp p (hU h)).2.1⟩
    have hsize' := sample_product_bound (fun p h=>(hprime p h).1) (by omega : 0<n) hG.2.2.1
    have hcount : |(U.card:ℝ)/L-profileR a|≤2*η := by
      have H:=scaled_mean_close hL hG.1 hmean₁
      simpa [selectedSum,c₁] using H
    have hmoment := scaled_mean_close hL hG.2.1 hmean₂
    refine ⟨hsize',sample_profile_transfer ha hn hη0.le hη hε₁ hε₂ hprime hsize' hG.2.2.2 hcount hmoment,?_⟩
    have H : (∑ p∈U,log (r p)) = -2*(U.card:ℝ)+a*selectedSum c₂ U := by
      simp only [r,log_profileTilt,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,selectedSum,c₂]
      ring
    have hcount' := (abs_le.mp hcount).1
    have hmoment' := (abs_le.mp hmoment).2
    have hx : (profileR a-2*η)*L≤U.card := (le_div_iff₀ hL).mp (by linarith)
    have hy : selectedSum c₂ U≤(profileU a+2*η)*L := (div_le_iff₀ hL).mp (by linarith)
    have ha0:0≤a:=by linarith [ha.1]
    have ha2:a≤2:=ha.2.1.le
    rw [H]
    calc
      _≤ -2*((profileR a-2*η)*L)+a*((profileU a+2*η)*L) := by linarith only [hx,mul_le_mul_of_nonneg_left hy ha0]
      _≤K := by
        unfold K
        have J := mul_nonneg (sub_nonneg.mpr ha2) (mul_nonneg hη0.le hL.le)
        nlinarith only [J]
  have H:=tilted_harmonic_lower (ProfileSet a ε) P r G (fun p h=>(hp p h).1) hRpos hG hGmass
  have HZ := log_normalizer_ge (fun p h=>(hp p h).1.pos) hRpos
  have μ : meanSum P w c₁=∑ p∈P,profileTilted r p := by simp [meanSum,w,c₁]
  rw [←μ] at HZ
  have hm := (abs_le.mp hmean₁).1
  have Hmean : (profileR a-η)*L≤meanSum P w c₁ := (le_div_iff₀ hL).mp (by linarith)
  unfold profileDelta
  dsimp [K] at H
  linarith only [H,HZ,Hmean]

#print axioms normalize_two_moments
#print axioms sample_profile_transfer
#print axioms tilted_profile_lower_finite
end ErdosSarkozySharp
