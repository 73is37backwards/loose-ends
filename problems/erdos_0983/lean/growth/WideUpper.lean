module
public import problems.erdos_0983.lean.growth.PolyWideGraphNumeric
public import problems.erdos_0983.lean.growth.PolyWideParams
public import problems.erdos_0983.lean.growth.PolyLow
public import problems.erdos_0983.lean.growth.UnionFinal
public import problems.erdos_0983.lean.growth.WideMargins
public import problems.erdos_0983.lean.growth.WideUnionGate
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

/-- The matching upper exponent for every fixed polynomial excess exponent
strictly greater than 1/2.  High prime labels are paired before sampling; low labels are
paired after the Harris-capped surplus estimate. -/
theorem wide_upper_eventual (hmert:Param.PublishedTwoSidedMertens)
    {t:ℕ→ℕ} {a bTarget:ℝ} (ha:1/2<a) (ha1:a<1)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a))
    (hbTarget:polyExponent a<bTarget) :
    ∀ᶠ n in atTop,log (f (n.primeCounting+t n) n:ℝ)/X n<bTarget := by
  have ha0 : 0<a := by linarith
  have he := wideExponent_pos ha.le ha1
  have hea := wideExponent_lt_half ha.le
  let β := (polyExponent a+min bTarget (a/2))/2
  have hβe : polyExponent a<β := by dsimp [β]; linarith [lt_min hbTarget hea]
  have hβ : 0<β := he.trans hβe
  have hβa : 2*β<a := by dsimp [β]; linarith [min_le_right bTarget (a/2)]
  have hβT : β<bTarget := by dsimp [β]; linarith [min_le_left bTarget (a/2)]
  let η := min (a-1/2) (β-polyExponent a)/32
  have hη : 0<η := by dsimp [η]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hηa : 16*η≤a-1/2 := by
    dsimp [η]
    have h := min_le_left (a-1/2) (β-polyExponent a)
    linarith
  have hηβ : 16*η≤β-polyExponent a := by
    dsimp [η]
    have h := min_le_right (a-1/2) (β-polyExponent a)
    linarith
  have hηa' : η<a := by linarith
  let b := a-η/2
  have hb : 0<b := by dsimp [b]; linarith
  have hba : b<a := by dsimp [b]; linarith
  have hab : a-η<b := by dsimp [b]; linarith
  have hbal : 1-b<a := by dsimp [b]; linarith
  obtain ⟨D0,hD0⟩ := exists_nat_gt (1/β)
  have hD0' : 1<β*((D0+1:ℕ):ℝ) := by
    have H := (div_lt_iff₀ hβ).mp hD0
    push_cast
    nlinarith only [H,hβ]
  obtain ⟨l,hl⟩ := exists_nat_gt (1/η)
  have hl' : 1<η*(l:ℝ) := by have H := (div_lt_iff₀ hη).mp hl; linarith
  let y := polyY β
  let B := polyB b
  let m := polyM t
  let R := polyR β l
  let D := polyGraphD η
  let u := fun n=>Nat.log 2 n
  let K := fun n=>sampleK n (y n)
  have hpar := poly_numeric_wide_eventual (l:=l) ha0 ha1 hβ hβa hb hba hbal hD0' ht0 ht
  have hgraph := poly_graph_wide_eventual ha0 hβ (by linarith) hη hηa' hl' ht
  have hK2 := poly_K_two hβ
  obtain ⟨hKbounds,hKlog⟩ := poly_K_scale hβ
  have hweights := poly_weight_cap_eventual hβ hmert
  have hmLog := (poly_m_scale ha0 ht).2
  have hBLog := (poly_power_floor_scale hb).2
  have hDLog := (poly_power_floor_scale hη).2
  have hlowMargin := wide_low_margin_eventual (D0:=D0) ha.le hη (by linarith) (by linarith) hmLog hKlog hDLog
  have hhighMargin := wide_high_margin_eventual ha.le hη hηa hηβ hab hmLog hBLog hKlog hDLog
  have hrLog := poly_wide_r_scale hβ l
  filter_upwards [hpar,hgraph,hK2,hKbounds,hweights,hlowMargin,hhighMargin,hrLog.eventually_lt_const hβT,
    X_tendsto.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hp hg hK2' hKb hw hlow hhigh hrL hx hn
  dsimp only at hp hg
  obtain ⟨hy,hB,hBn,hm,hlabel,hlabelHigh,hlowCount,hhighCount,hone,hcover,hbudget,hsmooth,hrn,hrough,hucap,hdcap,hyM⟩ := hp
  obtain ⟨hD,hRbudget,hzero,hpaths,hR8⟩ := hg
  change 6≤y n at hy
  change 0<B n at hB
  change B n≤n at hBn
  change 0<m n at hm
  change 4*B n≤m n at hlabel
  change 4*(n/B n+1)≤m n at hlabelHigh
  change m n*(D0+1)*(u n+1)^2≤t n/16 at hlowCount
  change 2*m n*(u n+2)^2*(u n+1)^2≤t n/4 at hhighCount
  change 2*(B n+1)*(4*R n)^2<(m n)^2 at hone
  change y n+(4*R n/2+1)≤4*R n at hcover
  change 4*R n<t n/4 at hsmooth
  change 4*R n≤n.primeCounting at hrn
  change n<(y n+1)^(D0+1) at hrough
  change 8*u n≤y n/2 at hucap
  change 4*D0≤y n/2 at hdcap
  change 4*l+2≤y n at hyM
  change 1≤D n at hD
  change 2*R n+(4*l+2)≤2*D n*y n at hRbudget
  change 2*(2*D n+R n+(4*l+2))<m n at hzero
  change 4*n+2<(D n/2)^l at hpaths
  change 8*R n≤m n at hR8
  change 2≤K n at hK2'
  change 1≤K n ∧ K n≤y n at hKb
  change ∑ p∈roughPool n (y n),K n/(p:ℝ)≤((y n/2:ℕ):ℝ)/4 at hw
  have hpay : 8*(4*l+2)*y n≤R n := le_rfl
  have hf : f (n.primeCounting+t n) n≤4*R n := by
    apply f_le
    apply poly_partition_gate (t:=t n) (y:=y n) (B:=B n) (D:=D0) (u:=u n) (m:=m n)
      (by omega : 2≤y n) hB hBn hm le_rfl (fun a ha=>omega_card_bound ha) (fun a ha=>rough_support_card_bound ha hrough)
      hlowCount (by omega) hone hcover hsmooth hrn ?_ ?_
    · intro A C hA hCA hc hsize
      have hyN : y n≤n := by
        have H : (y n:ℝ)≤exp (β*X n) := Nat.floor_le (by positivity)
        have J : exp (β*X n)≤(n:ℝ) := by
          rw [←Real.exp_log (show 0<(n:ℝ) by exact_mod_cast hn)]
          apply Real.exp_le_exp.mpr
          change β*X n≤X n
          nlinarith only [mul_nonneg (show 0≤1-β by linarith) hx.le]
        exact_mod_cast H.trans J
      have hpathHigh : 4*(n/B n)<(D n/2)^l := by
        have H := Nat.div_le_self n (B n)
        omega
      have hhighCount' : 2*m n*(Nat.log 2 n+2)^2*(2*u n+1)≤t n/4 := by
        have H : 2*u n+1≤(u n+1)^2 := by nlinarith
        have J := Nat.mul_le_mul_left (2*m n*(Nat.log 2 n+2)^2) H
        exact J.trans hhighCount
      have hmSmall : 2*(R n+1)+(n/B n+1)≤m n := by omega
      apply union_high_witness hA hCA hc hB hyN hy hm (by omega) hlabelHigh hmSmall hKb.1 hKb.2 hucap hw hpathHigh hpay hyM hrn
      intro P Q d hP hQ hQP hPB hyQ hd
      have hmP : 4*P≤m n := by omega
      have hT : 2*(2*D n*(2*Q)+R n+(4*l+2))≤16*D n*Q := by
        have H := Nat.mul_le_mul_left (2*D n) hyQ.le
        nlinarith only [H,hRbudget]
      have H := wide_union_density_gate (n:=n) (B:=B n) (P:=P) (Q:=Q) (d:=d) (m:=m n) (D:=D n)
        (K:=K n) hP hQ hQP hmP (show 0<D n by omega) (by linarith [hKb.1]) hT (hhigh d)
      convert H using 1; simp only [Nat.cast_mul,Nat.cast_ofNat]; ring
    · intro P Q d A C hP hQ hQP hPB hyQ hd hA hCA hmC hc
      have hmP : 4*P≤m n := (Nat.mul_le_mul_left 4 hPB).trans hlabel
      have hpathLow : 4*Q<(D n/2)^l := by omega
      have hcap : 4*d≤y n/2 := by omega
      have hT : 2*(2*D n*(2*Q)+2*R n+(4*l+2))≤16*D n*Q := by
        have H := Nat.mul_le_mul_left (2*D n) hyQ.le
        nlinarith only [H,hRbudget]
      have H := poly_low_scalar_gate (n:=n) (P:=P) (Q:=Q) (d:=d) (m:=m n) (D:=D n)
        (K:=K n) hn hP hQ hQP hmP (show 0<D n by omega) (by linarith [hKb.1]) hT (hlow d hd)
      have hrn' : 2*(2*R n)≤n.primeCounting := by omega
      have hpay' : 8*(4*l+2)*y n≤2*R n := by omega
      have Hgoal : Witness A (2*(2*R n)) := by
        apply poly_low_witness hA hCA hP hQ hmP hmC ?_ (by omega : 2≤y n) hKb.1 hKb.2 hcap hw hpathLow hpay' hyM hrn' ?_
        · intro a ha
          obtain ⟨h1,h2,h3,h4,h5,_,h6⟩ := hc a ha
          exact ⟨h1,h2,h3,h4,h5,h6⟩
        · convert H using 1; simp only [Nat.cast_mul,Nat.cast_ofNat]; ring
      have E : 2*(2*R n)=4*R n := by omega
      rw [E] at Hgoal
      exact Hgoal
  change log ((4*R n:ℕ):ℝ)/X n<bTarget at hrL
  by_cases hf0:f (n.primeCounting+t n) n=0
  · simp [hf0]; linarith
  · have hfpos : 0<(f (n.primeCounting+t n) n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
    exact (div_le_div_of_nonneg_right (Real.log_le_log hfpos (by exact_mod_cast hf)) hx.le).trans_lt hrL

#print axioms wide_upper_eventual
end Erdos983Intermediate.Growth
