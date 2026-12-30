module
public import problems.erdos_sarkozy_divisor_constant.lean.NegAggregate
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellHarmonic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def negCofactorLower (X j p:ℕ) : ℕ := ⌊(X:ℝ)*exp (-2*negS j)/(p:ℝ)⌋₊
noncomputable def negCofactorUpper (X j p:ℕ) : ℕ := ⌊(X:ℝ)*exp (-negS j)/(p:ℝ)⌋₊
def NegCofactorGood (C:ℝ) (B j b:ℕ):Prop := Squarefree b ∧
  (∀q∈b.primeFactors,3≤q ∧ 2*negS j<log (q:ℝ)) ∧
  ∀k:ℕ,(b.primeFactors.filter (fun q=>negBin C q=k)).card≤B
noncomputable def negCofactors (X B j p:ℕ) (C:ℝ) : Finset ℕ :=
  (Ioc (negCofactorLower X j p) (negCofactorUpper X j p)).filter (NegCofactorGood C B j)

theorem neg_cofactor_bounds {X j p b:ℕ} (hX:0<X) (hp:0<p)
    (hb: b∈Ioc (negCofactorLower X j p) (negCofactorUpper X j p)) :
    p*b∈Icc 1 X ∧ negS j≤shellGap X (p*b) ∧ shellGap X (p*b)<2*negS j := by
  have Hb:=mem_Ioc.mp hb
  have hb0:0<b:=by omega
  have hpR:(0:ℝ)<p:=by exact_mod_cast hp
  have hbR:(0:ℝ)<b:=by exact_mod_cast hb0
  have hXR:(0:ℝ)<X:=by exact_mod_cast hX
  have H1:(X:ℝ)*exp (-2*negS j)/(p:ℝ)<b:=by
    have H:=Nat.lt_floor_add_one ((X:ℝ)*exp (-2*negS j)/(p:ℝ))
    have hcast:((negCofactorLower X j p:ℕ):ℝ)+1≤(b:ℝ):=by exact_mod_cast (show negCofactorLower X j p+1≤b by omega)
    exact H.trans_le hcast
  have H2:(b:ℝ)≤(X:ℝ)*exp (-negS j)/(p:ℝ):= (Nat.le_floor_iff (by positivity)).mp Hb.2
  have hl:(X:ℝ)*exp (-2*negS j)<(p:ℝ)*(b:ℝ):=by
    have H: (X:ℝ)*exp (-2*negS j)<(b:ℝ)*(p:ℝ):=(div_lt_iff₀ hpR).mp H1
    rwa [mul_comm (b:ℝ)] at H
  have hu:(p:ℝ)*(b:ℝ)≤(X:ℝ)*exp (-negS j):=by
    have H:(b:ℝ)*(p:ℝ)≤(X:ℝ)*exp (-negS j):=(le_div_iff₀ hpR).mp H2
    rwa [mul_comm (b:ℝ)] at H
  have hexp:exp (-negS j)≤1:=exp_le_one_iff.mpr (by linarith [negS_pos j])
  have hprod:(p:ℝ)*(b:ℝ)≤X:=hu.trans (mul_le_of_le_one_right hXR.le hexp)
  have h1:1≤p*b:=Nat.succ_le_iff.mpr (Nat.mul_pos hp hb0)
  have h2:p*b≤X:=by exact_mod_cast hprod
  have hlogL:=log_lt_log (by positivity : 0<(X:ℝ)*exp (-2*negS j)) hl
  have hlogU:=log_le_log (by positivity : 0<(p:ℝ)*(b:ℝ)) hu
  rw [log_mul hXR.ne' (exp_pos _).ne',log_exp] at hlogL
  rw [log_mul hXR.ne' (exp_pos _).ne',log_exp] at hlogU
  unfold shellGap
  push_cast
  exact ⟨mem_Icc.mpr ⟨h1,h2⟩,by linarith,by linarith⟩

theorem neg_cofactor_log_span {X j p:ℕ} (hX:0<X) (hp:0<p)
    (hv:1≤negCofactorLower X j p)
    (hU:2≤(X:ℝ)*exp (-negS j)/(p:ℝ)) (hS:2*log 2≤negS j) :
    negCofactorLower X j p≤negCofactorUpper X j p ∧
    negS j/2≤log (negCofactorUpper X j p:ℝ)-log (negCofactorLower X j p:ℝ) := by
  let V:ℝ:=(X:ℝ)*exp (-2*negS j)/(p:ℝ)
  let U:ℝ:=(X:ℝ)*exp (-negS j)/(p:ℝ)
  have hV:0<V:=by dsimp [V]; positivity
  have hU':0<U:=by dsimp [U]; positivity
  have hVU:V≤U:=by
    dsimp [V,U]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    linarith [negS_pos j]
  have hle:negCofactorLower X j p≤negCofactorUpper X j p:=Nat.floor_mono hVU
  refine ⟨hle,?_⟩
  have hvr:(0:ℝ)<negCofactorLower X j p:=by exact_mod_cast (show 0<negCofactorLower X j p by omega)
  have hlow:U/2≤(negCofactorUpper X j p:ℝ):=by
    have H:=Nat.lt_floor_add_one U
    change U<(negCofactorUpper X j p:ℝ)+1 at H
    change 2≤U at hU
    linarith
  have hhigh:(negCofactorLower X j p:ℝ)≤V:=Nat.floor_le hV.le
  have hlogU:=log_le_log (by positivity : 0<U/2) hlow
  have hlogV:=log_le_log hvr hhigh
  rw [log_div hU'.ne' (by norm_num)] at hlogU
  have hdelta:log U-log V=negS j:=by
    dsimp [U,V]
    have hXR:(0:ℝ)<X:=by exact_mod_cast hX
    have hpR:(0:ℝ)<p:=by exact_mod_cast hp
    rw [log_div (by positivity) hpR.ne',log_div (by positivity) hpR.ne',log_mul hXR.ne' (exp_pos _).ne',log_mul hXR.ne' (exp_pos _).ne',log_exp,log_exp]
    ring
  linarith

theorem neg_cofactor_mass {X B j p:ℕ} {C c d:ℝ} (hc:0≤c)
    (hv:1≤negCofactorLower X j p)
    (hvu:negCofactorLower X j p≤negCofactorUpper X j p)
    (hspan:negS j/2≤log (negCofactorUpper X j p:ℝ)-log (negCofactorLower X j p:ℝ))
    (hlower:∀k∈Icc (negCofactorLower X j p) (negCofactorUpper X j p),
      c*(k:ℝ)/negS j≤(((Icc 1 k).filter (NegCofactorGood C B j)).card:ℝ))
    (hupper:(((Icc 1 (negCofactorLower X j p)).filter (NegCofactorGood C B j)).card:ℝ)≤
      d*(negCofactorLower X j p:ℝ)/negS j) (hlarge:d/negS j≤c/8) :
    c/8≤∑b∈negCofactors X B j p C,(1:ℝ)/(b:ℝ) := by
  classical
  let f:ℕ→ℝ:=fun b=>if NegCofactorGood C B j b then 1 else 0
  have hf:∀b,0≤f b:=by intro b; dsimp [f]; split <;> norm_num
  have hS:=negS_pos j
  have hcard:∀k:ℕ,∑b∈Icc 1 k,f b=(((Icc 1 k).filter (NegCofactorGood C B j)).card:ℝ):=by
    intro k
    simp [f]
  have hL:∀k∈Icc (negCofactorLower X j p) (negCofactorUpper X j p),
      (c/negS j)*(k:ℝ)≤∑b∈Icc 1 k,f b:=by
    intro k hk
    rw [hcard]
    simpa [div_mul_eq_mul_div, mul_comm] using hlower k hk
  have hU:∑b∈Icc 1 (negCofactorLower X j p),f b≤(d/negS j)*(negCofactorLower X j p:ℝ):=by
    rw [hcard]
    simpa [div_mul_eq_mul_div,mul_comm] using hupper
  have H:=shell_harmonic_lower f hv hvu (div_nonneg hc hS.le) hf hL hU
  have hmul:=mul_le_mul_of_nonneg_left hspan (show 0≤c/negS j/2 by positivity)
  have he:(c/negS j/2)*(negS j/2)=c/4:=by field_simp [hS.ne'];ring
  rw [he] at hmul
  have hsum:∑b∈Ioc (negCofactorLower X j p) (negCofactorUpper X j p),f b/(b:ℝ)=∑b∈negCofactors X B j p C,(1:ℝ)/(b:ℝ):=by
    unfold negCofactors
    rw [sum_filter]
    apply sum_congr rfl
    intro b hb
    dsimp [f]
    split <;> simp_all
  rw [hsum] at H
  linarith
theorem neg_cofactor_endpoint_gate {X j p:ℕ} (hX:0<X) (hp:0<p)
    (hpU:log (p:ℝ)≤2*negS j) (hS:2*log 2≤negS j)
    (hXbig:log 2≤log (X:ℝ)-4*negS j) :
    1≤negCofactorLower X j p ∧ negCofactorUpper X j p≤X ∧
    log (X:ℝ)-5*negS j≤log (negCofactorLower X j p:ℝ) ∧
    negCofactorLower X j p≤negCofactorUpper X j p ∧
    negS j/2≤log (negCofactorUpper X j p:ℝ)-log (negCofactorLower X j p:ℝ) := by
  let V:ℝ:=(X:ℝ)*exp (-2*negS j)/(p:ℝ)
  let U:ℝ:=(X:ℝ)*exp (-negS j)/(p:ℝ)
  have hXR:(0:ℝ)<X:=by exact_mod_cast hX
  have hpR:(0:ℝ)<p:=by exact_mod_cast hp
  have hp1:(1:ℝ)≤p:=by exact_mod_cast (show 1≤p by omega)
  have hV:0<V:=by dsimp [V]; positivity
  have hU:0<U:=by dsimp [U]; positivity
  have hlogV:log (X:ℝ)-4*negS j≤log V:=by
    dsimp [V]
    rw [log_div (by positivity) hpR.ne',log_mul hXR.ne' (exp_pos _).ne',log_exp]
    linarith
  have hV2:2≤V:=by
    have H:=exp_le_exp.mpr (hXbig.trans hlogV)
    rwa [exp_log (by norm_num : (0:ℝ)<2),exp_log hV] at H
  have hVU:V≤U:=by
    dsimp [V,U]
    apply div_le_div_of_nonneg_right _ hpR.le
    apply mul_le_mul_of_nonneg_left _ hXR.le
    apply exp_le_exp.mpr
    linarith [negS_pos j]
  have hv:1≤negCofactorLower X j p:=by
    apply Nat.le_floor
    simp only [Nat.cast_one]
    change (1:ℝ)≤V
    linarith
  have huRaw:2≤U:=hV2.trans hVU
  have hu:negCofactorUpper X j p≤X:=by
    have h1:exp (-negS j)≤1:=exp_le_one_iff.mpr (by linarith [negS_pos j])
    have h2:(X:ℝ)*exp (-negS j)≤X:=mul_le_of_le_one_right hXR.le h1
    have h3:U≤X:=(div_le_self (by positivity : 0≤(X:ℝ)*exp (-negS j)) hp1).trans h2
    exact_mod_cast ((Nat.floor_le hU.le).trans h3)
  have hvHalf:V/2≤(negCofactorLower X j p:ℝ):=by
    have H:=Nat.lt_floor_add_one V
    change V<(negCofactorLower X j p:ℝ)+1 at H
    linarith
  have hlogv:=log_le_log (by positivity : 0<V/2) hvHalf
  rw [log_div hV.ne' (by norm_num)] at hlogv
  have hlogLower:log (X:ℝ)-5*negS j≤log (negCofactorLower X j p:ℝ):=by linarith [log_pos (by norm_num : (1:ℝ)<2)]
  have hs:=neg_cofactor_log_span hX hp hv huRaw hS
  exact ⟨hv,hu,hlogLower,hs.1,hs.2⟩

/-- All analytic estimates enter only through the cofactor partial-count
inequalities and the explicit size of the local pool. -/
theorem neg_band_mass_from_counts {X B j:ℕ} {C c d h:ℝ}
    (hX:0<X) (hC:1<C) (hz:1≤2*negS j/C) (hc:0≤c)
    (hS:2*log 2≤negS j) (hXbig:log 2≤log (X:ℝ)-4*negS j)
    (hlarge:d/negS j≤c/8)
    (hlower:∀k:ℕ,1≤k→k≤X→log (X:ℝ)-5*negS j≤log (k:ℝ)→
      c*(k:ℝ)/negS j≤(((Icc 1 k).filter (NegCofactorGood C B j)).card:ℝ))
    (hupper:∀k:ℕ,1≤k→k≤X→log (X:ℝ)-5*negS j≤log (k:ℝ)→
      (((Icc 1 k).filter (NegCofactorGood C B j)).card:ℝ)≤d*(k:ℝ)/negS j)
    (hpool:h≤∑p∈negPool C j,(1:ℝ)/(p:ℝ)) :
    c/8*h≤∑a∈negFamily X C B {j},(1:ℝ)/(a:ℝ) := by
  have hp:∀p∈negPool C j,0<p:=by
    intro p hp
    exact (neg_pool_spec hC hz).mp hp |>.1.pos
  have hF:∀p∈negPool C j,c/8≤∑b∈negCofactors X B j p C,(1:ℝ)/(b:ℝ):=by
    intro p hp'
    have hspec:=(neg_pool_spec hC hz).mp hp'
    obtain ⟨hv,hu,hvL,hvu,hspan⟩:=neg_cofactor_endpoint_gate hX (hp p hp') hspec.2.2.2 hS hXbig
    refine neg_cofactor_mass hc hv hvu hspan (fun k hk=>?_) (hupper _ hv (hvu.trans hu) hvL) hlarge
    obtain ⟨hvk,hku⟩:=mem_Icc.mp hk
    have hvR:(0:ℝ)<negCofactorLower X j p:=by exact_mod_cast (show 0<negCofactorLower X j p by omega)
    exact hlower k (hv.trans hvk) (hku.trans hu) (hvL.trans (log_le_log hvR (by exact_mod_cast hvk)))
  have hprod:∀p∈negPool C j,∀b∈negCofactors X B j p C,
      p*b∈Icc 1 X ∧ NegBand X C B j (p*b) ∧ negLocal (p*b) j={p}:=by
    intro p hp' b hb'
    have hspec:=(neg_pool_spec hC hz).mp hp'
    have hb:=mem_filter.mp hb'
    have hbound:=neg_cofactor_bounds hX (hp p hp') hb.1
    exact ⟨hbound.1,neg_mul_band hspec.1 hspec.2.1 hb.2.1 hspec.2.2.1 hspec.2.2.2 hb.2.2.1 hb.2.2.2 hbound.2⟩
  exact (mul_le_mul_of_nonneg_left hpool (by positivity)).trans (neg_band_harmonic_products (negPool C j) (fun p=>negCofactors X B j p C) hp hF hprod)
#print axioms neg_band_mass_from_counts
#print axioms neg_cofactor_endpoint_gate
#print axioms neg_cofactor_bounds
#print axioms neg_cofactor_log_span
#print axioms neg_cofactor_mass
end ErdosSarkozySharp
