module
public import problems.erdos_0983.lean.growth.PolyLower
public import problems.erdos_0983.lean.growth.PolyNumeric
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

noncomputable def stretchCut (b:ℝ) (n:ℕ) : ℕ := ⌊exp (b*X n)⌋₊

theorem stretch_cut_top {b:ℝ} (hb:0<b) : Tendsto (stretchCut b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (X_tendsto.const_mul_atTop hb))

theorem stretch_prime_scale {b:ℝ} (hb:0<b) :
    Tendsto (fun n => log ((stretchCut b n).primesLE.card:ℝ)/X n) atTop (𝓝 b) := by
  have hcut := stretch_cut_top hb
  have H := poly_prime_scale.comp hcut
  have hL := (floor_exp_scale_logs b hb).1
  change Tendsto (fun n=>log (stretchCut b n:ℝ)/X n) atTop (𝓝 b) at hL
  apply (show Tendsto (fun n=>log ((stretchCut b n).primeCounting:ℝ)/X (stretchCut b n)*
      (log (stretchCut b n:ℝ)/X n)) atTop (𝓝 b) by simpa [Function.comp_def] using H.mul hL).congr'
  filter_upwards [hcut.eventually_ge_atTop 2] with n hn
  have hp : (1:ℝ)<stretchCut b n := by exact_mod_cast (show 1<stretchCut b n by omega)
  have he : X (stretchCut b n)≠0 := (Real.log_pos hp).ne'
  rw [Nat.primesLE_card_eq_primeCounting]
  unfold X at he ⊢
  field_simp [he]

theorem stretch_prime_top {b:ℝ} (hb:0<b) :
    Tendsto (fun n=>(stretchCut b n).primesLE.card) atTop atTop := by
  simpa [Nat.primesLE_card_eq_primeCounting,Function.comp_def] using
    Nat.tendsto_primeCounting.comp (stretch_cut_top hb)

theorem stretch_log_sum {f g:ℕ→ℝ} {a b:ℝ}
    (hf:∀ᶠ n in atTop,0<f n) (hg:∀ᶠ n in atTop,0<g n)
    (hfa:Tendsto (fun n=>log (f n)/X n) atTop (𝓝 a))
    (hgb:Tendsto (fun n=>log (g n)/X n) atTop (𝓝 b)) :
    Tendsto (fun n=>log (f n+g n)/X n) atTop (𝓝 (max a b)) := by
  have hmax : Tendsto (fun n=>max (log (f n)/X n) (log (g n)/X n)) atTop (𝓝 (max a b)) := hfa.max hgb
  have hHi : Tendsto (fun n=>max (log (f n)/X n) (log (g n)/X n)+log 2/X n) atTop (𝓝 (max a b)) := by
    simpa using hmax.add (poly_log_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax hHi ?_ ?_
  · filter_upwards [hf,hg,X_tendsto.eventually_gt_atTop 0] with n hp hq hx
    exact max_le (div_le_div_of_nonneg_right (Real.log_le_log hp (by linarith)) hx.le)
      (div_le_div_of_nonneg_right (Real.log_le_log hq (by linarith)) hx.le)
  · filter_upwards [hf,hg,X_tendsto.eventually_gt_atTop 0] with n hp hq hx
    have H := Real.log_le_log (show 0<f n+g n by positivity) (show f n+g n≤2*max (f n) (g n) by linarith [le_max_left (f n) (g n),le_max_right (f n) (g n)])
    rw [Real.log_mul (by norm_num) (show 0<max (f n) (g n) from hp.trans_le (le_max_left _ _)).ne'] at H
    have hEq : log (max (f n) (g n))/X n=max (log (f n)/X n) (log (g n)/X n) := by
      rcases le_total (f n) (g n) with h|h
      · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right (Real.log_le_log hp h) hx.le)]
      · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right (Real.log_le_log hq h) hx.le)]
    have J := div_le_div_of_nonneg_right H hx.le
    rw [add_div,hEq] at J
    linarith



 theorem stretch_choose_generic {M0:ℕ→ℕ} (d : ℕ) (hd : 1≤d)
    (hTop:Tendsto M0 atTop atTop)
    {a:ℝ} (hM:Tendsto (fun n=>log (M0 n:ℝ)/X n) atTop (𝓝 a)) :
    Tendsto (fun n => log ((M0 n).choose d:ℝ)/X n) atTop (𝓝 ((d:ℝ)*a)) := by
  let C := (d:ℝ)*log 2+log (d.factorial:ℝ)
  have hC : Tendsto (fun n => C/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X_tendsto
  have hMul : Tendsto (fun n => (d:ℝ)*(log (M0 n:ℝ)/X n)) atTop (𝓝 ((d:ℝ)*a)) := hM.const_mul _
  have hLo : Tendsto (fun n => (d:ℝ)*(log (M0 n:ℝ)/X n)-C/X n) atTop (𝓝 ((d:ℝ)*a)) := by
    simpa using hMul.sub hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hMul ?_ ?_
  · filter_upwards [hTop.eventually_ge_atTop (2*d), X_tendsto.eventually_gt_atTop 0] with n hn hx
    let M := M0 n
    let N := M.choose d
    have hMd : d≤M := by omega
    have hM : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hN : 0<(N:ℝ) := by exact_mod_cast Nat.choose_pos hMd
    have hFac : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hsub : (M:ℝ)/2 ≤ ((M+1-d:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : d≤M+1),Nat.cast_add,Nat.cast_one]
      have H : 2*(d:ℝ)≤M := by exact_mod_cast hn
      linarith
    have H := Nat.pow_le_choose (α:=ℝ) d M
    have H' : (M:ℝ)/2>0 := by positivity
    have hp : (M:ℝ)/2 ≤ ((M+1-d:ℕ):ℝ) := hsub
    have HH : ((M:ℝ)/2)^d/(d.factorial:ℝ) ≤ (N:ℝ) := by
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp d) hFac.le).trans H
    have Hlog := Real.log_le_log (show 0<((M:ℝ)/2)^d/(d.factorial:ℝ) by positivity) HH
    rw [Real.log_div (pow_ne_zero _ H'.ne') hFac.ne', Real.log_pow,Real.log_div hM.ne' (by norm_num)] at Hlog
    change (d:ℝ)*(log (M:ℝ)/X n)-C/X n≤log (N:ℝ)/X n
    rw [←mul_div_assoc,←sub_div]
    apply div_le_div_of_nonneg_right _ hx.le
    dsimp [C]
    linarith
  · filter_upwards [hTop.eventually_ge_atTop d,X_tendsto.eventually_gt_atTop 0] with n hn hx
    let M := M0 n
    have hM : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hN : 0<(M.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hn
    have H : (M.choose d:ℝ)≤(M:ℝ)^d := by exact_mod_cast Nat.choose_le_pow M d
    have Hlog := Real.log_le_log hN H
    rw [Real.log_pow] at Hlog
    change log (M.choose d:ℝ)/X n≤(d:ℝ)*(log (M:ℝ)/X n)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right Hlog hx.le


#print axioms stretch_choose_generic


 theorem stretch_four_numeric {t:ℕ→ℕ} {a β γ h ρ ℓ:ℝ}
    (hγ:0<γ) (hh:0<h) (hρ:0<ρ) (hℓ:0<ℓ)
    (hγh:γ<h) (hhz:h<1/2) (hγhBudget:2*γ+h≤1)
    (hτγ:max a γ<4*γ) (hτh:max a γ<h) (hτL:max a γ+ℓ<1/2)
    (hCBC:max a γ+γ+2*ρ<4*γ) (hβ:β<ℓ+ρ)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,
      let c := stretchCut γ n
      let b := stretchCut h n
      let z := stretchCut (1/2) n
      let P := c.primesLE
      let M := b.primesLE\P
      let H := z.primesLE\b.primesLE
      let T := t n+P.card
      let E := P.powersetCard 4
      let r := stretchCut ρ n
      let len := stretchCut ℓ n
      0<t n ∧ 2≤len ∧ 0<r ∧ 0<E.card ∧ T≤E.card ∧ 2*T≤M.card ∧ T*len≤H.card ∧
      c≤b ∧ b≤z ∧ c^2*b≤n ∧ z^2≤n ∧ z≤n ∧
      (exp 1)^2 * (T:ℝ) * (P.card:ℝ) * (r:ℝ)^(4-2) / ((Nat.factorial 4:ℝ)*E.card) ≤ 1/2 ∧
      β<log ((len*r:ℕ):ℝ)/X n := by
  let τ : ℝ := max a γ
  let c := stretchCut γ
  let b := stretchCut h
  let z := stretchCut (1/2)
  let P := fun n=>(c n).primesLE
  let M := fun n=>(b n).primesLE\P n
  let H := fun n=>(z n).primesLE\(b n).primesLE
  let T := fun n=>t n+(P n).card
  let E := fun n=>(P n).powersetCard 4
  let r := stretchCut ρ
  let len := stretchCut ℓ
  have hp := stretch_prime_scale hγ
  have hb := stretch_prime_scale hh
  have hz := stretch_prime_scale (show 0<(1/2:ℝ) by norm_num)
  have hptop := stretch_prime_top hγ
  have hbtop := stretch_prime_top hh
  have hztop := stretch_prime_top (show 0<(1/2:ℝ) by norm_num)
  have hp0 : ∀ᶠ n in atTop,0<((P n).card:ℝ) := by
    filter_upwards [hptop.eventually_ge_atTop 1] with n hn
    exact_mod_cast (show 0<(P n).card by exact zero_lt_one.trans_le hn)
  have hb0 : ∀ᶠ n in atTop,0<((b n).primesLE.card:ℝ) := by
    filter_upwards [hbtop.eventually_ge_atTop 1] with n hn
    exact_mod_cast (show 0<(b n).primesLE.card by exact zero_lt_one.trans_le hn)
  have hz0 : ∀ᶠ n in atTop,0<((z n).primesLE.card:ℝ) := by
    filter_upwards [hztop.eventually_ge_atTop 1] with n hn
    exact_mod_cast (show 0<(z n).primesLE.card by exact zero_lt_one.trans_le hn)
  have htR0 : ∀ᶠ n in atTop,0<(t n:ℝ) := ht0.mono (fun _ H=>by exact_mod_cast H)
  have hT : Tendsto (fun n=>log (T n:ℝ)/X n) atTop (𝓝 τ) := by
    apply (stretch_log_sum htR0 hp0 ht hp).congr
    intro n
    dsimp [T]
    push_cast
    rfl
  have hT0 : ∀ᶠ n in atTop,0<(T n:ℝ) := htR0.mono (fun n hn=>by dsimp [T]; push_cast; positivity)
  have hE : Tendsto (fun n=>log ((E n).card:ℝ)/X n) atTop (𝓝 (4*γ)) := by
    simpa only [E,Finset.card_powersetCard,Nat.cast_ofNat] using stretch_choose_generic 4 (by norm_num) hptop hp
  have hE0 : ∀ᶠ n in atTop,0<((E n).card:ℝ) := by
    filter_upwards [hptop.eventually_ge_atTop 4] with n hn
    simpa [E,Finset.card_powersetCard] using (show (0:ℝ)<((P n).card.choose 4:ℕ) by exact_mod_cast Nat.choose_pos hn)
  obtain ⟨hr,hr0⟩ := floor_exp_scale_logs ρ hρ
  obtain ⟨hl,hl0⟩ := floor_exp_scale_logs ℓ hℓ
  change Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 ρ) at hr
  change Tendsto (fun n=>log (len n:ℝ)/X n) atTop (𝓝 ℓ) at hl
  change (∀ᶠ n in atTop,0<r n) at hr0
  change (∀ᶠ n in atTop,0<len n) at hl0
  have hrR0 : ∀ᶠ n in atTop,0<(r n:ℝ) := hr0.mono (fun _ H=>by exact_mod_cast H)
  have hlR0 : ∀ᶠ n in atTop,0<(len n:ℝ) := hl0.mono (fun _ H=>by exact_mod_cast H)
  have hTE := poly_log_lt hτγ hT0 hE0 hT hE
  have h2T : Tendsto (fun n=>log (2*(T n:ℝ))/X n) atTop (𝓝 τ) := by
    simpa using poly_log_mul (f:=fun _=>2) (g:=fun n=>(T n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hT0 (poly_log_const _) hT
  have h2P : Tendsto (fun n=>log (2*((P n).card:ℝ))/X n) atTop (𝓝 γ) := by
    simpa using poly_log_mul (f:=fun _=>2) (g:=fun n=>((P n).card:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hp0 (poly_log_const _) hp
  have h2B : Tendsto (fun n=>log (2*((b n).primesLE.card:ℝ))/X n) atTop (𝓝 h) := by
    simpa using poly_log_mul (f:=fun _=>2) (g:=fun n=>((b n).primesLE.card:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hb0 (poly_log_const _) hb
  have h4T : Tendsto (fun n=>log (4*(T n:ℝ))/X n) atTop (𝓝 τ) := by
    simpa using poly_log_mul (f:=fun _=>4) (g:=fun n=>(T n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hT0 (poly_log_const _) hT
  have hMedT := poly_log_lt hτh (hT0.mono (fun _ H=>by positivity)) hb0 h4T hb
  have hMedP := poly_log_lt hγh (hp0.mono (fun _ H=>by positivity)) hb0 h2P hb
  have hHighB := poly_log_lt hhz (hb0.mono (fun _ H=>by positivity)) hz0 h2B hz
  have hTL : Tendsto (fun n=>log (2*(T n:ℝ)*(len n:ℝ))/X n) atTop (𝓝 (τ+ℓ)) :=
    poly_log_mul (hT0.mono (fun _ H=>by positivity)) hlR0 h2T hl
  have hHighTL := poly_log_lt hτL
    (hT0.and hlR0 |>.mono (fun _ H=>by obtain ⟨_,_⟩:=H; positivity)) hz0 hTL hz
  have hTP := poly_log_mul hT0 hp0 hT hp
  have hrPow := poly_log_pow 2 hr
  have hTPr := poly_log_mul (hT0.and hp0 |>.mono (fun _ H=>by obtain ⟨_,_⟩:=H; positivity)) (hrR0.mono (fun _ H=>by positivity)) hTP hrPow
  have hNum : Tendsto (fun n=>log (2*(exp 1)^2*((T n:ℝ)*((P n).card:ℝ)*(r n:ℝ)^2))/X n) atTop (𝓝 (τ+γ+(2:ℕ)*ρ)) := by
    simpa only [zero_add,Nat.cast_ofNat] using poly_log_mul (f:=fun _=>2*(exp 1)^2) (g:=fun n=>(T n:ℝ)*((P n).card:ℝ)*(r n:ℝ)^2)
      (Eventually.of_forall (fun _=>by positivity)) (hT0.and hp0 |>.and hrR0 |>.mono (fun _ H=>by obtain ⟨⟨_,_⟩,_⟩:=H; positivity)) (poly_log_const _) hTPr
  have hDen : Tendsto (fun n=>log (24*((E n).card:ℝ))/X n) atTop (𝓝 (4*γ)) := by
    simpa using poly_log_mul (f:=fun _=>24) (Eventually.of_forall (fun _=>by norm_num)) hE0 (poly_log_const _) hE
  have hBudget := poly_log_lt (show τ+γ+(2:ℕ)*ρ<4*γ by norm_num; exact hCBC)
    (hT0.and hp0 |>.and hrR0 |>.mono (fun _ H=>by obtain ⟨⟨_,_⟩,_⟩:=H; positivity)) (hE0.mono (fun _ H=>by positivity)) hNum hDen
  have hProd := poly_log_mul hlR0 hrR0 hl hr
  have hβProd : β<ℓ+ρ := hβ
  have hProd' := hProd.eventually_const_lt hβProd
  filter_upwards [ht0,hr0,(stretch_cut_top hℓ).eventually_ge_atTop 2,hTE,hE0,hMedT,hMedP,hHighB,hHighTL,hBudget,hProd',
    eventually_gt_atTop (0:ℕ),X_tendsto.eventually_ge_atTop 0] with n ht0 hr0 hl0 hTE hE0 hMedT hMedP hHighB hHighTL hBudget hProd' hn hx
  change 0<t n ∧ 2≤len n ∧ 0<r n ∧ 0<(E n).card ∧ T n≤(E n).card ∧ 2*T n≤(M n).card ∧ T n*len n≤(H n).card ∧
    c n≤b n ∧ b n≤z n ∧ (c n)^2*b n≤n ∧ (z n)^2≤n ∧ z n≤n ∧
    (exp 1)^2 * (T n:ℝ) * ((P n).card:ℝ) * (r n:ℝ)^(4-2) / ((Nat.factorial 4:ℝ)*(E n).card) ≤ 1/2 ∧
    β<log ((len n*r n:ℕ):ℝ)/X n
  have hcb : c n≤b n := Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγh.le hx))
  have hbz : b n≤z n := Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhz.le hx))
  have hzn : z n≤n := by
    have H := Real.exp_le_exp.mpr (mul_le_of_le_one_left hx (by norm_num : (1/2:ℝ)≤1))
    rw [show X n=log (n:ℝ) from rfl,Real.exp_log (by positivity : 0<(n:ℝ))] at H
    have J : (z n:ℝ)≤exp ((1/2:ℝ)*X n) := Nat.floor_le (exp_nonneg _)
    exact_mod_cast J.trans H
  have hPsub : P n⊆(b n).primesLE := fun p hp=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hcb,(Nat.mem_primesLE.mp hp).2⟩
  have hBsub : (b n).primesLE⊆(z n).primesLE := fun p hp=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hbz,(Nat.mem_primesLE.mp hp).2⟩
  have hMcard : (M n).card=(b n).primesLE.card-(P n).card := card_sdiff_of_subset hPsub
  have hHcard : (H n).card=(z n).primesLE.card-(b n).primesLE.card := card_sdiff_of_subset hBsub
  have hMedT' : 4*T n<(b n).primesLE.card := by exact_mod_cast hMedT
  have hMedP' : 2*(P n).card<(b n).primesLE.card := by exact_mod_cast hMedP
  have hHighB' : 2*(b n).primesLE.card<(z n).primesLE.card := by exact_mod_cast hHighB
  have hHighTL' : 2*T n*len n<(z n).primesLE.card := by exact_mod_cast hHighTL
  rw [Nat.mul_assoc] at hHighTL'
  have hcub : (c n)^2*b n≤n := by
    have J : ((c n:ℝ)^2)*(b n:ℝ)≤(exp (γ*X n))^2*exp (h*X n) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_nonneg _)) 2) (Nat.floor_le (exp_nonneg _)) (by positivity) (by positivity)
    rw [←Real.exp_nat_mul,←Real.exp_add] at J
    have K : 2*(γ*X n)+h*X n≤X n := by
      have HH : 2*γ+h≤1 := hγhBudget
      nlinarith only [mul_le_mul_of_nonneg_right HH hx]
    have JJ := J.trans (Real.exp_le_exp.mpr (by norm_num; exact K))
    rw [show X n=log (n:ℝ) from rfl,Real.exp_log (by positivity : 0<(n:ℝ))] at JJ
    exact_mod_cast JJ
  have hz2 : (z n)^2≤n := by
    have J : (z n:ℝ)^2≤(exp ((1/2:ℝ)*X n))^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_nonneg _)) _
    rw [←Real.exp_nat_mul,show (2:ℕ) * ((1/2:ℝ)*X n)=X n by norm_num; ring] at J
    rw [show X n=log (n:ℝ) from rfl,Real.exp_log (by positivity : 0<(n:ℝ))] at J
    exact_mod_cast J
  refine ⟨ht0,hl0,hr0,by exact_mod_cast hE0,by exact_mod_cast hTE.le,by omega,by omega,hcb,hbz,hcub,hz2,hzn,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [show (Nat.factorial 4:ℝ)=24 by norm_num [Nat.factorial],show 4-2=2 by decide]
    nlinarith only [hBudget]
  · simpa only [Nat.cast_mul] using hProd'

#print axioms stretch_four_numeric



/-- The parameter optimization is explicit; taking a fixed positive margin
keeps all prime-supply and sparse-union inequalities strict. -/
theorem stretch_four_scales_exists {a β:ℝ} (ha:a≤7/15)
    (hβ:β<(5-9*max a (1/3))/4) :
    ∃ γ h ρ ℓ : ℝ,
      0<γ ∧ 0<h ∧ 0<ρ ∧ 0<ℓ ∧ γ<h ∧ h<1/2 ∧ 2*γ+h≤1 ∧
      max a γ<4*γ ∧ max a γ<h ∧ max a γ+ℓ<1/2 ∧
      max a γ+γ+2*ρ<4*γ ∧ β<ℓ+ρ := by
  let τ0 : ℝ := max a (1/3)
  have hτlo : 1/3≤τ0 := le_max_right _ _
  have hτhi : τ0≤7/15 := max_le ha (by norm_num)
  have haτ : a≤τ0 := le_max_left _ _
  let ε : ℝ := min (1/1000) (((5-9*τ0)/4-β)/4)
  have hε : 0<ε := lt_min (by norm_num) (by dsimp [τ0] at *; linarith)
  have hεhi : ε≤1/1000 := min_le_left _ _
  have hεGap : ε≤((5-9*τ0)/4-β)/4 := min_le_right _ _
  let γ : ℝ := (1-τ0)/2-ε
  let h : ℝ := τ0+ε
  let ρ : ℝ := (3-5*τ0)/4-2*ε
  let ℓ : ℝ := 1/2-τ0-ε
  have hγτ : γ≤τ0 := by dsimp [γ]; linarith
  have hmax : max a γ≤τ0 := max_le haτ hγτ
  refine ⟨γ,h,ρ,ℓ,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    dsimp [γ,h,ρ,ℓ] at * <;> linarith

 theorem stretch_four_numeric_exists {t:ℕ→ℕ} {a β:ℝ}
    (ha:a≤7/15) (hβ:β<(5-9*max a (1/3))/4)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,
      ∃ c b z r len : ℕ,
      let P := c.primesLE
      let M := b.primesLE\P
      let H := z.primesLE\b.primesLE
      let T := t n+P.card
      let E := P.powersetCard 4
      0<t n ∧ 2≤len ∧ 0<r ∧ 0<E.card ∧ T≤E.card ∧ 2*T≤M.card ∧ T*len≤H.card ∧
      c≤b ∧ b≤z ∧ c^2*b≤n ∧ z^2≤n ∧ z≤n ∧
      (exp 1)^2 * (T:ℝ) * (P.card:ℝ) * (r:ℝ)^(4-2) / ((Nat.factorial 4:ℝ)*E.card) ≤ 1/2 ∧
      β<log ((len*r:ℕ):ℝ)/X n := by
  obtain ⟨γ,h,ρ,ℓ,hγ,hh,hρ,hℓ,hγh,hhz,hγhBudget,hτγ,hτh,hτL,hCBC,hβ'⟩ := stretch_four_scales_exists ha hβ
  filter_upwards [stretch_four_numeric hγ hh hρ hℓ hγh hhz hγhBudget hτγ hτh hτL hCBC hβ' ht0 ht] with n hn
  exact ⟨stretchCut γ n,stretchCut h n,stretchCut (1/2) n,stretchCut ρ n,stretchCut ℓ n,hn⟩

#print axioms stretch_four_scales_exists
#print axioms stretch_four_numeric_exists

#print axioms stretch_prime_scale
#print axioms stretch_log_sum
end Erdos983Intermediate.Growth
