module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensCore
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshPairs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

theorem mem_freshPrimes {H:ℕ} (hH:0<H) {t v:ℝ}
    (ht:Real.log H≤t) {p:ℕ} :
    p∈tailPrimes H v \ tailPrimes H t ↔ p.Prime ∧ t<Real.log p ∧ Real.log p≤v := by
  constructor
  · intro hm
    obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hm
    obtain ⟨hp,hpH,hpv⟩:=mem_tailPrimes.mp hv
    refine ⟨hp,?_ ,hpv⟩
    exact lt_of_not_ge (fun hh=>hn (mem_tailPrimes.mpr ⟨hp,hpH,hh⟩))
  · rintro ⟨hp,hpt,hpv⟩
    have Hlt : H<p := by
      exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hH) (by exact_mod_cast hp.pos)).mp (ht.trans_lt hpt)
    exact Finset.mem_sdiff.mpr ⟨mem_tailPrimes.mpr ⟨hp,Hlt,hpv⟩,fun hh=>not_lt_of_ge (mem_tailPrimes.mp hh).2.2 hpt⟩

theorem fresh_reciprocal_interval {H:ℕ} (hH:0<H) {t v U V:ℝ}
    (ht:Real.log H≤t) (hU:t≤U) (hV:V≤v) (hUV:U≤V) :
    (∑ q∈Finset.univ.filter (fun q:↑(tailPrimes H v \ tailPrimes H t)=>U<Real.log q.val ∧ Real.log q.val≤V),
      (1:ℝ)/q.val) = primeRecipLog V-primeRecipLog U := by
  classical
  let R:=tailPrimes H v \ tailPrimes H t
  change (∑ q∈Finset.univ.filter (fun q:R=>U<Real.log q.val ∧ Real.log q.val≤V),(1:ℝ)/q.val)=_
  rw [Finset.sum_filter,←Finset.attach_eq_univ]
  rw [R.sum_attach (fun p:ℕ=>if U<Real.log p ∧ Real.log p≤V then (1:ℝ)/p else 0)]
  rw [←Finset.sum_filter,primeRecipLog_sub U V hUV]
  congr 1
  ext p
  simp only [Finset.mem_filter,mem_logPrimes]
  change (p∈tailPrimes H v \ tailPrimes H t ∧ U<Real.log p ∧ Real.log p≤V) ↔ _
  rw [mem_freshPrimes hH ht]
  constructor
  · rintro ⟨⟨hp,_,_⟩,h₁,h₂⟩
    exact ⟨⟨hp,h₂⟩,h₁⟩
  · rintro ⟨⟨hp,h₂⟩,h₁⟩
    exact ⟨⟨hp,hU.trans_lt h₁,h₂.trans hV⟩,h₁,h₂⟩

theorem fresh_reciprocal_total {H:ℕ} (hH:0<H) {t v:ℝ}
    (ht:Real.log H≤t) (htv:t≤v) :
    (∑ q:↑(tailPrimes H v \ tailPrimes H t),(1:ℝ)/q.val)=primeRecipLog v-primeRecipLog t := by
  have E := fresh_reciprocal_interval hH ht le_rfl le_rfl htv
  have he : Finset.univ.filter (fun q:↑(tailPrimes H v \ tailPrimes H t)=>t<Real.log q.val ∧ Real.log q.val≤v)=Finset.univ := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (mem_freshPrimes hH ht |>.mp q.property).2
  rwa [he] at E

theorem emptyMass_exp_lower (P:Finset ℕ) (hp:∀ i:P, 2 ≤ i.val) :
    Real.exp (-2*∑ i:P,(1:ℝ)/i.val)≤emptyMass P := by
  have hpos : ∀ i:P,0 < 1-(1:ℝ)/i.val := by
    intro i
    have hi : (2:ℝ) ≤ i.val := by exact_mod_cast hp i
    apply sub_pos.mpr
    exact (div_lt_one (by linarith)).2 (by linarith)
  have he : 0<emptyMass P := Finset.prod_pos (fun i _=>hpos i)
  apply (Real.le_log_iff_exp_le he).1
  unfold emptyMass
  rw [Real.log_prod (fun i _=>(hpos i).ne'),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : (2:ℝ) ≤ i.val := by exact_mod_cast hp i
  have hz : (0:ℝ)<(i.val:ℝ)-1 := by linarith
  have hi0 : (0:ℝ) < i.val := by linarith
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos i))
  rw [Real.log_inv] at H
  have hf : (1-(1:ℝ)/i.val)⁻¹-1 ≤ 2*((1:ℝ)/i.val) := by
    rw [inv_eq_one_div,sub_le_iff_le_add]
    apply (div_le_iff₀ (hpos i)).2
    field_simp
    nlinarith
  linarith

theorem recip_interval_error_quant (C K U V:ℝ)
    (hK:0≤K) (hU:0<U) (hUV:U≤V)
    (h1:|primeRecipLog U-Real.log U-C|≤K/U^2)
    (h2:|primeRecipLog V-Real.log V-C|≤K/V^2) :
    |primeRecipLog V-primeRecipLog U-(Real.log V-Real.log U)|≤2*K/U^2 := by
  have hV : 0<V := hU.trans_le hUV
  have hm : K/V^2≤K/U^2 := by
    apply div_le_div_of_nonneg_left hK (by positivity)
    nlinarith
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith [h1'.2,h2'.1],by linarith [h1'.1,h2'.2]⟩

/-- All fresh-block prime estimates follow from the quantitative reciprocal
Mertens estimate. We use a smaller base interval (2W,5W/2] to avoid
an endpoint issue, and exp(-2*sum reciprocal) for the empty product. -/
theorem fresh_estimates
    (hM:MertensRecipQuant) (H:ℕ) (hH:2≤H) (w η:ℝ) (hw:2≤w) (hη:0<η) :
    ∃ t0 ρ σ:ℝ, 0<t0 ∧ Real.log H≤t0 ∧ 0<ρ ∧ 0<σ ∧
      ∀ t≥t0, let W:=w*t; let R:=tailPrimes H (4*W) \ tailPrimes H t
      ρ≤emptyMass R ∧
      σ≤∑ i∈Finset.univ.filter (fun i:↑R=>2*W< Real.log i.val ∧ Real.log i.val<3*W),(1:ℝ)/i.val ∧
      ∀ U V:ℝ, 2*W≤U → V≤4*W → V-U=2*η →
        |(∑ q∈Finset.univ.filter (fun q:↑R=>U<Real.log q.val ∧ Real.log q.val≤V),(1:ℝ)/q.val)-
          (Real.log V-Real.log U)|≤η/(4*W) := by
  obtain ⟨C,K,hK,hM⟩:=hM
  have hw0 : 0<w := by linarith
  have hlog : 0<Real.log (5/4:ℝ) := Real.log_pos (by norm_num)
  let t0:=max (Real.log H) (max 1 (max (8*K/Real.log (5/4:ℝ)+1) (2*K/η+1)))
  let ρ:=Real.exp (-2*(Real.log (4*w)+2*K))
  let σ:=Real.log (5/4:ℝ)/2
  have ht01 : 1≤t0 := by dsimp [t0]; exact (le_max_left _ _).trans (le_max_right _ _)
  have ht0H : Real.log H≤t0 := le_max_left _ _
  refine ⟨t0,ρ,σ,by linarith,ht0H,Real.exp_pos _,by dsimp [σ];positivity,?_⟩
  intro t ht
  dsimp only
  let W:=w*t
  let R:=tailPrimes H (4*W) \ tailPrimes H t
  change ρ≤emptyMass R ∧ σ≤_ ∧ _
  have ht1 : 1≤t:=ht01.trans ht
  have htpos:0<t:=by linarith
  have hW : t≤W := by dsimp [W]; nlinarith
  have hW0 : 0<W:=htpos.trans_le hW
  have htH : Real.log H≤t:=ht0H.trans ht
  have htlog : Real.log 2≤t := (Real.log_le_log (by norm_num) (by exact_mod_cast hH)).trans htH
  have hH0 : 0<H := by omega
  have hp : ∀ i:R, 2 ≤ i.val := fun i=>(mem_freshPrimes hH0 htH |>.mp i.property).1.two_le
  have htK : 2*K/η+1≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have htK' : 8*K/Real.log (5/4:ℝ)+1≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (emptyMass_exp_lower R hp)
    rw [show (∑ i:R,(1:ℝ)/i.val)=primeRecipLog (4*W)-primeRecipLog t from
      fresh_reciprocal_total hH0 htH (by linarith)]
    dsimp [ρ]
    apply Real.exp_le_exp.mpr
    have H := recip_interval_error_quant C K t (4*W) hK htpos (by linarith)
      (hM t htlog) (hM _ (by linarith))
    have hlog' : Real.log (4*W)-Real.log t=Real.log (4*w) := by
      have h : 4*W=(4*w)*t := by dsimp [W]; ring
      rw [h,Real.log_mul (by positivity) htpos.ne']; ring
    rw [hlog'] at H
    have hfrac : 2*K/t^2≤2*K := by
      apply (div_le_iff₀ (by positivity)).2
      have ht2 : 1≤t^2 := by nlinarith
      nlinarith
    linarith [(abs_le.mp H).2]
  · have H := recip_interval_error_quant C K (2*W) (5*W/2) hK (by positivity) (by linarith)
      (hM _ (by linarith)) (hM _ (by linarith))
    have hlog' : Real.log (5*W/2)-Real.log (2*W)=Real.log (5/4:ℝ) := by
      rw [←Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    rw [hlog'] at H
    have hfrac : 2*K/(2*W)^2≤Real.log (5/4:ℝ)/2 := by
      apply (div_le_iff₀ (by positivity)).2
      have hK0 : 8*K ≤ Real.log (5/4:ℝ)*t := by
        have h:= (div_le_iff₀ hlog).mp (show 8*K/Real.log (5/4:ℝ)≤t by linarith)
        nlinarith
      have htW : t≤(2*W)^2 := by nlinarith
      nlinarith
    have hsum : (∑ i∈Finset.univ.filter (fun i:R=>2*W<Real.log i.val ∧ Real.log i.val≤5*W/2),(1:ℝ)/i.val)=
      primeRecipLog (5*W/2)-primeRecipLog (2*W) := fresh_reciprocal_interval hH0 htH (by linarith) (by linarith) (by linarith)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (s:=Finset.univ.filter (fun i:R=>2*W<Real.log i.val ∧ Real.log i.val≤5*W/2))
      (t:=Finset.univ.filter (fun i:R=>2*W<Real.log i.val ∧ Real.log i.val<3*W)) ?_ (fun _ _ _=>by positivity))
    · rw [hsum]
      dsimp [σ]
      linarith [(abs_le.mp H).1]
    · intro i hi
      obtain ⟨_,h₁,h₂⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,by linarith⟩
  · intro U V hU hV hwidth
    have hUV : U≤V := by linarith
    have hU0 : 0<U := by linarith
    have H := recip_interval_error_quant C K U V hK hU0 hUV (hM _ (by linarith)) (hM _ (by linarith))
    rw [fresh_reciprocal_interval hH0 htH (by linarith) hV hUV]
    apply H.trans
    have hfrac : 2*K/U^2≤2*K/(2*W)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    apply hfrac.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have H' : 2*K≤η*t := by
      have HH := (div_le_iff₀ hη).mp (show 2*K/η≤t by linarith)
      nlinarith
    have H'' : 2*K≤η*W := by nlinarith
    nlinarith

#print axioms fresh_estimates
end
end Occupancy

