module

public import problems.croot_fourier_restriction.lean.ParityFourier
public import problems.croot_fourier_restriction.lean.Parameters

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section
set_option maxHeartbeats 1000000

def realFourier (p : ℕ) (f : Fin p → ℝ) (a : Fin p) : ℂ :=
  ∑ x : Fin p,(f x:ℂ)*cis ((a.val:ℝ)/p*x.val)

/-- Transfer to representatives in the interval [0,p). -/
theorem realFourier_repr (p : ℕ) (f : ℕ→ℝ) (a : Fin p) :
    realFourier p (fun x => f x.val) a = fourier p (fun x => (f x:ℂ)) a := by
  unfold realFourier fourier
  exact Fin.sum_univ_eq_sum_range (fun x : ℕ => (f x:ℂ)*cis ((a.val:ℝ)/p*x)) p

theorem realFourier_sub (p : ℕ) (f g : Fin p→ℝ) (a : Fin p) :
    realFourier p f a - realFourier p g a =
      realFourier p (fun x => f x-g x) a := by
  simp only [realFourier,← sum_sub_distrib,Complex.ofReal_sub,sub_mul]

/-- The literal bounded Fourier restriction question is false.
The finite interval Fin p is the canonical representative set of Z/pZ. -/
theorem counterexample_of_score_wiener
    (hsw : ∀ p d : ℕ, 0<p → 2^d≤p →
      wiener p (scoreBlock d) ≤ 32*(p:ℝ)*(d:ℝ)*(1+Real.log p)^2)
    {p : ℕ} (hp : 2^(2^20:ℕ)≤p) :
    ∃ f g h : Fin p→ℝ,
      (∀ x, (f x=0 ∨ f x=1) ∧ (g x=0 ∨ g x=1) ∧ (h x=0 ∨ h x=1) ∧ h x≤f x) ∧
      (∑ x,f x)=(∑ x,g x) ∧ (∑ x,f x)>(p:ℝ)/Real.log p ∧
      2*(∑ x,h x)=(∑ x,f x) ∧
      (∀ a, ‖realFourier p f a-realFourier p g a‖ <
        (p:ℝ)*Real.exp (-Real.sqrt (Real.log p))) ∧
      ∀ h0 : Fin p→ℝ, (∀ x,0≤h0 x ∧ h0 x≤g x) →
        ∃ a : Fin p, a.val≠0 ∧ ‖realFourier p h a-realFourier p h0 a‖ >
          (p:ℝ)/(Real.log p)^5 := by
  classical
  obtain ⟨m,hmOdd,hmPos,hQ,hpQ,hinput,hmass,houtput⟩ := croot_parameters hp
  let d := 2*m
  let f : Fin p→ℝ := fun x => blockF d x.val
  let g : Fin p→ℝ := fun x => blockG d x.val
  let h : Fin p→ℝ := fun x => blockH d x.val
  have hp0 : 0<p := (Nat.pow_pos (by decide : 0<2)).trans_le hQ
  have hd : 0<d := by dsimp [d]; omega
  have hmf := block_fg_mass d p hd hQ
  have hmh := block_h_mass m p hmOdd hQ
  have hmF : (∑ x : Fin p,f x)=(2:ℝ)^d/2 := by
    rw [Fin.sum_univ_eq_sum_range]
    change (∑ x∈range p,blockF d x) = _
    linarith [hmf.1]
  have hmG : (∑ x : Fin p,g x)=(2:ℝ)^d/2 := by
    rw [Fin.sum_univ_eq_sum_range]
    change (∑ x∈range p,blockG d x) = _
    linarith [hmf.2]
  refine ⟨f,g,h,?_,hmF.trans hmG.symm,?_,?_,?_,?_⟩
  · intro x
    have hs := block_bounds d x.val
    refine ⟨?_,?_,?_,hs.2.2.2.2.2⟩
    all_goals
      first
      | change blockF d x=0 ∨ blockF d x=1
        unfold blockF blockLift
      | change blockG d x=0 ∨ blockG d x=1
        unfold blockG blockLift
      | change blockH d x=0 ∨ blockH d x=1
        unfold blockH blockLift
    all_goals
      by_cases hx : x.val<2^d
      · simp only [dite_eq_left hx]
        simp only [fIndicator,gIndicator,hIndicator]
        split <;> simp
      · simp [hx]
  · rw [hmF]
    exact hmass
  · change 2*(∑ x : Fin p,blockH d x.val)=(∑ x : Fin p,blockF d x.val)
    rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
    exact hmh
  · intro a
    rw [realFourier_sub]
    change ‖realFourier p (fun x => blockDifference d x.val) a‖ < _
    rw [realFourier_repr]
    have he : (fun x => (blockDifference d x:ℂ)) = parityBlock d := by
      ext x
      rw [block_difference]
      unfold parityBlock
      by_cases hx : x<2^d <;> simp [hx]
    rw [he]
    refine (parity_fourier p m hQ a).trans_lt ?_
    have hQ' : (2:ℝ)^d≤p := by exact_mod_cast hQ
    have h1 : (7/2:ℝ)^m = (2:ℝ)^d*(7/8:ℝ)^m := by
      dsimp [d]
      rw [pow_mul,← mul_pow]
      norm_num
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hQ' (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hinput (by exact_mod_cast hp0))
  · intro h0 hh0
    by_contra! hbad
    let h0N : ℕ→ℝ := fun x => if hx : x<p then h0 ⟨x,hx⟩ else 0
    let w : ℕ→ℂ := fun x => ((blockH d x-h0N x:ℝ):ℂ)
    let ψ := scoreBlock d
    let δ : ℝ := (p:ℝ)/(Real.log p)^5
    have hlog : 0<Real.log (p:ℝ) := by
      apply Real.log_pos
      have hh : 1<p := by
        have h4 : 4≤2^(2*m) := by
          calc
            4 = 2^2 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact_mod_cast hh
    have hδ : 0≤δ := by dsimp [δ]; positivity
    have h0lo : ∀ x<p,0≤h0N x := by intro x hx; simpa [h0N,hx] using (hh0 ⟨x,hx⟩).1
    have h0hi : ∀ x<p,h0N x≤blockG d x := by intro x hx; simpa [h0N,hx,g] using (hh0 ⟨x,hx⟩).2
    have hgap := block_competitor_gap_scaled m p hmOdd hQ h0N h0lo h0hi
    let R : ℝ := ∑ x∈range p,blockScore d x*(blockH d x-h0N x)
    change (2:ℝ)^d ≤ 2*(2*(m:ℝ)-1)*R at hgap
    have hcpos : (0:ℝ)<2*(2*(m:ℝ)-1) := by
      have hm1 : (1:ℝ)≤m := by exact_mod_cast hmPos
      linarith
    have hg : (2:ℝ)^d/(2*(2*(m:ℝ)-1)) ≤ R := by
      apply (div_le_iff₀ hcpos).2
      linarith
    have hR : 0≤R := (by positivity : 0≤(2:ℝ)^d/(2*(2*(m:ℝ)-1))).trans hg
    have hψ : ∀ x, ψ x = (blockScore d x:ℂ) := by
      intro x
      unfold ψ scoreBlock blockScore blockLift
      by_cases hx : x<2^d <;> simp [hx]
    have hzero : fourier p ψ ⟨0,hp0⟩=0 := by
      rw [fourier_zero p hp0]
      simp_rw [hψ,← Complex.ofReal_sum]
      exact_mod_cast block_score_sum_zero d p hQ
    have hreal : ∀ x, star (w x)=w x := by
      intro x
      simp [w]
    have hclose : ∀ a : Fin p,a.val≠0 → ‖fourier p w a‖≤δ := by
      intro a ha
      have hb := hbad a ha
      rw [realFourier_sub] at hb
      have he : fourier p w a = realFourier p (fun x => h x-h0 x) a := by
        unfold fourier realFourier
        rw [← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro x hx
        simp [w,h,h0N,x.isLt]
      exact he ▸ hb
    have hpair := pairing_bound p hp0 ψ w δ hδ hreal hzero hclose
    have he : (∑ x∈range p,w x*ψ x)= (R:ℂ) := by
      simp_rw [w,hψ,← Complex.ofReal_mul,mul_comm (blockH d _ - h0N _),← Complex.ofReal_sum]
      rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR] at hpair
    have hw := hsw p d hp0 hQ
    have hu : R≤δ*(32*(d:ℝ)*(1+Real.log p)^2) := by
      refine hpair.trans ?_
      apply (div_le_iff₀ (by exact_mod_cast hp0)).2
      calc
        δ*wiener p ψ ≤ δ*(32*(p:ℝ)*(d:ℝ)*(1+Real.log p)^2) := mul_le_mul_of_nonneg_left hw hδ
        _ = _ := by ring
    have hv : δ*(32*(d:ℝ)*(1+Real.log p)^2) < (2:ℝ)^d/(2*(2*(m:ℝ)-1)) := by
      simpa [δ,d,Nat.cast_mul] using houtput
    exact (not_lt_of_ge hg) (hu.trans_lt hv)

#print axioms counterexample_of_score_wiener
end
end CrootRestriction

