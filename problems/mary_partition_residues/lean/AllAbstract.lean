module

public import problems.mary_partition_residues.lean.FinalSelectors

@[expose] public section

namespace AllSmooth
open SmoothOdd

structure Model (m D : ℕ) where
  B : ℕ → ℕ
  Valid : ℕ → Prop
  F : ℕ → ℕ
  E : ℕ → ℕ → ℕ
  G : ℕ
  T : ℕ → ℕ
  R : ℕ → ℕ
  J : ℕ → ℕ
  U : ℕ → ℕ → ℕ
  V : ℕ → ℕ → ℕ
  h0 : B 0=1
  hv0 : Valid 0
  heff : ∀ t p, p.Prime → p ∣ D → Valid t → Valid (E t p) ∧ B (E t p) ≡ F p*B t [MOD m*D]
  hemono : ∀ t p,p.Prime → p ∣ D → t≤E t p
  hmacro : ∀ t,Valid t → Valid (T t) ∧ B (T t) ≡ G*B t [MOD m*D]
  htgrow : ∀ t,t<T t
  hreset : ∀ t,Valid t → Valid (R t) ∧ B (R t) ≡ B t [MOD m*D]
  hrgrow : ∀ t,0<t → t<R t
  hsingle : ∀ t j,1≤j → j≤m → Valid t → B (U t j) ≡ j*B t [MOD m*D]
  humono : ∀ t j,1≤j → j≤m → t≤U t j
  hpair : ∀ t j,1≤j → j<m → Odd j → Valid t → B (V t j) ≡ J j*B t [MOD m*D]
  hvmono : ∀ t j,1≤j → j<m → Odd j → t≤V t j
  hFp : ∀ p : ℕ,p.Prime → p ∣ D → ∃ a : ℕ, F p=p*a ∧ a.Coprime (m*D)
  hG2 : G ≡ 1+2*m [MOD 4*m]
  hGp : ∀ p : ℕ,p.Prime → p ∣ D → p≠2 → G ≡ 1+m*(p-2) [MOD m*p]
  hJ : ∀ j,1≤j → j<m → Odd j → J j ≡ j+m [MOD 2*m]

variable {m D : ℕ} (hm : 4≤m) (h4 : 4∣m) (hd : 0<D) (H : Supported m D) (M : Model m D)

theorem macro_run {t : ℕ} (ht : M.Valid t) (k : ℕ) :
    ∃ u, t≤u ∧ (0<k → t<u) ∧ M.Valid u ∧ M.B u ≡ M.G^k*M.B t [MOD m*D] := by
  induction k with
  | zero => exact ⟨t,le_rfl,by omega,ht,by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨u,hu,_,huv,huB⟩ := ih
    obtain ⟨hv,hvB⟩ := M.hmacro u huv
    have hug := M.htgrow u
    refine ⟨M.T u,by omega,fun _=>by omega,hv,?_⟩
    have he := hvB.trans (huB.mul_left M.G)
    rwa [show M.G*(M.G^k*M.B t)=M.G^(k+1)*M.B t by rw [pow_succ]; ring] at he

include hm h4 hd H

theorem base_prefix (N : ℕ) : ∃ t≥N, M.Valid t ∧ M.B t  ≡  1 [MOD m*D] := by
  have hperiod : ∃ k>0, M.G^k ≡ 1 [MOD m*D] := by
    rcases Nat.even_or_odd D with he|ho
    · obtain ⟨k,hk,hpow⟩ := double_even_lifts hm h4 hd he H M.hG2 M.hGp 0
      exact ⟨k,hk,by simpa using hpow⟩
    · obtain ⟨k,hk,hpow⟩ := double_odd_lifts hm ho H M.hG2 M.hGp 0
      exact ⟨k,hk,by simpa using hpow⟩
  obtain ⟨k,hk,hpow⟩ := hperiod
  obtain ⟨t,_,ht,hvt,hBt⟩ := macro_run M M.hv0 k
  have hpos := ht hk
  rw [M.h0,mul_one] at hBt
  have hb := hBt.trans hpow
  have hall : ∀ n : ℕ, ∃ t'>0, n≤t' ∧ M.Valid t' ∧ M.B t' ≡ 1 [MOD m*D] := by
    intro n
    induction n with
    | zero => exact ⟨t,hpos,by omega,hvt,hb⟩
    | succ n ih =>
      obtain ⟨u,hu,hn,huv,huB⟩ := ih
      obtain ⟨hR,hRB⟩ := M.hreset u huv
      have hg := M.hrgrow u hu
      exact ⟨M.R u,by omega,by omega,hR,hRB.trans huB⟩
  obtain ⟨u,_,hu,huv,huB⟩ := hall N
  exact ⟨u,hu,huv,huB⟩

/-- Factor the gcd before any terminal, not necessarily reset-preserving digit. -/
theorem factor_prefix (N g : ℕ) (hg : g∣D) :
    ∃ t≥N, ∃ a : ℕ, a.Coprime (m*D) ∧ M.Valid t ∧ M.B t ≡ g*a [MOD m*D] := by
  induction g using Nat.strong_induction_on  with
  | ind g ih =>
    by_cases h1 : g=1
    · subst g
      obtain ⟨t,ht,htv,htB⟩ := base_prefix hm h4 hd H M N
      exact ⟨t,ht,1,Nat.coprime_one_left _,htv,by simpa using htB⟩
    · have hgp : 0<g := Nat.pos_of_dvd_of_pos hg hd
      obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd h1
      let e := g/p
      have hpe : p*e=g := by rw [mul_comm,Nat.div_mul_cancel hpg]
      have heg : e∣g := ⟨p,by rw [mul_comm,hpe]⟩
      have helt : e<g := Nat.div_lt_self hgp hp.one_lt
      have hpD : p ∣ D := hpg.trans hg
      obtain ⟨t,ht,a,ha,htv,htB⟩ := ih e helt (heg.trans hg)
      obtain ⟨b,hb,hbco⟩ := M.hFp p hp hpD
      obtain ⟨hnew,hnewB⟩ := M.heff t p hp hpD htv
      refine ⟨M.E t p,ht.trans (M.hemono t p hp hpD),b*a,hbco.mul_left ha,hnew,?_⟩
      have hh := hnewB.trans (htB.mul_left (M.F p))
      rw [← hpe]
      rw [hb] at hh
      exact hh.trans (by rw [show p*b*(e*a)=p*e*(b*a) by ring])

omit hm h4 hd H

/-- Complete the terminal digit at the smaller modulus, lifting by the gcd. -/
private theorem terminal_finish {g e a r t C L K u : ℕ} (hge : g*e=D) (htB : M.B t ≡ g*a [MOD m*D])
    (hr : a*r ≡ C [MOD m*e]) (hG : M.G^u ≡ L [MOD m*e])
    (huB : M.B K ≡ M.G^u*M.B t [MOD m*D]) {j w : ℕ}
    (hword : M.B w ≡ j*M.B K [MOD m*D]) (hterm : j*L ≡ r [MOD m*e]) : M.B w ≡ g*C [MOD m*D] := by
  have hgme : g*(m*e)=m*D := by rw [← hge]; ring
  have h1 := (hG.mul_right a).mul_left' g
  rw [hgme] at h1
  have h2 := huB.trans (htB.mul_left (M.G^u))
  have h3 : M.B K ≡ g*(L*a) [MOD m*D] := h2.trans (by simpa [mul_assoc,mul_left_comm,mul_comm] using h1)
  have h4' := (hterm.mul_right a).mul_left' g
  rw [hgme] at h4'
  have h5 : M.B w ≡ g*(r*a) [MOD m*D] := (hword.trans (h3.mul_left j)).trans (by simpa [mul_assoc,mul_left_comm,mul_comm] using h4')
  have h6 := hr.mul_left' g
  rw [hgme] at h6
  exact h5.trans (by simpa [mul_comm] using h6)

include hm h4 hd H

/-- All residues at every supported modulus for bases divisible by four. -/
theorem abstract_unbounded (r N : ℕ) : ∃ t≥N, M.B t ≡ r [MOD m*D] := by
  let g := r.gcd D
  let e := D/g
  let C := r/g
  have hg0 : 0<g := Nat.gcd_pos_of_pos_right _ hd
  have hgD : g∣D := Nat.gcd_dvd_right _ _
  have hgr : g∣r := Nat.gcd_dvd_left _ _
  have hge : g*e=D := by rw [mul_comm,Nat.div_mul_cancel hgD]
  have hgC : g*C=r := by rw [mul_comm,Nat.div_mul_cancel hgr]
  have hepos : 0<e := Nat.div_pos (Nat.le_of_dvd hd hgD) hg0
  have heD : e∣D := ⟨g,by rw [mul_comm,hge]⟩
  have heS : Supported m e := supported_of_dvd H heD
  have hCe : C.Coprime e := Nat.gcd_div_gcd_div_gcd_of_pos_right hd
  obtain ⟨t,ht,a,haco,htv,htB⟩ := factor_prefix hm h4 hd H M N g hgD
  have hace : a.Coprime (m*e) := haco.of_dvd_right (Nat.mul_dvd_mul_left m heD)
  obtain ⟨z,hz⟩ := OddAryArithmetic.affine_witness (m*e) a 0 C (Nat.mul_pos (by omega) hepos) hace
  rw [add_zero] at hz
  have hze : z.Coprime e := by
    have hS : Supported (m*e) e := fun p hp hpe => hpe.trans (dvd_mul_left e m)
    have hco : (a*z).Coprime e := coprime_of_modeq hS hz hCe
    exact hco.of_dvd_left (dvd_mul_left z a)
  rcases Nat.even_or_odd e with heE|heO
  · have hmE : Even m := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣4) h4)
    obtain ⟨j,s,hj1,hj2,hjO,hterm⟩ := final_even_witness (by omega) hmE hepos heE heS hze M.hJ
    obtain ⟨k,hk,hpow⟩ := double_even_lifts hm h4 hepos heE heS M.hG2 (fun p hp hpe hp2 => M.hGp p hp (hpe.trans heD) hp2) s
    obtain ⟨u,hu,_,huv,huB⟩ := macro_run M htv k
    rcases hterm with hsingle|hpair
    · refine ⟨M.U u j,ht.trans (hu.trans (M.humono u j hj1 (by omega))),?_⟩
      rw [← hgC]
      exact terminal_finish M hge htB hz hpow huB (M.hsingle u j hj1 (by omega) huv) hsingle
    · refine ⟨M.V u j,ht.trans (hu.trans (M.hvmono u j hj1 hj2 hjO)),?_⟩
      rw [← hgC]
      exact terminal_finish M hge htB hz hpow huB (M.hpair u j hj1 hj2 hjO huv) hpair
  · obtain ⟨j,s,hj1,hj2,hterm⟩ := final_odd_witness (by omega) hepos heS hze
    obtain ⟨k,hk,hpow⟩ := double_odd_lifts hm heO heS M.hG2 (fun p hp hpe hp2 => M.hGp p hp (hpe.trans heD) hp2) s
    obtain ⟨u,hu,_,huv,huB⟩ := macro_run M htv k
    refine ⟨M.U u j,ht.trans (hu.trans (M.humono u j hj1 hj2)),?_⟩
    rw [← hgC]
    exact terminal_finish M hge htB hz hpow huB (M.hsingle u j hj1 hj2 huv) hterm

end AllSmooth
