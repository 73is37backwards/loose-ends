module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic

@[expose] public section
namespace BalancedBeta.PrimeForce
open scoped BigOperators Classical

/-- A missing carry at p^t cannot be replaced by a carry at a higher digit when g<p^t. -/
private theorem carry_down {p t i x g : ℕ} (hp : p.Prime) (hti : t ≤ i)
    (hg : g<p^t) (h : x%p^i+g%p^i≥p^i) : p^t≤x%p^t+g := by
  have hdiv : p^t∣p^i := Nat.pow_dvd_pow p hti
  have hle : p^t≤p^i := Nat.pow_le_pow_right hp.pos hti
  have hg' : g<p^i := hg.trans_le hle
  rw [Nat.mod_eq_of_lt hg'] at h
  have hh : x%p^i+g=p^i+(x%p^i+g-p^i) := by omega
  have hsub : x%p^i+g-p^i<g := by have := Nat.mod_lt x (pow_pos hp.pos i);omega
  have hm := Nat.mod_mod_of_dvd x hdiv
  have H := congrArg (fun z : ℕ => z%p^t) hh
  have hL : (x%p^i+g)%p^t=(x%p^t+g)%p^t := by rw [Nat.add_mod,hm,Nat.mod_eq_of_lt hg]
  have hD : (p^i+(x%p^i+g-p^i))%p^t=x%p^i+g-p^i := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (hsub.trans hg)]
  by_contra! hbad
  have he : x%p^t+g=x%p^i+g-p^i := calc
    _ = (x%p^t+g)%p^t := (Nat.mod_eq_of_lt hbad).symm
    _ = (x%p^i+g)%p^t := hL.symm
    _ = (p^i+(x%p^i+g-p^i))%p^t := H
    _ = _ := hD
  rw [←he] at hsub
  exact (not_lt_of_ge (Nat.le_add_left g (x%p^t))) hsub

/-- The divisibility of two binomial coefficients forces a carry at the specified power. -/
private theorem forced_carry {p t R k g : ℕ} (hp : p.Prime) (ht : 0<t)
    (_hg : 0<g) (hgP : g<p^t) (hR : R%p^t+g=p^t) (_hk : R≤k)
    (hd : (R+g).choose g ∣ (k-R+g).choose g) : p^t≤(k-R)%p^t+g := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hbad
  let b := max t (max (Nat.log p (R+g)) (Nat.log p (k-R+g)))+1
  let D := (Finset.Ico 1 b).filter (fun i => p^i≤g%p^i+R%p^i)
  let E := (Finset.Ico 1 b).filter (fun i => p^i≤g%p^i+(k-R)%p^i)
  have hsub : E⊆D := by
    intro i hi
    obtain ⟨hiI,hiC⟩ := Finset.mem_filter.mp hi
    have hit : i<t := by
      by_contra! hh
      exact (not_le_of_gt hbad) (carry_down hp hh hgP (by omega))
    have hpdiv : p^i∣p^t := Nat.pow_dvd_pow p (by omega)
    have hdvd : p^t∣R+g := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod,Nat.mod_eq_of_lt hgP,hR,Nat.mod_self]
    have hsum : p^i∣g+R := by simpa [add_comm] using hpdiv.trans hdvd
    have hgne : ¬p^i∣g := by
      intro hg0
      rw [Nat.mod_eq_zero_of_dvd hg0,zero_add] at hiC
      exact (not_le_of_gt (Nat.mod_lt _ (pow_pos hp.pos i))) hiC
    exact Finset.mem_filter.mpr ⟨hiI,by
      have H := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hsum (show ¬p^i∣g from hgne)
      simpa [add_comm] using H⟩
  have htm : t∈D := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht,by dsimp [b];omega⟩,by
    rw [Nat.mod_eq_of_lt hgP];omega⟩
  have htn : t∉E := by
    intro htE
    have H := (Finset.mem_filter.mp htE).2
    rw [Nat.mod_eq_of_lt hgP] at H
    omega
  have hc : E.card<D.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => htn (he.symm ▸ htm)⟩)
  have h1 : multiplicity p ((R+g).choose g)=D.card := by
    rw [multiplicity_choose' (b := b) (by dsimp [b];omega)]
  have h2 : multiplicity p ((k-R+g).choose g)=E.card := by
    rw [multiplicity_choose' (b := b) (by dsimp [b];omega)]
  have H := (pow_multiplicity_dvd p ((R+g).choose g)).trans hd
  have H' := (multiplicity_dvd_iff_le (p := p) (n := multiplicity p ((R+g).choose g))
    (Nat.choose_ne_zero (show g≤k-R+g by omega))).mp H
  omega

/-- The low residue b of k lies in the forced interval. -/
theorem forced_residue {p t R k g : ℕ} (hp : p.Prime) (ht : 0<t)
    (hg : 0<g) (hgP : 2*g≤p^t) (hR : R%p^t+g=p^t) (hk : R≤k)
    (hd : (R+g).choose g ∣ (k-R+g).choose g) : p^t-2*g≤k%p^t ∧ k%p^t<p^t-g := by
  have hglt : g<p^t := by omega
  have hc := forced_carry hp ht hg hglt hR hk hd
  have h := Nat.mod_lt (k-R) (pow_pos hp.pos t)
  have h' := Nat.mod_lt k (pow_pos hp.pos t)
  have he : k%p^t=((k-R)%p^t+R%p^t)%p^t := by
    rw [←Nat.add_mod,Nat.sub_add_cancel hk]
  have hh : (k-R)%p^t+R%p^t=p^t+((k-R)%p^t-g) := by omega
  rw [he,hh,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : (k-R)%p^t-g<p^t)]
  omega

/-- Splitting a binomial coefficient into a p^t-low and high part modulo p. -/
theorem lucas_pow {p : ℕ} (hp : p.Prime) (t n j : ℕ) :
    (n.choose j : ZMod p) = ( (n%p^t).choose (j%p^t) : ZMod p ) * ( (n/p^t).choose (j/p^t) : ZMod p ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have digit (x i : ℕ) (hi : i<t) : (x%p^t)/p^i%p=x/p^i%p := by
    have hpow : p^t=p^i*(p*p^(t-i-1)) := by
      rw [←pow_succ',←pow_add]
      congr 1; omega
    have he := Nat.mod_add_div x (p^t)
    rw [hpow,mul_assoc] at he
    have hd := congrArg (fun z : ℕ => z/p^i) he
    rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos i)] at hd
    have hh := congrArg (fun z : ℕ => z%p) hd
    rw [Nat.add_mod,Nat.mul_assoc,Nat.mul_mod_right,add_zero,Nat.mod_mod] at hh
    simpa only [←hpow] using hh
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := n) (k := j) (p := p) t
  have h2 := Choose.choose_modEq_prod_range_choose (p := p) (n := n%p^t) (k := j%p^t)
    (Nat.mod_lt _ (pow_pos hp.pos t)) (Nat.mod_lt _ (pow_pos hp.pos t))
  rw [←ZMod.intCast_eq_intCast_iff] at h1 h2
  push_cast at h1 h2
  rw [h1,h2,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [digit n i (Finset.mem_range.mp hi),digit j i (Finset.mem_range.mp hi)]

private theorem low_sum {p b N : ℕ} (hb : 0<b) (hN : b≤N) :
    ∑ j∈Finset.range N, (((b-1).choose j * (b+1).choose (j+1) : ℕ) : ZMod p) = ((2*b).choose b : ZMod p) := by
  have H := Nat.add_choose_eq (b-1) (b+1) b
  rw [show b-1+(b+1)=2*b by omega,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at H
  rw [H,Nat.cast_sum]
  have hterm (j : ℕ) (hj : j<b+1) : (b+1).choose (b-j) = (b+1).choose (j+1) := by
    rw [←Nat.choose_symm (by omega : b-j≤b+1),show b+1-(b-j)=j+1 by omega]
  have hzero (n : ℕ) (hn : b≤n) : (∑ j∈Finset.range n, (((b-1).choose j * (b+1).choose (j+1) : ℕ) : ZMod p)) =
      ∑ j∈Finset.range b, (((b-1).choose j * (b+1).choose (j+1) : ℕ) : ZMod p) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hn)
    intro x hx hxb
    have hx' : b≤x := by simpa using hxb
    simp [Nat.choose_eq_zero_of_lt (by omega : b-1<x)]
  rw [hzero N hN,←hzero (b+1) (by omega)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hterm j (Finset.mem_range.mp hj)]

/-- The central binomial coefficient has a carry whenever b<P≤2b. -/
private theorem central_dvd {p t b : ℕ} (hp : p.Prime) (ht : 0<t)
    (hb : b<p^t) (hP : p^t≤2*b) : p∣(2*b).choose b := by
  let _ : Fact p.Prime := ⟨hp⟩
  let B := max t (Nat.log p (b+b))+1
  have hc : t∈(Finset.Ico 1 B).filter (fun i => p^i≤b%p^i+b%p^i) := by
    simp only [Finset.mem_filter,Finset.mem_Ico,Nat.mod_eq_of_lt hb]
    refine ⟨⟨ht,by dsimp [B];omega⟩,by omega⟩
  have hM : 0<multiplicity p ((b+b).choose b) := by
    rw [multiplicity_choose' (b := B) (by dsimp [B];omega)]
    exact Finset.card_pos.mpr ⟨t,hc⟩
  have hh : p^1 ∣ (b+b).choose b := (multiplicity_dvd_iff_le (p := p) (n := 1) (Nat.choose_ne_zero (show b≤b+b by omega))).mpr (by omega)
  simpa only [pow_one,two_mul] using hh

/-- Each complete p^t-block, and the final sufficiently long partial block, vanishes modulo p. -/
private theorem sphere_dvd_of_residue {p t R k : ℕ} (hp : p.Prime) (_ht : 0<t)
    (hb : 0<k%p^t) (hb' : k%p^t+1<p^t) (hcut : k%p^t≤R%p^t)
    (hc : p∣(2*(k%p^t)).choose (k%p^t)) :
    p∣∑ j∈Finset.range R,(k-1).choose j*(k+1).choose (j+1) := by
  let P := p^t
  let b := k%P
  let a := k/P
  have hp0 : 0<P := pow_pos hp.pos t
  have hk : k=b+P*a := (Nat.mod_add_div k P).symm
  have hb0 : 0<b := hb
  have hbP : b+1<P := hb'
  have h1 : k-1=(b-1)+P*a := by omega
  have h2 : k+1=(b+1)+P*a := by omega
  let f (j : ℕ) : ZMod p := ((k-1).choose j : ZMod p)*((k+1).choose (j+1) : ZMod p)
  let l (s : ℕ) : ZMod p := ((b-1).choose s : ZMod p)*((b+1).choose (s+1) : ZMod p)
  let c (m : ℕ) : ZMod p := (a.choose m : ZMod p)^2
  have hf (m s : ℕ) (hs : s<P) : f (P*m+s)=c m*l s := by
    dsimp [f,l,c]
    rw [lucas_pow hp t (k-1) (P*m+s),lucas_pow hp t (k+1) (P*m+s+1)]
    change (↑(((k-1)%P).choose ((P*m+s)%P)) : ZMod p) * ↑(((k-1)/P).choose ((P*m+s)/P)) *
      (↑(((k+1)%P).choose ((P*m+s+1)%P)) * ↑(((k+1)/P).choose ((P*m+s+1)/P))) = _
    have hmod (x y : ℕ) (hx : x<P) : (x+P*y)%P=x := by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    have hdiv (x y : ℕ) (hx : x<P) : (x+P*y)/P=y := by simp [Nat.add_mul_div_left _ _ hp0,Nat.div_eq_of_lt hx]
    rw [h1,h2,hmod _ _ (by omega : b-1<P),hmod _ _ hbP,hdiv _ _ (by omega : b-1<P),hdiv _ _ hbP]
    rw [Nat.add_comm (P*m) s,hmod _ _ hs,hdiv _ _ hs]
    by_cases h : s+1<P
    · rw [show s+P*m+1=(s+1)+P*m by omega,hmod _ _ h,hdiv _ _ h]
      ring
    · have hzs : (b-1).choose s=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzs]
  have hz (N : ℕ) (hN : b≤N) : ∑ j∈Finset.range N,l j=0 := by
    simp only [l,←Nat.cast_mul]
    rw [low_sum hb hN]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hc
  have full (m : ℕ) : ∑ j∈Finset.range (P*m),f j=0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih,zero_add]
      calc
        _ = ∑ j∈Finset.range P,c m*l j := by
          apply Finset.sum_congr rfl; intro j hj; exact hf m j (Finset.mem_range.mp hj)
        _ = 0 := by rw [←Finset.mul_sum,hz _ (by omega : b≤P),mul_zero]
  have hR : R=P*(R/P)+R%P := by have := Nat.mod_add_div R P;omega
  have H : ∑ j∈Finset.range R,f j=0 := by
    rw [hR,Finset.sum_range_add,full,zero_add]
    calc
      _ = ∑ j∈Finset.range (R%P), c (R/P)*l j := by
        apply Finset.sum_congr rfl; intro j hj; exact hf _ _ ((Finset.mem_range.mp hj).trans (Nat.mod_lt _ hp0))
      _ = 0 := by rw [←Finset.mul_sum,hz _ hcut,mul_zero]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact H

/-- The unconditional forced-prime theorem for the sphere count. -/
theorem prime_dvd_sphere {p t R k g : ℕ} (hp : p.Prime)
    (hg : 0<g) (hgP : 4*g≤p^t) (hR : R%p^t+g=p^t) (hk : R≤k)
    (hdvd : (R+g).choose g ∣ (k-R+g).choose g) :
    p∣∑ j∈Finset.range R,(k-1).choose j*(k+1).choose (j+1) := by
  have ht : 0<t := by
    by_contra! h
    have he : t=0 := by omega
    rw [he,pow_zero] at hgP
    omega
  obtain ⟨hlo,hhi⟩ := forced_residue hp ht hg (by omega) hR hk hdvd
  apply sphere_dvd_of_residue hp ht (by omega) (by omega) (by omega)
  exact central_dvd hp ht (by omega) (by omega)

/-- R=5 has an extra parity forcing rule using the weaker residue bound. -/
theorem two_dvd_sphere_five {k : ℕ} (hk : 5≤k) (he : Even k) (hdvd : 56∣(k-2).choose 3) :
    2∣∑ j∈Finset.range 5,(k-1).choose j*(k+1).choose (j+1) := by
  have hd : (5+3).choose 3∣(k-5+3).choose 3 := by
    rw [show (5+3:ℕ).choose 3=56 by decide,show k-5+3=k-2 by omega]
    exact hdvd
  obtain ⟨hlo,hhi⟩ := forced_residue (p := 2) (t := 3) (R := 5) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide) hk hd
  rw [Nat.even_iff] at he
  have hmod : k%8%2=0 := (Nat.mod_mod_of_dvd k (by decide : 2∣8)).trans he
  norm_num at hlo hhi
  have hres : k%8=2 ∨ k%8=4 := by omega
  apply sphere_dvd_of_residue (p := 2) (t := 3) (by decide) (by decide)
  · omega
  · omega
  · omega
  · change 2∣(2*(k%8)).choose (k%8)
    rcases hres with h|h <;> rw [h] <;> decide

#print axioms forced_residue
#print axioms lucas_pow
#print axioms prime_dvd_sphere
#print axioms two_dvd_sphere_five
end BalancedBeta.PrimeForce
