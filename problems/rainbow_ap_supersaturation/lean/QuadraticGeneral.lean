module

public import problems.rainbow_ap_supersaturation.lean.QuadraticDensity

@[expose] public section

namespace RainbowAmplification
open Finset
theorem quadratic_bound_general (H : finiteRainbowTheorem) (HS : weightedSieve) 
    (m J : ℕ) (hm : 2*m+2=1073741826) (hJval : J=1073741824) :
    ∀ n : ℕ, 2*J*roughPeriod m≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n^2 ≤ (24*10^6*J^3)*(rainbows 0 (3*n) c).card := by
  intro n hn c hc
  let R := 2*m+2
  let T := roughPeriod m
  let k := n/(J*T)
  let q := k*T
  let Q := 2*q
  let s := roughModuli m k
  let N := 3*n
  let C := (rainbows 0 N c).card
  have hT : 0<T := roughPeriod_pos m
  have hJ : 0<J := by omega
  have hJT : 0<J*T := Nat.mul_pos hJ hT
  have hn' : 2*(J*T)≤n := by simpa [T,Nat.mul_assoc] using hn
  have hmod := Nat.mod_add_div n (J*T)
  have hrem := Nat.mod_lt n hJT
  have hqprod : J*q=(J*T)*k := by dsimp [q]; ring
  have hmod' : n%(J*T)+J*q=n := by simpa [k,hqprod] using hmod
  have hk : 0<k := Nat.div_pos (by omega) hJT
  have hq : 0<q := Nat.mul_pos hk hT
  have hnpos : 0<n := by omega
  have hqhi : J*q≤n := by omega
  have hqlo : n≤2*(J*q) := by
    have hh : J*T ≤ J*q := by
      dsimp [q]
      have h := Nat.mul_le_mul_right T (show 1≤k by omega)
      simpa using Nat.mul_le_mul_left J h
    omega
  have hL : 3*n≤q*(6*J) := by
    have h := Nat.mul_le_mul_left 3 hqlo
    convert h using 1; ring
  have hJbig : 20<J := by omega
  have hs : ∀ p∈s, 0<p ∧ q≤p ∧ p≤Q ∧ 10*p<3*n := by
    intro p hp
    obtain ⟨hl,hu,hr⟩ := roughModuli_mem m k p hp
    change q≤p at hl
    change p<Q at hu
    have h := Nat.mul_lt_mul_of_pos_right hJbig hq
    refine ⟨by omega,hl,hu.le,?_⟩
    dsimp [Q] at hu
    omega
  have hsrough : ∀ p∈s, 0<p ∧ p≤Q ∧ rough R p := by
    intro p hp
    exact ⟨(hs p hp).1,(hs p hp).2.2.1,(roughModuli_mem m k p hp).2.2⟩
  let D := ((Q:ℝ)*N/R+(3:ℝ)/2*(Q:ℝ)^2)*(n:ℝ)
  have hV : ∀ i : Fin 3, ∑ p ∈ s,v (colorSet 0 N c i) p ≤ D := by
    intro i
    have hA : colorSet 0 N c i⊆range N := by
      simp [colorSet,Nat.Ico_zero_eq_range]
    have hcard : (colorSet 0 N c i).card=n := by
      simpa [N,colorSet,Nat.Ico_zero_eq_range] using hc i
    have hh := rough_discrepancy HS (colorSet 0 N c i) s N Q R hA (by dsimp [N]; omega)
      (by dsimp [Q]; omega) (by dsimp [R]; omega) hsrough
    simpa [D,hcard] using hh
  have hmain := bounded_multiplicity_amplification H s q Q n (6*J) c D hnpos hc hs hL hV
  have hδsq := density_lower_sq m
  have hδsq' : (1:ℝ)/(10^5)^2 ≤ ((Nat.totient T:ℝ)/T)^2 := by
    apply le_trans _ hδsq
    have hm' : m=536870912 := by omega
    norm_num [hm']
  have hδ : (1:ℝ)/10^5 ≤ (Nat.totient T:ℝ)/T := by
    have hnon : 0≤(Nat.totient T:ℝ)/T := by positivity
    nlinarith
  have hcard : ((s.card:ℝ))=(q:ℝ)*((Nat.totient T:ℝ)/T) := by
    rw [roughModuli_card]
    push_cast
    dsimp [q,T]
    push_cast
    field_simp [show (roughPeriod m:ℝ)≠0 by exact_mod_cast hT.ne']
  have hsum : (q:ℝ)^2/10^5≤∑ p ∈ s,(p:ℝ) := by
    calc
      _ = (q:ℝ)*((q:ℝ)*(1/10^5)) := by ring
      _ ≤ (q:ℝ)*((q:ℝ)*((Nat.totient T:ℝ)/T)) := by gcongr
      _ = ∑ p ∈ s,(q:ℝ) := by rw [←hcard]; simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun p hp => by exact_mod_cast (hs p hp).2.1)
  have hJreal : (J:ℝ)=1073741824 := by exact_mod_cast hJval
  have hRreal : (R:ℝ)=1073741826 := by exact_mod_cast hm
  have hqhi' : (J:ℝ)*q≤n := by exact_mod_cast hqhi
  have hnpos' : 0<(n:ℝ) := by exact_mod_cast hnpos
  have hqlo' : (n:ℝ)≤2*((J:ℝ)*q) := by exact_mod_cast hqlo
  have hbad : 48*(Q:ℝ)*D/(n:ℝ)^2 ≤ (q:ℝ)^2/10^6*2 := by
    calc
      _ = 576*(q:ℝ)^2/R+576*(q:ℝ)^3/n := by
        dsimp [D,Q,N]
        push_cast
        field_simp [hnpos'.ne']; ring
      _ ≤ 576*(q:ℝ)^2/R+576*(q:ℝ)^2/J := by
        apply add_le_add (le_refl _)
        apply (div_le_div_iff₀ hnpos' (by positivity : 0<(J:ℝ))).mpr
        have h := mul_le_mul_of_nonneg_left hqhi' (show 0≤(q:ℝ)^2 by positivity)
        nlinarith only [h]
      _ ≤ _ := by
        rw [hJreal,hRreal]
        nlinarith only [show 0≤(q:ℝ)^2 by positivity]
  have hg : (q:ℝ)^2/10^6 ≤ (C:ℝ)*(6*J) := by
    change (∑ p ∈ s,(p:ℝ))≤(C:ℝ)*(↑(6*J:ℕ):ℝ)+_ at hmain
    push_cast at hmain
    nlinarith only [hmain,hsum,hbad,show 0≤(q:ℝ)^2 by positivity]
  have hsq := pow_le_pow_left₀ (show 0≤(n:ℝ) by positivity) hqlo' 2
  have hconst : (n:ℝ)^2≤(24*10^6*(J:ℝ)^3)*C := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0≤4*(J:ℝ)^2*10^6 by positivity)
    nlinarith only [hh,hsq]
  exact_mod_cast hconst
end RainbowAmplification
