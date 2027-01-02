module

public import problems.sullivan_watling_divisibility.lean.DivPairsCountFinal

@[expose] public section
open scoped BigOperators
open Finset
namespace DivPairs
theorem scaled_map_valid (M skip s : ℕ) (hs : 0<s) (hM : M≤1000) :
    Set.MapsTo (target (T*(C M skip*s))) (src (T*(C M skip*s)) M skip : Set _) (valPairs (D*(T*(C M skip*s))) : Set _) := by
  intro p hp
  rcases p with ⟨⟨m,q⟩,j,r⟩
  let K := T*(C M skip*s)
  have hK : 1000000≤K := by
    have hcs := Nat.mul_pos (C_pos M skip) hs
    unfold K T; omega
  obtain ⟨hk,hj,hr,hcop⟩ := source_facts hp
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  have hqd : q∣K := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_C hk) s) _
  let b := K*L m+q*j+r
  obtain ⟨hqb,hbN,hNb⟩ := interval_facts hM hK hk hqd hj hr
  have hqN : q∣D*K := dvd_mul_of_dvd_right hqd _
  have hcop' : q.Coprime b := by
    obtain ⟨s,hs⟩ := hqd
    unfold b
    rw [hs,show q*s*L m+q*j+r=r+q*(s*L m+j) by ring, Nat.coprime_add_mul_left_right]
    exact hcop
  change (q,b) ∈ valPairs (D*K)
  unfold valPairs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr hbN⟩,by omega,hqb,?_⟩
  rw [hcop'.lcm_eq_mul, mul_comm q b, ←Nat.div_div_eq_div_mul, hNb]
  calc
    (D*K/q)*m = (D*K/q)*((m/q)*q) := by rw [Nat.div_mul_cancel hqm]
    _ = D*K*(m/q) := by rw [mul_comm (m/q) q,←mul_assoc,Nat.div_mul_cancel hqN]
theorem scaled_map_inj (M skip s : ℕ) (hs : 0<s) (hM : M≤1000) :
    Set.InjOn (target (T*(C M skip*s))) (src (T*(C M skip*s)) M skip : Set _) := by
  intro p hp p' hp' heq
  rcases p with ⟨⟨m,q⟩,j,r⟩
  rcases p' with ⟨⟨m',q'⟩,j',r'⟩
  let K := T*(C M skip*s)
  have hK : 1000000≤K := by
    have hcs := Nat.mul_pos (C_pos M skip) hs
    unfold K T; omega
  change (q,K*L m+q*j+r)=(q',K*L m'+q'*j'+r') at heq
  have hqq : q=q' := congrArg Prod.fst heq
  subst q'
  have hb : K*L m+q*j+r=K*L m'+q*j'+r' := congrArg Prod.snd heq
  obtain ⟨hk,hj,hr,hcop⟩ := source_facts hp
  obtain ⟨hk',hj',hr',hcop'⟩ := source_facts hp'
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  have hqd : q∣K := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_C hk) s) _
  obtain ⟨hqb,hbN,hNb⟩ := interval_facts hM hK hk hqd hj hr
  obtain ⟨hqb',hbN',hNb'⟩ := interval_facts hM hK hk' hqd hj' hr'
  have hmm : m=m' := by rw [←hNb,←hNb',hb]
  subst m'
  have hjr : q*j+r=q*j'+r' := by omega
  have hrr : r=r' := by
    have := congrArg (fun x : ℕ => x%q) hjr
    simpa [Nat.add_mod,hr,hr',Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr'] using this
  subst r'
  have hjj : j=j' := by
    have hjm : q*j=q*j' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hjm
  subst j'
  rfl
theorem scaled_fiber_card_lower {M skip m q s : ℕ} (hk : (⟨m,q⟩ : Σ _ : ℕ, ℕ) ∈ keys M skip) :
    (C M skip*s)*coeff m q ≤ (fiber (T*(C M skip*s)) ⟨m,q⟩).card := by
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  let c := C M skip*s
  let k := T*c
  have hqd : q∣k := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_C hk) s) _
  have hx : c*(T*q.totient/q) ≤ (k/q)*q.totient := by
    have hh : q*(c*(T*q.totient/q)) ≤ q*((k/q)*q.totient) := by
      calc
        q*(c*(T*q.totient/q)) = c*((T*q.totient/q)*q) := by ring
        _ ≤ c*(T*q.totient) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ = k*q.totient := by unfold k; ring
        _ = q*((k/q)*q.totient) := by rw [←mul_assoc,mul_comm q (k/q),Nat.div_mul_cancel hqd]
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  change c*coeff m q ≤ (fiber k ⟨m,q⟩).card
  change c*(W m*(T*q.totient/q)) ≤ ((range ((k/q)*W m)).product (residues q)).card
  have hc : ((range ((k/q)*W m)).product (residues q)).card = ((k/q)*W m)*(residues q).card := by
    calc
      _ = (range ((k/q)*W m)).card*(residues q).card := Finset.card_product _ _
      _ = _ := by rw [Finset.card_range]
  rw [hc]
  change c*(W m*(T*q.totient/q)) ≤ (k/q*W m)*q.totient
  calc
    c*(W m*(T*q.totient/q)) = W m*(c*(T*q.totient/q)) := by ring
    _ ≤ W m*((k/q)*q.totient) := Nat.mul_le_mul_left _ hx
    _ = (k/q*W m)*q.totient := by ring
theorem scaled_count_lower (M skip s : ℕ) (hs : 0<s) (hM : M≤1000) :
    (C M skip*s)*cert M skip ≤ v (D*(T*(C M skip*s))) := by
  have hc := Finset.card_le_card_of_injOn (target (T*(C M skip*s))) (scaled_map_valid M skip s hs hM) (scaled_map_inj M skip s hs hM)
  calc
    (C M skip*s)*cert M skip = ∑ k ∈ keys M skip, (C M skip*s)*coeff k.1 k.2 := by
      rw [keys,Finset.sum_sigma]; simp [cert,Finset.mul_sum]
    _ ≤ ∑ k ∈ keys M skip, (fiber (T*(C M skip*s)) k).card := by
      apply Finset.sum_le_sum
      intro k hk
      rcases k with ⟨m,q⟩
      exact scaled_fiber_card_lower hk
    _ = (src (T*(C M skip*s)) M skip).card := (Finset.card_sigma _ _).symm
    _ ≤ v (D*(T*(C M skip*s))) := hc

def Nscaled (M skip s : ℕ) : ℕ := D*(T*(C M skip*s))
theorem scaled_pos (M skip s : ℕ) (hs : 0<s) : 0<Nscaled M skip s :=
  Nat.mul_pos (by decide : 0<D) (Nat.mul_pos (by decide : 0<T) (Nat.mul_pos (C_pos M skip) hs))
theorem scaled65_of_cert (h : D*T<2*cert 800 0) (s : ℕ) (hs : 0<s) :
    0<Nscaled 800 0 s ∧ Nscaled 800 0 s<2*v (Nscaled 800 0 s) := by
  have hc := Nat.mul_pos (C_pos 800 0) hs
  have hv := scaled_count_lower 800 0 s hs (by decide)
  refine ⟨scaled_pos 800 0 s hs,?_⟩
  calc
    Nscaled 800 0 s = (C 800 0*s)*(D*T) := by unfold Nscaled; ring
    _ < (C 800 0*s)*(2*cert 800 0) := Nat.mul_lt_mul_of_pos_left h hc
    _ = 2*((C 800 0*s)*cert 800 0) := by ring
    _ ≤ 2*v (Nscaled 800 0 s) := Nat.mul_le_mul_left _ hv

theorem scaled66_of_cert_seven (h : 9*(D*T)<20*cert 200 7) (s : ℕ) (hs : 0<s) (h7 : ¬7∣s) :
    0<Nscaled 200 7 s ∧ ¬7∣Nscaled 200 7 s ∧ 9*Nscaled 200 7 s<20*v (Nscaled 200 7 s) := by
  have hc := Nat.mul_pos (C_pos 200 7) hs
  have hv := scaled_count_lower 200 7 s hs (by decide)
  refine ⟨scaled_pos 200 7 s hs,?_,?_⟩
  · intro hn
    have H' : 7∣(D*(T*C 200 7))*s := by
      simpa only [Nscaled,mul_assoc] using hn
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp H' with h|h
    · exact N_avoid_seven 200 h
    · exact h7 h
  · calc
      9*Nscaled 200 7 s = (C 200 7*s)*(9*(D*T)) := by unfold Nscaled; ring
      _ < (C 200 7*s)*(20*cert 200 7) := Nat.mul_lt_mul_of_pos_left h hc
      _ = 20*((C 200 7*s)*cert 200 7) := by ring
      _ ≤ 20*v (Nscaled 200 7 s) := Nat.mul_le_mul_left _ hv

theorem scaled66_of_cert (h : 9*(D*T)<20*cert 200 7) (s : ℕ) (hs : 0<s) (h7 : ¬7∣s) :
    0<Nscaled 200 7 s ∧ ¬420∣Nscaled 200 7 s ∧ 9*Nscaled 200 7 s<20*v (Nscaled 200 7 s) := by
  obtain ⟨hp, hnd, hv⟩ := scaled66_of_cert_seven h s hs h7
  exact ⟨hp, fun hd => hnd (dvd_trans (by decide : 7∣420) hd), hv⟩

theorem scaled_ge (M skip s : ℕ) : s≤Nscaled M skip s := by
  have hc : 0<C M skip := C_pos M skip
  have hD : 0<D := by decide
  have hT : 0<T := by decide
  calc
    s = 1*s := by simp
    _ ≤ (D*(T*C M skip))*s := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.mul_pos hD (Nat.mul_pos hT hc)))
    _ = Nscaled M skip s := by unfold Nscaled; ring

theorem infinite65_of_cert (h : D*T<2*cert 800 0) :
    ∀ B : ℕ, ∃ N : ℕ, B<N ∧ N<2*v N := by
  intro B
  exact ⟨Nscaled 800 0 (B+1),by have := scaled_ge 800 0 (B+1); omega,(scaled65_of_cert h (B+1) (by omega)).2⟩

theorem infinite66_of_cert_seven (h : 9*(D*T)<20*cert 200 7) :
    ∀ B : ℕ, ∃ N : ℕ, B<N ∧ ¬7∣N ∧ 9*N<20*v N := by
  intro B
  let s := 7*B+1
  have hs : 0<s := by unfold s; omega
  have h7 : ¬7∣s := by
    intro H
    have HH := Nat.mod_eq_zero_of_dvd H
    unfold s at HH
    omega
  obtain ⟨_,hnd,hv⟩ := scaled66_of_cert_seven h s hs h7
  exact ⟨Nscaled 200 7 s,by have := scaled_ge 200 7 s; unfold s at *; omega,hnd,hv⟩

theorem infinite66_of_cert (h : 9*(D*T)<20*cert 200 7) :
    ∀ B : ℕ, ∃ N : ℕ, B<N ∧ ¬420∣N ∧ 9*N<20*v N := by
  intro B
  obtain ⟨N, hN, hnd, hv⟩ := infinite66_of_cert_seven h B
  exact ⟨N, hN, fun hd => hnd (dvd_trans (by decide : 7∣420) hd), hv⟩

end DivPairs
