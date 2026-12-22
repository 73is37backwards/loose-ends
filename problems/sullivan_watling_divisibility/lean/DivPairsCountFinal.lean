module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Finset
namespace DivPairs
def D : ℕ := 1000000000
def T : ℕ := 1000000
def eligible (skip q : ℕ) : Prop := 2 ≤ q ∧ (skip=0 ∨ q%skip≠0)
instance (skip q : ℕ) : Decidable (eligible skip q) := inferInstanceAs (Decidable (2≤q ∧ (skip=0 ∨ q%skip≠0)))
def qs (skip m : ℕ) : Finset ℕ := m.divisors.filter (eligible skip)
def keys (M skip : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 2 M).sigma (qs skip)
def L (m : ℕ) : ℕ := D/(m+1)+1
def U (m : ℕ) : ℕ := D/m
def W (m : ℕ) : ℕ := U m - L m
def C (M skip : ℕ) : ℕ := ∏ q ∈ (Icc 2 M).filter (eligible skip), q
def valPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range N).product (range N)).filter
    (fun p => 1<p.1 ∧ p.1<p.2 ∧ (N/p.1)*(N/p.2)=N*(N/(Nat.lcm p.1 p.2)))
def v (N : ℕ) : ℕ := (valPairs N).card
def residues (q : ℕ) : Finset ℕ := (range q).filter (fun r => q.Coprime r)
def fiber (K : ℕ) (k : Σ _ : ℕ, ℕ) : Finset (ℕ×ℕ) :=
  (range ((K/k.2)*W k.1)).product (residues k.2)
def src (K M skip : ℕ) := (keys M skip).sigma (fiber K)
def target (K : ℕ) (p : Σ _ : Σ _ : ℕ, ℕ, ℕ×ℕ) : ℕ×ℕ :=
  (p.1.2, K*L p.1.1 + p.1.2*p.2.1+p.2.2)
theorem key_facts {M skip m q : ℕ} (h : (⟨m,q⟩ : Σ _ : ℕ, ℕ) ∈ keys M skip) :
    2≤m ∧ m≤M ∧ 2≤q ∧ q∣m ∧ eligible skip q := by
  simp only [keys, mem_sigma, mem_Icc, qs, mem_filter, Nat.mem_divisors] at h
  exact ⟨h.1.1,h.1.2,h.2.2.1,h.2.1.1,h.2.2⟩
theorem C_pos (M skip : ℕ) : 0<C M skip := by
  unfold C
  apply Finset.prod_pos
  intro q h
  simp only [mem_filter, mem_Icc] at h
  omega
theorem dvd_C {M skip m q : ℕ} (h : (⟨m,q⟩ : Σ _ : ℕ, ℕ) ∈ keys M skip) :
    q ∣ C M skip := by
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts h
  have hql : q≤m := Nat.le_of_dvd (by omega) hqm
  unfold C
  exact Finset.dvd_prod_of_mem (fun x : ℕ => x) (by simp [hq,le_trans hql hmM,he])
theorem interval_facts {M skip K m q j r : ℕ}
    (hM : M≤1000) (hK : 1000000≤K)
    (hk : (⟨m,q⟩ : Σ _ : ℕ, ℕ) ∈ keys M skip)
    (hqd : q∣K) (hj : j < (K/q)*W m)
    (hr : r<q) :
    let b := K*L m+q*j+r
    q<b ∧ b<D*K ∧ (D*K)/b=m := by
  dsimp
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  have hql : q≤m := Nat.le_of_dvd (by omega) hqm
  have hK0 : 0<K := by omega
  have hq0 : 0<q := by omega
  have hW0 : 0<W m := by by_contra! h; simp [show W m=0 by omega] at hj
  have hLU : L m+W m=U m := by
    unfold W at *
    omega
  have hL : 0<L m := by simp [L]
  have hqj : q*j+r< K*W m := by
    calc
      q*j+r < q*(j+1) := by rw [mul_add,mul_one]; omega
      _ ≤ q*((K/q)*W m) := Nat.mul_le_mul_left q (by omega)
      _ = K*W m := by rw [←mul_assoc,mul_comm q (K/q),Nat.div_mul_cancel hqd]
  have hLOW : K*L m≤K*L m+q*j+r := by omega
  have hHIGH : K*L m+q*j+r<K*U m := by rw [←hLU,mul_add]; omega
  have hU : m*U m≤D := by unfold U; exact Nat.mul_div_le _ _
  have hL' : D<(m+1)*L m := by
    unfold L
    rw [mul_comm (m+1)]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<m+1)).mp (show D/(m+1)<D/(m+1)+1 by omega)
  have hlo : m*(K*L m+q*j+r)≤D*K := by
    calc
      m*(K*L m+q*j+r) ≤ m*(K*U m) := Nat.mul_le_mul_left _ (by omega)
      _ = (m*U m)*K := by ring
      _ ≤ D*K := Nat.mul_le_mul_right _ hU
  have hhi : D*K<(m+1)*(K*L m+q*j+r) := by
    calc
      D*K < ((m+1)*L m)*K := Nat.mul_lt_mul_of_pos_right hL' hK0
      _ = (m+1)*(K*L m) := by ring
      _ ≤ (m+1)*(K*L m+q*j+r) := Nat.mul_le_mul_left _ hLOW
  have hB : q<K*L m+q*j+r := by nlinarith
  have hB' : K*L m+q*j+r < D*K := by nlinarith
  exact ⟨hB,hB',Nat.div_eq_of_lt_le hlo hhi⟩
theorem source_facts {K M skip m q j r : ℕ}
    (h : (⟨⟨m,q⟩,(j,r)⟩ : Σ _ : Σ _ : ℕ, ℕ, ℕ×ℕ) ∈ src K M skip) :
    (⟨m,q⟩ : Σ _ : ℕ, ℕ) ∈ keys M skip ∧ j<(K/q)*W m ∧ r<q ∧ q.Coprime r := by
  simpa [src,fiber,residues,and_assoc] using h
theorem map_valid (M skip : ℕ) (hM : M≤1000) :
    Set.MapsTo (target (T*C M skip)) (src (T*C M skip) M skip : Set _) (valPairs (D*(T*C M skip)) : Set _) := by
  intro p hp
  rcases p with ⟨⟨m,q⟩,j,r⟩
  let K := T*C M skip
  have hK : 1000000≤K := by unfold K T; have := C_pos M skip; omega
  obtain ⟨hk,hj,hr,hcop⟩ := source_facts hp
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  have hqd : q∣K := dvd_mul_of_dvd_right (dvd_C hk) _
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
theorem map_inj (M skip : ℕ) (hM : M≤1000) :
    Set.InjOn (target (T*C M skip)) (src (T*C M skip) M skip : Set _) := by
  intro p hp p' hp' heq
  rcases p with ⟨⟨m,q⟩,j,r⟩
  rcases p' with ⟨⟨m',q'⟩,j',r'⟩
  let K := T*C M skip
  have hK : 1000000≤K := by unfold K T; have := C_pos M skip; omega
  change (q,K*L m+q*j+r)=(q',K*L m'+q'*j'+r') at heq
  have hqq : q=q' := congrArg Prod.fst heq
  subst q'
  have hb : K*L m+q*j+r=K*L m'+q*j'+r' := congrArg Prod.snd heq
  obtain ⟨hk,hj,hr,hcop⟩ := source_facts hp
  obtain ⟨hk',hj',hr',hcop'⟩ := source_facts hp'
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  have hqd : q∣K := dvd_mul_of_dvd_right (dvd_C hk) _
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
def coeff (m q : ℕ) : ℕ := W m*(T*q.totient/q)
def cert (M skip : ℕ) : ℕ := ∑ m∈Icc 2 M, ∑ q∈qs skip m, coeff m q
theorem fiber_card_lower {M skip m q : ℕ} (hk : (⟨m,q⟩ : Σ _ : ℕ, ℕ) ∈ keys M skip) :
    C M skip*coeff m q ≤ (fiber (T*C M skip) ⟨m,q⟩).card := by
  obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
  let c := C M skip
  let k := T*c
  have hqd : q∣k := dvd_mul_of_dvd_right (dvd_C hk) _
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
theorem count_lower (M skip : ℕ) (hM : M≤1000) :
    C M skip*cert M skip ≤ v (D*(T*C M skip)) := by
  have hc := Finset.card_le_card_of_injOn (target (T*C M skip)) (map_valid M skip hM) (map_inj M skip hM)
  calc
    C M skip*cert M skip = ∑ k ∈ keys M skip, C M skip*coeff k.1 k.2 := by
      rw [keys,Finset.sum_sigma]; simp [cert,Finset.mul_sum]
    _ ≤ ∑ k ∈ keys M skip, (fiber (T*C M skip) k).card := by
      apply Finset.sum_le_sum
      intro k hk
      rcases k with ⟨m,q⟩
      exact fiber_card_lower hk
    _ = (src (T*C M skip) M skip).card := (Finset.card_sigma _ _).symm
    _ ≤ v (D*(T*C M skip)) := hc
theorem C_avoid_seven (M : ℕ) : ¬7∣C M 7 := by
  unfold C
  have hprime : Nat.Prime 7 := by decide
  have aux (s : Finset ℕ) (hs : ∀ q∈s, ¬7∣q) : ¬7∣ ∏ q∈s,q := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro hh
      rcases hprime.dvd_mul.mp hh with h|h
      · exact hs a (Finset.mem_insert_self _ _) h
      · exact ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) h
  apply aux
  intro q hq
  simp only [Finset.mem_filter,eligible] at hq
  exact fun h => (hq.2.2.resolve_left (by decide)) (Nat.mod_eq_zero_of_dvd h)
theorem N_avoid_seven (M : ℕ) : ¬7∣D*(T*C M 7) := by
  have hprime : Nat.Prime 7 := by decide
  intro h
  rcases hprime.dvd_mul.mp h with h|h
  · exact (by decide : ¬7∣D) h
  · rcases hprime.dvd_mul.mp h with h|h
    · exact (by decide : ¬7∣T) h
    · exact C_avoid_seven M h
def certQ (M skip : ℕ) : ℕ :=
  ∑ q∈(Icc 2 M).filter (eligible skip), (T*q.totient/q) * ∑ t∈Icc 1 (M/q), W (q*t)
def qkeys (M skip : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Icc 2 M).filter (eligible skip)).sigma (fun q => Icc 1 (M/q))
theorem cert_eq_Q (M skip : ℕ) : cert M skip = certQ M skip := by
  calc
    cert M skip = ∑ k∈keys M skip, coeff k.1 k.2 := by rw [keys,Finset.sum_sigma]; rfl
    _ = ∑ k∈qkeys M skip, coeff (k.1*k.2) k.1 := by
      refine Finset.sum_nbij' (fun k : Σ _ : ℕ, ℕ => ⟨k.2,k.1/k.2⟩)
        (fun k : Σ _ : ℕ, ℕ => ⟨k.1*k.2,k.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rcases k with ⟨m,q⟩
        obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
        have hqm' : q≤m := Nat.le_of_dvd (by omega) hqm
        simp only [qkeys,Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc]
        exact ⟨⟨⟨hq,le_trans hqm' hmM⟩,he⟩,
          (Nat.le_div_iff_mul_le (by omega : 0<q)).2 (by simp [hqm']),Nat.div_le_div_right hmM⟩
      · intro k hk
        rcases k with ⟨q,t⟩
        simp only [qkeys,Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc] at hk
        obtain ⟨⟨⟨hq,hqM⟩,he⟩,ht,htM⟩ := hk
        have hm : 2≤q*t := by nlinarith
        have hmM : q*t≤M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0<q)).1 htM
        simp only [keys,Finset.mem_sigma,Finset.mem_Icc,qs,Finset.mem_filter,Nat.mem_divisors]
        exact ⟨⟨hm,hmM⟩,⟨⟨t,rfl⟩,by omega⟩,he⟩
      · intro k hk
        rcases k with ⟨m,q⟩
        obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
        change (⟨q*(m/q),q⟩ : Σ _ : ℕ, ℕ)=⟨m,q⟩
        rw [mul_comm q, Nat.div_mul_cancel hqm]
      · intro k hk
        rcases k with ⟨q,t⟩
        simp only [qkeys,Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc] at hk
        change (⟨q,q*t/q⟩ : Σ _ : ℕ, ℕ)=⟨q,t⟩
        rw [Nat.mul_div_cancel_left _ (by omega : 0<q)]
      · intro k hk
        rcases k with ⟨m,q⟩
        obtain ⟨hm,hmM,hq,hqm,he⟩ := key_facts hk
        change coeff m q = coeff (q*(m/q)) q
        rw [mul_comm q, Nat.div_mul_cancel hqm]
    _ = certQ M skip := by
      rw [qkeys,Finset.sum_sigma,certQ]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [coeff]
      exact Nat.mul_comm _ _
def N65 : ℕ := D*(T*C 800 0)
def N66 : ℕ := D*(T*C 200 7)
theorem counter65_of_cert (h : D*T<2*cert 800 0) : 0<N65 ∧ N65<2*v N65 := by
  have hc := C_pos 800 0
  have hv := count_lower 800 0 (by decide)
  refine ⟨Nat.mul_pos (by decide : 0<D) (Nat.mul_pos (by decide : 0<T) hc),?_⟩
  calc
    N65 = C 800 0*(D*T) := by unfold N65; ring
    _ < C 800 0*(2*cert 800 0) := Nat.mul_lt_mul_of_pos_left h hc
    _ = 2*(C 800 0*cert 800 0) := by ring
    _ ≤ 2*v N65 := Nat.mul_le_mul_left _ hv
theorem counter66_of_cert (h : 9*(D*T)<20*cert 200 7) :
    0<N66 ∧ ¬420∣N66 ∧ 9*N66<20*v N66 := by
  have hc := C_pos 200 7
  have hv := count_lower 200 7 (by decide)
  refine ⟨Nat.mul_pos (by decide : 0<D) (Nat.mul_pos (by decide : 0<T) hc),?_,?_⟩
  · intro hn
    exact N_avoid_seven 200 (dvd_trans (by decide : 7∣420) hn)
  · calc
      9*N66 = C 200 7*(9*(D*T)) := by unfold N66; ring
      _ < C 200 7*(20*cert 200 7) := Nat.mul_lt_mul_of_pos_left h hc
      _ = 20*(C 200 7*cert 200 7) := by ring
      _ ≤ 20*v N66 := Nat.mul_le_mul_left _ hv
end DivPairs
