module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace BalancedBeta
open Finset
open scoped Classical
noncomputable section

/-- The sum of reciprocal odd primes up to the integral cap N. -/
def oddPrimeMass (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1:ℝ)/p

def reciprocalMass (P : Finset ℕ) (s : ℕ→ℕ) : ℝ :=
  ∑ p ∈ P, (1:ℝ)/(s p:ℝ)

def unitExponents (P : Finset ℕ) (s : ℕ→ℕ) : Finset ℕ := P.filter (fun p=>s p=1)
def squareExponents (P : Finset ℕ) (s : ℕ→ℕ) : Finset ℕ := P.filter (fun p=>s p=2)

def OddFactor (n : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣n

/-- A positive exponent at least 3 without an odd prime divisor is a multiple of 4. -/
theorem four_dvd_of_no_odd_factor {n : ℕ} (hn : 3≤n) (hno : ¬OddFactor n) : 4∣n := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  have he : p=2 := by
    by_contra hne
    exact hno ⟨p,hp,hne,hpd⟩
  rw [he] at hpd
  obtain ⟨t,ht⟩ := hpd
  have ht2 : 2≤t := by omega
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show t≠1 by omega)
  have hq2 : q=2 := by
    by_contra hne
    exact hno ⟨q,hq,hne,hqd.trans (ht ▸ dvd_mul_left _ _)⟩
  rw [hq2] at hqd
  obtain ⟨u,hu⟩:=hqd
  exact ⟨u,by omega⟩

private theorem mass_nonnegative (P : Finset ℕ) (s : ℕ→ℕ) : 0≤reciprocalMass P s := by
  unfold reciprocalMass
  exact Finset.sum_nonneg fun p hp=>by positivity

private theorem mass_mono {P Q : Finset ℕ} {s : ℕ→ℕ} (hPQ : P⊆Q) :
    reciprocalMass P s≤reciprocalMass Q s := by
  unfold reciprocalMass
  exact Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun p hp hnp=>by positivity)

/-- The reciprocal mass of exponents at least three, with pairwise gcd at most two. -/
theorem high_mass_upper {P : Finset ℕ} {s : ℕ→ℕ} {N : ℕ}
    (hge : ∀ p∈P, 3≤s p) (hcap : ∀ p∈P, s p≤N)
    (hcop : ∀ p∈P, ∀ q∈P, p≠q → Nat.gcd (s p) (s q)≤2) :
    reciprocalMass P s≤(1:ℝ)/4+oddPrimeMass N := by
  classical
  let E := P.filter (fun p => ¬OddFactor (s p))
  let O := P.filter (fun p => OddFactor (s p))
  have hE4 (p : ℕ) (hp : p∈E) : 4∣s p :=
    four_dvd_of_no_odd_factor (hge p (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
  have hEcard : E.card≤1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hn
    have H := Nat.dvd_gcd (hE4 p hp) (hE4 q hq)
    have hc:=hcop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hn
    have hg : 0<Nat.gcd (s p) (s q) := Nat.gcd_pos_of_pos_left _ (by have := hge p (Finset.mem_filter.mp hp).1; omega)
    have hh := Nat.le_of_dvd hg H
    omega
  have hEmass : reciprocalMass E s≤(1:ℝ)/4 := by
    unfold reciprocalMass
    calc
      _ ≤ ∑ p∈E, (1:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hs : 4≤s p := Nat.le_of_dvd (by have := hge p (Finset.mem_filter.mp hp).1; omega) (hE4 p hp)
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
      _ = E.card * ((1:ℝ)/4) := by simp
      _ ≤ _ := by
        have H : (E.card:ℝ)≤1:=by exact_mod_cast hEcard
        linarith
  let choose (p : ℕ) : ℕ := if hp:p∈O then Classical.choose ((Finset.mem_filter.mp hp).2) else 2
  have hchoose (p : ℕ) (hp : p∈O) : (choose p).Prime ∧ choose p≠2 ∧ choose p∣s p := by
    unfold choose
    rw [dite_eq_left hp]
    exact Classical.choose_spec ((Finset.mem_filter.mp hp).2)
  have hinj : Set.InjOn choose O := by
    intro p hp q hq he
    by_contra hn
    have hpO : p∈O := hp
    have hqO : q∈O := hq
    have hpd := hchoose p hpO
    have hqd := hchoose q hqO
    have H : choose p ∣ Nat.gcd (s p) (s q) := Nat.dvd_gcd hpd.2.2 (he ▸ hqd.2.2)
    have hg : 0<Nat.gcd (s p) (s q) := Nat.gcd_pos_of_pos_left _ (by have := hge p (Finset.mem_filter.mp hpO).1; omega)
    have hle := Nat.le_of_dvd hg H
    have hh:=hcop p (Finset.mem_filter.mp hpO).1 q (Finset.mem_filter.mp hqO).1 hn
    have ht:=hpd.1.two_le
    exact hpd.2.1 (by omega)
  have hsub : O.image choose ⊆ (Finset.Icc 3 N).filter Nat.Prime := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have H:=hchoose p hp
    have hle := Nat.le_of_dvd (by have := hge p (Finset.mem_filter.mp hp).1; omega) H.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := H.1.two_le; omega, by have := hcap p (Finset.mem_filter.mp hp).1; omega⟩,H.1⟩
  have hOmass : reciprocalMass O s≤oddPrimeMass N := by
    unfold reciprocalMass oddPrimeMass
    calc
      _ ≤ ∑ p∈O, (1:ℝ)/(choose p:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have H:=hchoose p hp
        have hle:=Nat.le_of_dvd (by have:=hge p (Finset.mem_filter.mp hp).1; omega) H.2.2
        exact one_div_le_one_div_of_le (by exact_mod_cast H.1.pos) (by exact_mod_cast hle)
      _ = ∑ q∈O.image choose, (1:ℝ)/q := (Finset.sum_image (f:=fun q : ℕ => (1:ℝ)/(q:ℝ)) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have hsplit : reciprocalMass O s+reciprocalMass E s=reciprocalMass P s := by
    unfold reciprocalMass O E
    exact Finset.sum_filter_add_sum_filter_not P (fun p=>OddFactor (s p)) (fun p=>(1:ℝ)/(s p:ℝ))
  linarith

/-- Uniform mass upper bound; unit and square exponents counted separately. -/
theorem reciprocal_mass_upper {P : Finset ℕ} {s : ℕ→ℕ} {N : ℕ}
    (hpos : ∀ p∈P,0<s p) (hcap : ∀ p∈P,s p≤N)
    (hcop : ∀ p∈P,∀ q∈P,p≠q→Nat.gcd (s p) (s q)≤2) :
    reciprocalMass P s≤(unitExponents P s).card + (squareExponents P s).card/2 +
      (1:ℝ)/4 + oddPrimeMass N := by
  classical
  let U := unitExponents P s
  let V := squareExponents P s
  let W := P.filter (fun p=>s p≠1)
  let H := W.filter (fun p=>s p≠2)
  have hu : reciprocalMass U s=U.card := by
    unfold reciprocalMass U unitExponents
    calc
      _ = ∑ p∈P.filter (fun p=>s p=1), (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
        norm_num
      _ = _ := by simp
  have Hsq : W.filter (fun p=>s p=2)=V := by
    ext p
    simp [W,V,squareExponents]
    omega
  have hv : reciprocalMass V s=(V.card:ℝ)/2 := by
    unfold reciprocalMass V squareExponents
    calc
      _ = ∑ p∈P.filter (fun p=>s p=2), (1:ℝ)/2 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
        norm_num
      _ = _ := by simp [div_eq_mul_inv]
  have hsplit1 : reciprocalMass U s+reciprocalMass W s=reciprocalMass P s := by
    unfold reciprocalMass U unitExponents W
    exact Finset.sum_filter_add_sum_filter_not P (fun p=>s p=1) (fun p=>(1:ℝ)/(s p:ℝ))
  have hsplit2 : reciprocalMass V s+reciprocalMass H s=reciprocalMass W s := by
    rw [←Hsq]
    unfold reciprocalMass H
    exact Finset.sum_filter_add_sum_filter_not W (fun p=>s p=2) (fun p=>(1:ℝ)/(s p:ℝ))
  have hHP (p : ℕ) (hp : p∈H) : p∈P := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hge (p : ℕ) (hp : p∈H) : 3≤s p := by
    have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp2 := (Finset.mem_filter.mp hp).2
    have := hpos p (hHP p hp)
    omega
  have hh:=high_mass_upper hge (fun p hp=>hcap p (hHP p hp)) (fun p hp q hq hne=>hcop p (hHP p hp) q (hHP q hq) hne)
  change reciprocalMass P s≤(U.card:ℝ)+(V.card:ℝ)/2+1/4+oddPrimeMass N
  linarith

/-- One comparison prime may be removed from the cap, with its mass bounded
using any positive integral lower bound on its exponent. -/
theorem reciprocal_mass_upper_except_bound {P : Finset ℕ} {s : ℕ→ℕ} {N q m : ℕ}
    (hpos : ∀ p∈P,0<s p) (hcap : ∀ p∈P,p≠q→s p≤N)
    (hmpos : 0<m) (hq : m≤s q) (hcop : ∀ p∈P,∀ p'∈P,p≠p'→Nat.gcd (s p) (s p')≤2) :
    reciprocalMass P s≤(unitExponents P s).card+(squareExponents P s).card/2+
      (1:ℝ)/4+oddPrimeMass N+1/(m:ℝ) := by
  classical
  let Q := P.erase q
  have hQP : Q⊆P := Finset.erase_subset _ _
  have H := reciprocal_mass_upper (P:=Q) (s:=s) (N:=N)
    (fun p hp=>hpos p (hQP hp))
    (fun p hp=>hcap p (hQP hp) (Finset.mem_erase.mp hp).1)
    (fun p hp p' hp' hne=>hcop p (hQP hp) p' (hQP hp') hne)
  have hU : (unitExponents Q s).card≤(unitExponents P s).card := Finset.card_le_card (Finset.filter_subset_filter _ hQP)
  have hV : (squareExponents Q s).card≤(squareExponents P s).card := Finset.card_le_card (Finset.filter_subset_filter _ hQP)
  have hUR : ((unitExponents Q s).card:ℝ)≤(unitExponents P s).card := by exact_mod_cast hU
  have hVR : ((squareExponents Q s).card:ℝ)≤(squareExponents P s).card := by exact_mod_cast hV
  by_cases hm : q∈P
  · have hs : reciprocalMass Q s+(1:ℝ)/(s q:ℝ)=reciprocalMass P s := by
      unfold reciprocalMass Q
      exact Finset.sum_erase_add _ _ hm
    have hqr : (1:ℝ)/(s q:ℝ)≤(1:ℝ)/m := one_div_le_one_div_of_le (by exact_mod_cast hmpos) (by exact_mod_cast hq)
    linarith
  · have he : Q=P := Finset.erase_eq_of_notMem hm
    rw [he] at H
    have hnon : 0≤(1:ℝ)/(m:ℝ) := by positivity
    linarith

/-- The comparison exponent is at least three. -/
theorem reciprocal_mass_upper_except {P : Finset ℕ} {s : ℕ→ℕ} {N q : ℕ}
    (hpos : ∀ p∈P,0<s p) (hcap : ∀ p∈P,p≠q→s p≤N)
    (hq : 3≤s q) (hcop : ∀ p∈P,∀ p'∈P,p≠p'→Nat.gcd (s p) (s p')≤2) :
    reciprocalMass P s≤(unitExponents P s).card+(squareExponents P s).card/2+
      (1:ℝ)/4+oddPrimeMass N+1/3 := by
  simpa using reciprocal_mass_upper_except_bound hpos hcap (by decide : 0<3) hq hcop

#print axioms reciprocal_mass_upper
#print axioms reciprocal_mass_upper_except
#print axioms reciprocal_mass_upper_except_bound
end
end BalancedBeta
