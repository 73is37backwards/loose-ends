module

public import problems.erdos_gpf_exponent_irrationality.lean.FiniteAP
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset

def highPrimes (Y p : ℕ) : Finset ℕ := (primesUpTo Y).filter (fun q => p<q)
def roughSets (Y p : ℕ) : Finset (Finset ℕ) :=
  (highPrimes Y p).powerset.filter (fun S => (∏ q ∈ S, q)≤Y)
def smoothSet (Y p : ℕ) : Finset ℕ := (Ico 1 (Y+1)).filter (fun a => a.maxPrimeFac≤p)

@[simp] theorem mem_highPrimes {Y p q : ℕ} : q∈highPrimes Y p ↔ p<q ∧ q≤Y ∧ q.Prime := by
  simp [highPrimes,and_left_comm,and_comm]

@[simp] theorem mem_roughSets {Y p : ℕ} {S : Finset ℕ} : S∈roughSets Y p ↔
    S⊆highPrimes Y p ∧ (∏ q ∈ S,q)≤Y := by simp [roughSets]

@[simp] theorem mem_smoothSet {Y p a : ℕ} : a∈smoothSet Y p ↔
    1≤a ∧ a≤Y ∧ a.maxPrimeFac≤p := by simp [smoothSet,and_assoc]

theorem high_prime_coprime {M p Y q : ℕ} (hM : 0<M) (hp : M≤p) (hq : q∈highPrimes Y p) :
    M.Coprime q := by
  have hq' := mem_highPrimes.mp hq
  apply Nat.Coprime.symm
  exact hq'.2.2.coprime_iff_not_dvd.mpr fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hM h)) (lt_of_le_of_lt hp hq'.1)

theorem high_prod_pos {Y p : ℕ} {S : Finset ℕ} (hS : S⊆highPrimes Y p) : 0 < ∏ q ∈ S,q :=
  Finset.prod_pos fun _q hq => (mem_highPrimes.mp (hS hq)).2.2.pos

theorem high_prod_dvd_iff {Y p a : ℕ} {S : Finset ℕ} (ha : a≠0) (hS : S⊆highPrimes Y p) :
    (∏ q∈S,q)∣a ↔ S⊆(highPrimes Y p).filter (fun q => q∣a) := by
  constructor
  · intro h q hq
    exact mem_filter.mpr ⟨hS hq,(dvd_prod_of_mem id hq).trans h⟩
  · intro h
    apply (prod_dvd_prod_of_subset S a.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd a)
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨(mem_highPrimes.mp (hS hq)).2.2,(mem_filter.mp (h hq)).2,ha⟩

theorem smooth_iff_no_high {Y p a : ℕ} (ha : 1≤a) (haY : a≤Y) (hp : 1≤p) :
    a.maxPrimeFac≤p ↔ (highPrimes Y p).filter (fun q => q∣a)=∅ := by
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq1,hqd⟩ := mem_filter.mp hq
    have hq' := mem_highPrimes.mp hq1
    have hl := Nat.le_maxPrimeFac (by omega : a≠0) hq'.2.2 hqd
    omega
  · intro h
    by_contra hh
    have hp' : 1<a := (Nat.one_lt_maxPrimeFac_iff.mp (by omega : 1<a.maxPrimeFac))
    have hmem : a.maxPrimeFac ∈ (highPrimes Y p).filter (fun q => q∣a) := by
      refine mem_filter.mpr ⟨mem_highPrimes.mpr ⟨by omega,Nat.maxPrimeFac_le.trans haY,Nat.prime_maxPrimeFac_of_one_lt hp'⟩,Nat.maxPrimeFac_dvd⟩
    rw [h] at hmem
    exact notMem_empty _ hmem

theorem indicator_smooth_ie {Y p a : ℕ} (ha : 1≤a) (haY : a≤Y) (hp : 1≤p) :
    (if a.maxPrimeFac≤p then (1:ℝ) else 0) =
      ∑ S ∈ roughSets Y p, if (∏ q∈S,q)∣a then (-1:ℝ)^S.card else 0 := by
  let B := (highPrimes Y p).filter (fun q => q∣a)
  have he : B.powerset = (roughSets Y p).filter (fun S => (∏ q∈S,q)∣a) := by
    ext S
    simp only [mem_powerset,mem_filter,mem_roughSets]
    constructor
    · intro h
      have hs : S⊆highPrimes Y p := h.trans (filter_subset _ _)
      have hd := (high_prod_dvd_iff (by omega : a≠0) hs).mpr h
      exact ⟨⟨hs,(Nat.le_of_dvd (by omega : 0<a) hd).trans haY⟩,hd⟩
    · rintro ⟨⟨hs,_⟩,hd⟩
      exact (high_prod_dvd_iff (by omega : a≠0) hs).mp hd
  rw [← sum_filter, ← he]
  simp only [smooth_iff_no_high ha haY hp]
  change (if B=∅ then (1:ℝ) else 0) = ∑ S∈B.powerset, (-1:ℝ)^S.card
  have hi := @sum_powerset_neg_one_pow_card ℕ inferInstance B
  by_cases h : B=∅ <;> simp only [h, ite_true, ite_false] at hi ⊢ <;> exact_mod_cast hi.symm

theorem smooth_ie (A : Finset ℕ) {Y p : ℕ} (hA : ∀ a∈A, 1≤a ∧ a≤Y) (hp : 1≤p) :
    (((A.filter (fun a => a.maxPrimeFac≤p)).card) : ℝ) =
      ∑ S∈roughSets Y p, (-1:ℝ)^S.card * ((A.filter (fun a => (∏ q∈S,q)∣a)).card : ℝ) := by
  rw [← sum_boole]
  calc
    _ = ∑ a∈A, ∑ S∈roughSets Y p, if (∏ q∈S,q)∣a then (-1:ℝ)^S.card else 0 := by
      apply sum_congr rfl
      intro a ha
      exact indicator_smooth_ie (hA a ha).1 (hA a ha).2 hp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S hS
      rw [← sum_filter, sum_const]
      simp [mul_comm]

theorem smooth_ap_error {M r p : ℕ} (hM : 0<M) (hr : r<M) (hp : M≤p) (Y : ℕ) :
    |(((apSet M r Y).filter (fun a => a.maxPrimeFac≤p)).card : ℝ) - ((smoothSet Y p).card:ℝ)/M|
      ≤ 2*((roughSets Y p).card:ℝ) := by
  have hp1 : 1≤p := by omega
  have h1 := smooth_ie (apSet M r Y) (Y:=Y) (p:=p) (by intro a ha; exact ⟨(mem_apSet.mp ha).1,(mem_apSet.mp ha).2.1⟩) hp1
  have h2 := smooth_ie (Ico 1 (Y+1)) (Y:=Y) (p:=p) (by intro a ha; have hh:=mem_Ico.mp ha; omega) hp1
  change ((smoothSet Y p).card:ℝ) = _ at h2
  rw [h1,h2, sum_div, ← sum_sub_distrib]
  have h3 : ∀ S∈roughSets Y p,
      |(-1:ℝ)^S.card * (((apSet M r Y).filter (fun a => (∏ q∈S,q)∣a)).card:ℝ) -
        (-1:ℝ)^S.card * (((Ico 1 (Y+1)).filter (fun a => (∏ q∈S,q)∣a)).card:ℝ) / M| ≤ 2 := by
    intro S hS
    have hs := (mem_roughSets.mp hS).1
    let d := ∏ q∈S,q
    have hd : 0<d := high_prod_pos hs
    have hc : M.Coprime d := Nat.Coprime.prod_right (fun q hq => high_prime_coprime hM hp (hs hq))
    have ha := multiples_ap_real hM hd hc hr Y
    have hb := multiples_count_real hd Y
    change |(-1:ℝ)^S.card * (((apSet M r Y).filter (fun a => d∣a)).card:ℝ) -
      (-1:ℝ)^S.card * (((Ico 1 (Y+1)).filter (fun a => d∣a)).card:ℝ) / M| ≤ 2
    rw [mul_div_assoc,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hM' : (0:ℝ)<M := by exact_mod_cast hM
    have hm1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
    rw [abs_le] at ha hb ⊢
    have hvl := (div_le_div_iff_of_pos_right hM').mpr hb.1
    have hvu := (div_le_div_iff_of_pos_right hM').mpr hb.2
    have hi : (1:ℝ)/M≤1 := (div_le_iff₀ hM').mpr (by simpa using hm1)
    rw [sub_div,neg_div] at hvl
    rw [sub_div] at hvu
    rw [div_div] at hvl hvu
    constructor <;> linarith [ha.1,ha.2,hvl,hvu,hi]
  calc
    _ ≤ ∑ S∈roughSets Y p, |(-1:ℝ)^S.card * (((apSet M r Y).filter (fun a => (∏ q∈S,q)∣a)).card:ℝ) -
        (-1:ℝ)^S.card * (((Ico 1 (Y+1)).filter (fun a => (∏ q∈S,q)∣a)).card:ℝ) / M| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S∈roughSets Y p, (2:ℝ) := sum_le_sum h3
    _ = _ := by simp [mul_comm]

end ErdosGPF
