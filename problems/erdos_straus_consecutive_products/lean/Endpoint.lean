module
public import problems.erdos_straus_consecutive_products.lean.Arithmetic
public import Mathlib.Data.ZMod.Basic
@[expose] public section

namespace ErdosStrausProducts
open Finset
open scoped BigOperators Nat

private lemma blockProd_eq_asc (n k : ℕ) : blockProd n k = (n+1).ascFactorial k := by
  rw [Nat.ascFactorial_eq_prod_range, blockProd]
  apply prod_congr rfl
  intro i _; omega

private lemma factorial_dvd_block (n k : ℕ) : k ! ∣ blockProd n k := by
  rw [blockProd_eq_asc]
  exact Nat.factorial_dvd_ascFactorial _ _

private lemma dvd_block_of_mem {n k i b : ℕ} (hi : i < k) (h : b ∣ n+i+1) : b ∣ blockProd n k := by
  unfold blockProd
  exact h.trans (dvd_prod_of_mem _ (mem_range.mpr hi))

private lemma blockProd_last (m k : ℕ) (hk : 0 < k) :
    blockProd m k = blockProd m (k-1) * (m+k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rw [blockProd, prod_range_succ, blockProd, Nat.add_assoc m l 1]

private lemma blockProd_first (M k : ℕ) (hM : 0 < M) (hk : 0 < k) :
    blockProd (M-1) k = M * blockProd M (k-1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rw [blockProd, prod_range_succ', blockProd]
  have he : M-1+0+1 = M := by omega
  rw [he,mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _; omega

private lemma factorial_product_dvd_erase {n j k : ℕ} (hj : j < k) :
    j ! * (k-j-1)! ∣ ∏ i ∈ (range k).erase j, (n+i+1) := by
  rw [prod_erase_range _ hj]
  have h₁ : j ! ∣ ∏ i ∈ range j,(n+i+1) := factorial_dvd_block n j
  have h₂ : (k-j-1)! ∣ ∏ i ∈ range (k-j-1),(n+(j+1+i)+1) := by
    have H := factorial_dvd_block (n+j+1) (k-j-1)
    unfold blockProd at H
    convert H using 1
    apply prod_congr rfl
    intro i _; omega
  exact mul_dvd_mul h₁ h₂

private lemma erase_prod_mod {n j k b : ℕ} (hj : j < k) (hb : b ∣ n+j+1) :
    ((∏ i ∈ (range k).erase j, (n+i+1) : ℕ) : ZMod b) =
      (-1 : ZMod b)^j * ((j ! * (k-j-1)! : ℕ) : ZMod b) := by
  have hz : ((n+j+1 : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  rw [prod_erase_range _ hj, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, Nat.cast_mul]
  have hleft : (∏ i ∈ range j, ((n+i+1 : ℕ) : ZMod b)) =
      (-1 : ZMod b)^j * ((j ! : ℕ) : ZMod b) := by
    calc
      _ = ∏ i ∈ range j, (-1 : ZMod b) * ((j-i : ℕ) : ZMod b) := by
        apply prod_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have he : n+i+1+(j-i)=n+j+1 := by omega
        have hcast : ((n+i+1 : ℕ) : ZMod b) + ((j-i : ℕ) : ZMod b) = 0 := by
          rw [← Nat.cast_add, he, hz]
        simpa only [neg_one_mul] using eq_neg_of_add_eq_zero_left hcast
      _ = (∏ _i ∈ range j, (-1 : ZMod b)) * ∏ i ∈ range j, ((j-i : ℕ) : ZMod b) := prod_mul_distrib
      _ = _ := by
        rw [prod_const, card_range, ← Nat.cast_prod, Nat.factorial_eq_prod_range_add_one]
        congr 2
        rw [← prod_range_reflect (fun i : ℕ => i+1) j]
        apply prod_congr rfl
        intro i hi
        have := mem_range.mp hi
        omega
  have hright : (∏ i ∈ range (k-j-1), ((n+(j+1+i)+1 : ℕ) : ZMod b)) =
      (((k-j-1)! : ℕ) : ZMod b) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    have he : n+(j+1+i)+1=(n+j+1)+(i+1) := by omega
    rw [he, Nat.cast_add, hz, zero_add]
  rw [hleft, hright]
  ring

/-- Explicit later endpoint from one small-prime part shorter than the block. -/
theorem endpoint_construction {n k j : ℕ} (hk : 6 ≤ k) (hj : j < k)
    (hn : 2*(k-1)! + k ≤ n) (hd : smallPart k (n+j+1) < k) :
    ∃ m : ℕ, n < m ∧ blockProd n k ∣ blockProd m k ∧
      m ≤ (k-1)*(n+k)^(k-1) := by
  classical
  let d := smallPart k (n+j+1)
  let b := largePart k (n+j+1)
  let D := j ! * (k-j-1)!
  let P := ∏ i ∈ (range k).erase j, (n+i+1)
  have hdpos : 0 < d := smallPart_pos _ _
  have hdlt : d < k := hd
  have hb_dvd : b ∣ n+j+1 := largePart_dvd _ _ (by omega)
  have hdb : d*b = n+j+1 := smallPart_mul_largePart _ _ (by omega)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hDdvd : D ∣ (k-1)! := by
    dsimp [D]
    convert Nat.factorial_mul_factorial_dvd_factorial_add j (k-j-1) using 2
    omega
  have hbcop : Nat.Coprime b (k-1)! := largePart_coprime_factorial _ _ (by omega)
  have hbdcop : Nat.Coprime b D := hbcop.coprime_dvd_right hDdvd
  obtain ⟨t, ht⟩ : D ∣ P := factorial_product_dvd_erase hj
  let M := d*t
  have hMD : M*D = d*P := by dsimp [M]; rw [ht]; ring
  have hDx : D ≤ (k-1)! := Nat.le_of_dvd (Nat.factorial_pos _) hDdvd
  have hDs : 2*D ≤ n+1 := by omega
  have hcard : ((range k).erase j).card = k-1 := by simp [mem_range.mpr hj]
  have hPlo : (n+1)^(k-1) ≤ P := by
    calc
      (n+1)^(k-1) = ∏ _i ∈ (range k).erase j, (n+1) := by rw [prod_const, hcard]
      _ ≤ P := prod_le_prod fun _i _ => by omega
  have hPhi : P ≤ (n+k)^(k-1) := by
    calc
      P ≤ ∏ _i ∈ (range k).erase j, (n+k) := prod_le_prod fun i hi => by
        have := mem_range.mp (mem_erase.mp hi).2
        omega
      _ = (n+k)^(k-1) := by rw [prod_const, hcard]
  have hPlo2 : (n+1)^2 ≤ P := by
    exact (pow_le_pow_right₀ (by omega : 1 ≤ n+1) (by omega : 2 ≤ k-1)).trans hPlo
  have hMPlo : (n+1)^2 ≤ M*D := by
    rw [hMD]
    calc
      (n+1)^2 ≤ P := hPlo2
      _ ≤ d*P := by exact Nat.le_mul_of_pos_left P hdpos
  have hMlo : 2*(n+1) ≤ M := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_right h hDpos
    have hh' : 2*(n+1)*D ≤ (n+1)^2 := by
      calc
        _ = (2*D)*(n+1) := by ring
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_right _ hDs
        _ = _ := by ring
    omega
  have hMhi : M ≤ (k-1)*(n+k)^(k-1) := by
    calc
      M ≤ M*D := Nat.le_mul_of_pos_right M hDpos
      _ = d*P := hMD
      _ ≤ (k-1)*(n+k)^(k-1) := Nat.mul_le_mul (by omega) hPhi
  have hsource : blockProd n k = M*(b*D) := by
    unfold blockProd
    have hp : (∏ i ∈ range k,(n+i+1)) = P*(n+j+1) := by
      exact (prod_erase_mul _ _ (mem_range.mpr hj)).symm
    rw [hp, ← hdb, ht]
    dsimp [M]
    ring
  have hDunit : IsUnit (D : ZMod b) := (ZMod.isUnit_iff_coprime _ _).2 hbdcop.symm
  have hMsign : (M : ZMod b) = (-1 : ZMod b)^j * (d : ZMod b) := by
    apply hDunit.mul_right_cancel
    have H : ((M*D : ℕ) : ZMod b) = ((d*P : ℕ) : ZMod b) := congrArg (fun x : ℕ => (x : ZMod b)) hMD
    simp only [Nat.cast_mul] at H
    rw [H]
    change (d : ZMod b) * ((∏ i ∈ (range k).erase j,(n+i+1) : ℕ) : ZMod b) = _
    rw [erase_prod_mod hj hb_dvd]
    dsimp [D]
    ring
  rcases neg_one_pow_eq_or (ZMod b) j with hs|hs
  · let m := M-k
    have hmk : m+k = M := by dsimp [m]; omega
    have hbdiff : b ∣ M-d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (show d ≤ M by omega), hMsign, hs, one_mul, sub_self]
    have hotherB : b ∣ blockProd m (k-1) := by
      apply dvd_block_of_mem (i := k-d-1) (by omega)
      have he : m+(k-d-1)+1=M-d := by omega
      rwa [he]
    have hotherD : D ∣ blockProd m (k-1) := hDdvd.trans (factorial_dvd_block _ _)
    have hother : b*D ∣ blockProd m (k-1) := hbdcop.mul_dvd_of_dvd_of_dvd hotherB hotherD
    refine ⟨m, by dsimp [m]; omega, ?_, ?_⟩
    · rw [hsource, blockProd_last _ _ (by omega), hmk, mul_comm (blockProd m (k-1)) M]
      exact mul_dvd_mul_left M hother
    · exact (Nat.sub_le _ _).trans hMhi
  · let m := M-1
    have hbplus : b ∣ M+d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, hMsign, hs, neg_one_mul, neg_add_cancel]
    have hotherB : b ∣ blockProd M (k-1) := by
      apply dvd_block_of_mem (i := d-1) (by omega)
      have he : M+(d-1)+1=M+d := by omega
      rwa [he]
    have hotherD : D ∣ blockProd M (k-1) := hDdvd.trans (factorial_dvd_block _ _)
    have hother : b*D ∣ blockProd M (k-1) := hbdcop.mul_dvd_of_dvd_of_dvd hotherB hotherD
    refine ⟨m, by dsimp [m]; omega, ?_, ?_⟩
    · dsimp [m]
      rw [hsource, blockProd_first _ _ (by omega) (by omega)]
      exact mul_dvd_mul_left M hother
    · exact (Nat.sub_le _ _).trans hMhi

end ErdosStrausProducts
