module

public import problems.rainbow_ap_supersaturation.lean.Discrepancy

@[expose] public section

namespace RainbowAmplification
open Finset
def firstQuot (t p r : ℕ) := t/p + if r<t%p then 1 else 0
def origin (t p r : ℕ) := p*firstQuot t p r+r
def sliceLen (t M p r : ℕ) := (M-1-origin t p r)/p+1

lemma origin_bounds (t p r : ℕ) (hp : 0<p) (hr : r<p) :
    t≤origin t p r ∧ origin t p r<t+p := by
  have ht := Nat.mod_add_div t p
  have hrem := Nat.mod_lt t hp
  unfold origin firstQuot
  split_ifs with h
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Nat.add_zero]
    omega

lemma origin_mod (t p r : ℕ) (_hp : 0<p) (hr : r<p) (i : ℕ) :
    (origin t p r+p*i)%p=r := by
  unfold origin
  rw [Nat.add_mul_mod_self_left, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

lemma origin_mem (t M p r : ℕ) (hp : 0<p) (hr : r<p) (hM : t+p≤M)
    (i : ℕ) (hi : i<sliceLen t M p r) :
    origin t p r+p*i ∈ Ico t M := by
  obtain ⟨hl,hu⟩ := origin_bounds t p r hp hr
  have ho : origin t p r<M := hu.trans_le hM
  have hi' : i≤(M-1-origin t p r)/p := by unfold sliceLen at hi; omega
  have hm := (Nat.le_div_iff_mul_le hp).mp hi'
  rw [Nat.mul_comm i p] at hm
  exact mem_Ico.mpr ⟨by omega,by omega⟩

lemma origin_surj (t M p r : ℕ) (hp : 0<p) (hr : r<p) (hM : t+p≤M)
    (x : ℕ) (hx : x∈ Ico t M) (hxr : x%p=r) :
    ∃ i<sliceLen t M p r, origin t p r+p*i=x := by
  obtain ⟨hl,hu⟩ := origin_bounds t p r hp hr
  have ho : origin t p r<M := hu.trans_le hM
  obtain ⟨hxt,hxM⟩ := mem_Ico.mp hx
  have ht := Nat.mod_add_div t p
  have hxx := Nat.mod_add_div x p
  rw [hxr] at hxx
  have hdiv := Nat.div_le_div_right (c := p) hxt
  have hquot : firstQuot t p r≤x/p := by
    unfold firstQuot
    split_ifs with h
    · by_contra hn
      have hh : x/p=t/p := by omega
      rw [hh] at hxx
      omega
    · omega
  let i := x/p-firstQuot t p r
  have hpq : x/p=firstQuot t p r+i := by unfold i; omega
  have hxrepr : origin t p r+p*i=x := by
    rw [hpq,Nat.mul_add] at hxx
    unfold origin
    omega
  have hi : i≤(M-1-origin t p r)/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm i p]
    omega
  exact ⟨i,by unfold sliceLen; omega,hxrepr⟩

lemma sliceLen_bound (t M p r : ℕ) (hp : 0<p) (hr : r<p) (hM : t+p≤M) :
    p*sliceLen t M p r≤M-t+p := by
  obtain ⟨hl,hu⟩ := origin_bounds t p r hp hr
  have ho : origin t p r<M := hu.trans_le hM
  have hd := Nat.div_mul_le_self (M-1-origin t p r) p
  rw [Nat.mul_comm] at hd
  unfold sliceLen
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma slice_count (t M p r : ℕ) (hp : 0<p) (hr : r<p) (hM : t+p≤M)
    (c : ℕ → Fin 3) (col : Fin 3) :
    cnt ((Ico t M).filter fun x => c x=col) p r =
      ((range (sliceLen t M p r)).filter fun i => c (origin t p r+p*i)=col).card := by
  unfold cnt
  symm
  apply card_bij (fun i _ => origin t p r+p*i)
  · intro i hi
    obtain ⟨hi',hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨origin_mem t M p r hp hr hM i (mem_range.mp hi'), hc⟩, origin_mod t p r hp hr i⟩
  · intro i hi j hj hij
    have hh : p*i=p*j := by omega
    exact Nat.eq_of_mul_eq_mul_left hp hh
  · intro x hx
    obtain ⟨hx',hxr⟩ := mem_filter.mp hx
    obtain ⟨hx'',hxc⟩ := mem_filter.mp hx'
    obtain ⟨i,hi,he⟩ := origin_surj t M p r hp hr hM x hx'' hxr
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he ▸ hxc⟩,he⟩
end RainbowAmplification
