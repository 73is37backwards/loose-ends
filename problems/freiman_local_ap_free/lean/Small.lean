module

public import problems.freiman_local_ap_free.lean.Compression
public import problems.freiman_local_ap_free.lean.Potential

@[expose] public section

namespace FreimanLocal
open Finset

theorem gapValid_mono {s t:ℕ} (hst:s≤t) {g:ℕ→ℕ} (hg:GapValid t g) :
    GapValid s g := ⟨hg.1,fun i j k hij hjk hs=>hg.2 i j k hij hjk (hs.trans_le hst)⟩

theorem adjacent_diff {s:ℕ} (hs:3≤s) {g:ℕ→ℕ} (hg:GapValid s g) (i:ℕ) :
    g i≠g (i+1) := by
  have H := hg.2 i (i+1) (i+2) (by omega) (by omega) (by omega)
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    show i+1-i=1 by omega,show i+2-(i+1)=1 by omega] at H
  simpa using H

theorem two_gap_prefix {s:ℕ} (hs:3≤s) {g:ℕ→ℕ} (hg:GapValid s g) (n:ℕ) :
    3*n ≤ ∑i∈range (2*n),g i := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have H:=adjacent_diff hs hg (2*n)
    have H1:=hg.1 (2*n)
    have H2:=hg.1 (2*n+1)
    omega

theorem fourValid_of_gapValid {s:ℕ} (hs:5≤s) {g:ℕ→ℕ} (hg:GapValid s g) (i:ℕ) :
    FourValid (g i) (g (i+1)) (g (i+2)) (g (i+3)) := by
  unfold FourValid
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have H := hg.2 (i) (i+1) (i+2) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+1)-(i)=1 by omega,show (i+2)-(i+1)=1 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i) (i+1) (i+3) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+1)-(i)=1 by omega,show (i+3)-(i+1)=2 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i) (i+1) (i+4) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+1)-(i)=1 by omega,show (i+4)-(i+1)=3 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i) (i+2) (i+3) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+2)-(i)=2 by omega,show (i+3)-(i+2)=1 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i) (i+2) (i+4) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+2)-(i)=2 by omega,show (i+4)-(i+2)=2 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i) (i+3) (i+4) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+3)-(i)=3 by omega,show (i+4)-(i+3)=1 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i+1) (i+2) (i+3) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+2)-(i+1)=1 by omega,show (i+3)-(i+2)=1 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i+1) (i+2) (i+4) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+2)-(i+1)=1 by omega,show (i+4)-(i+2)=2 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i+1) (i+3) (i+4) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+3)-(i+1)=2 by omega,show (i+4)-(i+3)=1 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H
  · have H := hg.2 (i+2) (i+3) (i+4) (by omega) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
      show (i+3)-(i+2)=1 by omega,show (i+4)-(i+3)=1 by omega] at H
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero] at H
    exact H

def windowPot (g:ℕ→ℕ) (i:ℕ) : ℤ := pot (g i) (g (i+1)) (g (i+2))
def windowCost (g:ℕ→ℕ) (i:ℕ) : ℤ :=
  (g i:ℤ)+g (i+1)+g (i+2)+g (i+3)

theorem window_bound {s:ℕ} (hs:5≤s) {g:ℕ→ℕ} (hg:GapValid s g) (i:ℕ) :
    (9:ℤ)+windowPot g (i+1)-windowPot g i ≤ windowCost g i := by
  unfold windowPot windowCost
  have H := potential_certificate (g i) (g (i+1)) (g (i+2)) (g (i+3))
    (hg.1 i) (hg.1 (i+1)) (hg.1 (i+2)) (hg.1 (i+3)) (fourValid_of_gapValid hs hg i)
  simpa [Nat.add_assoc] using H

theorem window_telescope {s:ℕ} (hs:5≤s) {g:ℕ→ℕ} (hg:GapValid s g) (n:ℕ) :
    9*(n:ℤ)+windowPot g n-windowPot g 0 ≤ ∑i∈range n,windowCost g i := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ]
    have H:=window_bound hs hg n
    push_cast
    omega

theorem shifted_sum_le (g:ℕ→ℕ) (n t:ℕ) (ht:t≤3) :
    (∑i∈range n,(g (i+t):ℤ)) ≤ ∑i∈range (n+3),(g i:ℤ) := by
  have H : (∑i∈range n,(g (i+t):ℤ)) = ∑i∈Ico t (t+n),(g i:ℤ) := by
    rw [Finset.sum_Ico_eq_sum_range,show t+n-t=n by omega]
    simp only [Nat.add_comm]
  rw [H]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i _ _
    positivity

theorem four_gap_prefix {s:ℕ} (hs:5≤s) {g:ℕ→ℕ} (hg:GapValid s g) (n:ℕ) :
    9*n ≤ 4*(∑i∈range (n+3),g i)+2 := by
  have H:=window_telescope hs hg n
  have H0:=pot_bounds (g 0) (g 1) (g 2)
  have Hn:=pot_bounds (g n) (g (n+1)) (g (n+2))
  have L0:=shifted_sum_le g n 0 (by omega)
  have L1:=shifted_sum_le g n 1 (by omega)
  have L2:=shifted_sum_le g n 2 (by omega)
  have L3:=shifted_sum_le g n 3 (by omega)
  unfold windowPot windowCost at H
  simp only [Nat.add_zero] at L0
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at H
  norm_num at H0 H
  have HH : (9:ℤ)*n ≤ 4*(∑i∈range (n+3),(g i:ℤ))+2 := by omega
  exact_mod_cast HH

def gaps34 (i:ℕ) : ℕ := if i%2=0 then 1 else 2
def gaps58 (i:ℕ) : ℕ := match i%4 with
  | 0=>1
  | 1=>2
  | 2=>1
  | _=>5

theorem periodic_gap_valid {s p:ℕ} {g:ℕ→ℕ}
    (hp:0<p) (hpos:∀ i,0<g i)
    (hper:∀i r,g (i+r)=g (i%p+r))
    (hcheck:∀ i j k, i<p → 0<j → j<k → k<s →
      (∑ r∈range j,g (i+r))≠(∑ r∈range (k-j),g (i+j+r))) :
    GapValid s g := by
  refine ⟨hpos,?_⟩
  intro i j k hij hjk hs
  have H:=hcheck (i%p) (j-i) (k-i) (Nat.mod_lt _ hp) (by omega) (by omega) hs
  rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
  have hL : (∑ r∈range (j-i),g (i+r))=(∑ r∈range (j-i),g (i%p+r)) :=
    Finset.sum_congr rfl fun r _=>hper i r
  have hR : (∑ r∈range (k-j),g (j+r))=(∑ r∈range (k-i-(j-i)),g (i%p+(j-i)+r)) := by
    rw [show k-i-(j-i)=k-j by omega]
    apply Finset.sum_congr rfl
    intro r _
    rw [show j+r=i+(j-i+r) by omega,hper i (j-i+r)]
    congr 1
    omega
  rwa [hL,hR]

private theorem check34 :
    ∀ i:Fin 2,∀ j k:Fin 4,0<j.val → j.val<k.val →
      (∑r∈range j.val,gaps34 (i.val+r)) ≠
      (∑r∈range (k.val-j.val),gaps34 (i.val+j.val+r)) := by decide

private theorem check58 :
    ∀ i:Fin 4,∀ j k:Fin 8,0<j.val → j.val<k.val →
      (∑r∈range j.val,gaps58 (i.val+r)) ≠
      (∑r∈range (k.val-j.val),gaps58 (i.val+j.val+r)) := by decide

theorem gaps34_valid : GapValid 4 gaps34 := by
  apply periodic_gap_valid (p:=2) (by decide)
  · intro i; unfold gaps34; split_ifs <;> omega
  · intro i r
    unfold gaps34
    rw [Nat.mod_add_mod]
  · intro i j k hi hj hjk hk
    exact check34 ⟨i,hi⟩ ⟨j,by omega⟩ ⟨k,hk⟩ hj hjk

theorem gaps58_valid : GapValid 8 gaps58 := by
  apply periodic_gap_valid (p:=4) (by decide)
  · intro i; unfold gaps58; split <;> omega
  · intro i r
    unfold gaps58
    rw [Nat.mod_add_mod]
  · intro i j k hi hj hjk hk
    exact check58 ⟨i,hi⟩ ⟨j,by omega⟩ ⟨k,hk⟩ hj hjk

theorem gaps34_periodic (i:ℕ) : gaps34 (i+2)=gaps34 i := by
  unfold gaps34
  rw [Nat.add_mod]
  simp

theorem gaps58_periodic (i:ℕ) : gaps58 (i+4)=gaps58 i := by
  unfold gaps58
  rw [Nat.add_mod]
  simp

theorem gaps34_sum : (∑i∈range 2,gaps34 i)=3 := by decide
theorem gaps58_sum : (∑i∈range 4,gaps58 i)=9 := by decide

#print axioms two_gap_prefix
#print axioms four_gap_prefix
#print axioms gaps34_valid
#print axioms gaps58_valid
#print axioms gaps34_periodic
#print axioms gaps58_periodic
end FreimanLocal

