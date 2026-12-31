module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

/-- The sums of `k` distinct integers in `[0,n)` cover at least `n` consecutive
integers for `0 < k < n`. This explicit construction gives every charge mod n. -/
theorem exists_charge_set (n k : ℕ) [NeZero n] (hk : 0 < k) (hkn : k < n)
    (target : ZMod n) : ∃ Z : Finset (ZMod n), Z.card = k ∧ ∑ z ∈ Z, z = target := by
  let B : ℕ := ∑ i ∈ range k, i
  let t : ℕ := (target - (B : ZMod n)).val
  let q := t / k
  let r := t % k
  have ht : t < n := ZMod.val_lt _
  have hr : r < k := Nat.mod_lt _ hk
  have hqr : k*q+r=t := by simpa [q,r,add_comm] using Nat.mod_add_div t k
  have hcap : n-1 ≤ k*(n-k) := by
    have h : n-k = (n-k-1)+1 := by omega
    calc
      n-1 = k+(n-k-1) := by omega
      _ ≤ k+k*(n-k-1) := by
        have hh := Nat.mul_le_mul_right (n-k-1) (show 1 ≤ k by omega)
        simp only [one_mul] at hh
        omega
      _ = k*((n-k-1)+1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]
      _ = k*(n-k) := congrArg (fun z : ℕ => k*z) h.symm
  have htc : t ≤ k*(n-k) := by omega
  have hq : q ≤ n-k := by
    by_contra! h
    have hh := Nat.mul_le_mul_left k (show n-k+1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hq' : 0 < r → q < n-k := by
    intro hp
    by_contra! h
    have hqe : q=n-k := by omega
    rw [hqe] at hqr
    omega
  let f : ℕ → ℕ := fun i => i + q + if k-r ≤ i then 1 else 0
  have hmono : StrictMono f := by
    intro i j hij
    dsimp [f]
    split <;> split <;> omega
  have hfb : ∀ i ∈ range k, f i < n := by
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [f]
    split
    · have hp : 0 < r := by omega
      have := hq' hp
      omega
    · omega
  let Z := (range k).image (fun i => (f i : ZMod n))
  have hinj : Set.InjOn (fun i => (f i : ZMod n)) (range k) := by
    intro i hi j hj hij
    have hh := congrArg ZMod.val hij
    change (↑(f i) : ZMod n).val = (↑(f j) : ZMod n).val at hh
    rw [ZMod.val_natCast_of_lt (hfb i hi), ZMod.val_natCast_of_lt (hfb j hj)] at hh
    exact hmono.injective hh
  have hcard : Z.card=k := by
    dsimp [Z]
    rw [card_image_of_injOn hinj, card_range]
  have hfilter : (range k).filter (fun i => k-r ≤ i) = Ico (k-r) k := by
    ext i; simp [and_comm]
  have hinsum : (∑ i ∈ range k, if k-r ≤ i then (1:ℕ) else 0) = r := by
    rw [← sum_filter, hfilter]
    simp
    omega
  have hsum : ∑ i ∈ range k, f i = B+t := by
    change (∑ i ∈ range k, ((i+q)+(if k-r ≤ i then 1 else 0)))=B+t
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hinsum]
    have hqsum : (∑ _i ∈ range k, q)=k*q := by simp
    rw [hqsum]
    change B+k*q+r=B+t
    omega
  refine ⟨Z,hcard,?_⟩
  dsimp only [Z]
  rw [sum_image hinj, ← Nat.cast_sum, hsum, Nat.cast_add]
  have hcast : ((t:ℕ):ZMod n)=target-(B:ZMod n) := ZMod.natCast_zmod_val _
  rw [hcast]
  abel

end DenseCyclicSums
