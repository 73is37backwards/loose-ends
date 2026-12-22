module

public import problems.tenenbaum_occupancy_linear_lower.lean.TiltBits
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMeans
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMGF
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerCrossing

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def tiltAt {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) : Finset P :=
  univ.filter (fun i:P=>i.val∈lowerPrimes j ∧ tiltChosen ω i)
def tiltN {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) : ℕ := (tiltAt ω j).card
def tiltX {P:Finset ℕ} (ω:TiltBits P) (i:ℕ) : ℕ := tiltN ω i - tiltN ω (i-1)
def tiltY {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) : ℝ := Real.log 2*(tiltN ω j:ℝ)-(j:ℝ)
def tiltS {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) : ℝ := ∑ i∈tiltAt ω j,Real.log i.val
def tiltWindow (P:Finset ℕ) (j k:ℕ) : Finset P :=
  univ.filter (fun i:P=>i.val∈lowerPrimes k \ lowerPrimes j)

theorem tiltAt_mono {P:Finset ℕ} (ω:TiltBits P) : Monotone (tiltAt ω) := by
  intro j k hj i hi
  simp only [tiltAt,mem_filter,mem_univ,true_and] at hi ⊢
  exact ⟨lowerPrimes_mono hj hi.1,hi.2⟩

theorem tiltN_mono {P:Finset ℕ} (ω:TiltBits P) : Monotone (tiltN ω) :=
  fun _ _ h=>card_le_card (tiltAt_mono ω h)

theorem tiltWindow_count {P:Finset ℕ} (ω:TiltBits P) (j k:ℕ) (hjk:j≤k) :
    selectedCount (fun ω i=>decide (tiltChosen ω i)) ω (tiltWindow P j k) =
      tiltN ω k-tiltN ω j := by
  have he : (tiltWindow P j k).filter (tiltChosen ω) = tiltAt ω k \ tiltAt ω j := by
    ext i
    simp only [tiltWindow,tiltAt,mem_filter,mem_univ,true_and,mem_sdiff]
    constructor
    · rintro ⟨⟨hk,hn⟩,hs⟩
      exact ⟨⟨hk,hs⟩,fun h=>hn h.1⟩
    · rintro ⟨⟨hk,hs⟩,hn⟩
      exact ⟨⟨hk,fun hj=>hn ⟨hj,hs⟩⟩,hs⟩
  have he' : (tiltWindow P j k).filter (fun i=> decide (tiltChosen ω i)=true) =
      (tiltWindow P j k).filter (tiltChosen ω) := by
    ext i
    simp only [mem_filter,decide_eq_true_eq]
  unfold selectedCount tiltN
  rw [he',he,card_sdiff_of_subset (tiltAt_mono ω hjk)]

theorem tilt_history {P:Finset ℕ} (ω:TiltBits P) (j k:ℕ) :
    historyCount tiltX ω j k = tiltN ω (j+1+k)-tiltN ω j := by
  induction k with
  | zero =>
    simp [historyCount,tiltX]
  | succ k ih =>
    unfold historyCount at *
    rw [show j+1+(k+1)=j+1+k+1 by omega,sum_Icc_succ_top (show j+1≤j+1+k+1 by omega)]
    rw [ih]
    simp only [tiltX,Nat.add_sub_cancel]
    have H := tiltN_mono ω (show j≤j+1+k by omega)
    have H' := tiltN_mono ω (show j+1+k≤j+1+k+1 by omega)
    omega

theorem tilt_history_bound {P:Finset ℕ} (ω:TiltBits P) (j k:ℕ) :
    historyCount tiltX ω j k≤P.card := by
  rw [tilt_history]
  apply (Nat.sub_le ..).trans
  unfold tiltN
  simpa using card_le_univ (tiltAt ω (j+1+k))

theorem tiltY_history {P:Finset ℕ} (ω:TiltBits P) (j k:ℕ) :
    tiltY ω (j+1+k)=tiltY ω j+(Real.log 2)*historyCount tiltX ω j k-(k+1:ℕ) := by
  rw [tilt_history,Nat.cast_sub (tiltN_mono ω (show j≤j+1+k by omega))]
  unfold tiltY
  push_cast
  ring

theorem tiltY_step {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) (hj:0<j) :
    tiltY ω j=tiltY ω (j-1)+(Real.log 2)*tiltX ω j-1 := by
  unfold tiltY tiltX
  rw [Nat.cast_sub (tiltN_mono ω (Nat.sub_le ..)),Nat.cast_sub hj]
  norm_num
  ring

theorem tiltN_zero {P:Finset ℕ} (ω:TiltBits P) : tiltN ω 0≤1 := by
  apply card_le_one.mpr
  intro i hi l hl
  have H (a:P) (ha:a∈tiltAt ω 0) : a.val=2 := by
    simpa [tiltAt,lowerPrimes_zero] using (show a.val∈lowerPrimes 0 from (mem_filter.mp ha).2.1)
  exact Subtype.ext ((H i hi).trans (H l hl).symm)

theorem tiltY_zero {P:Finset ℕ} (ω:TiltBits P) : tiltY ω 0≤Real.log 2 := by
  unfold tiltY
  simp only [Nat.cast_zero,sub_zero]
  have H : (tiltN ω 0:ℝ)≤1 := by exact_mod_cast tiltN_zero ω
  simpa using mul_le_mul_of_nonneg_left H (Real.log_nonneg (by norm_num))

theorem tiltS_zero {P:Finset ℕ} (ω:TiltBits P) : tiltS ω 0≤1 := by
  unfold tiltS
  calc
    _ ≤ ∑ i∈tiltAt ω 0,(1:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hh := (mem_logPrimes.mp ((mem_filter.mp hi).2.1)).2
      simpa using hh
    _ ≤ 1 := by
      simpa [tiltN] using (show ((tiltAt ω 0).card:ℝ)≤1 from by exact_mod_cast tiltN_zero ω)

theorem tiltS_step {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) :
    tiltS ω (j+1)≤tiltS ω j + Real.exp ((j+1:ℕ):ℝ)*tiltX ω (j+1) := by
  unfold tiltS
  rw [←sum_sdiff (tiltAt_mono ω (Nat.le_succ j))]
  rw [add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ i∈tiltAt ω (j+1) \ tiltAt ω j, Real.exp ((j+1:ℕ):ℝ) := by
      apply sum_le_sum
      intro i hi
      exact (mem_logPrimes.mp ((mem_filter.mp (mem_sdiff.mp hi).1).2.1)).2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (tiltAt_mono ω (Nat.le_succ j))]
      simp [tiltX,tiltN,mul_comm]

theorem tiltS_bound {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) :
    tiltS ω j≤1+(∑ i∈Icc 1 j,Real.exp (i:ℝ)*tiltX ω i) := by
  induction j with
  | zero => simpa using tiltS_zero ω
  | succ j ih =>
    rw [sum_Icc_succ_top (show 1≤j+1 by omega)]
    linarith [tiltS_step ω j]

theorem tiltWindow_mean {j k T:ℕ} (hk:k≤T) :
    (∑ i∈tiltWindow (lowerPrimes T) j k,2/((i.val:ℝ)+1)) = lowerMean j k := by
  unfold tiltWindow lowerMean
  have hp : lowerPrimes k \ lowerPrimes j ⊆ lowerPrimes T :=
    sdiff_subset.trans (lowerPrimes_mono hk)
  have H : ((univ.filter (fun i:↑(lowerPrimes T)=>i.val∈lowerPrimes k \ lowerPrimes j)).image Subtype.val) =
      lowerPrimes k \ lowerPrimes j := by
    ext p
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hi
      exact ⟨⟨p,hp hi⟩,hi,rfl⟩
  conv_rhs => rw [←H,sum_image Subtype.val_injective.injOn]

#print axioms tiltY_history
#print axioms tiltS_bound
#print axioms tiltWindow_mean
end
end Occupancy

