module
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerBlocks
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerPotential
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerLikelihood
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section

def tiltPrefix (P:Finset ℕ) (j:ℕ) : Finset P :=
  univ.filter (fun i:P=>i.val∈lowerPrimes j)

theorem tiltPrefix_mono (P:Finset ℕ) : Monotone (tiltPrefix P) := by
  intro j k hjk i hi
  exact mem_filter.mpr ⟨mem_univ _,lowerPrimes_mono hjk (mem_filter.mp hi).2⟩

theorem tiltN_prefixMask {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) :
    tiltN ω j=(prefixTilt (tiltPrefix P j) ω).card := by
  unfold tiltN prefixTilt tiltPrefix tiltAt
  rw [filter_filter]

theorem tiltN_depends {P:Finset ℕ} (x y:TiltBits P) {j l:ℕ} (hl:l≤j)
    (h:∀ i∈tiltPrefix P j,x i=y i) : tiltN x l=tiltN y l := by
  rw [tiltN_prefixMask,tiltN_prefixMask]
  congr 1
  ext i
  simp only [prefixTilt,mem_filter]
  by_cases hi:i∈tiltPrefix P l
  · have H:=h i (tiltPrefix_mono P hl hi)
    simp [hi,tiltChosen,H]
  · simp [hi]

theorem tiltY_depends {P:Finset ℕ} (x y:TiltBits P) {j l:ℕ} (hl:l≤j)
    (h:∀ i∈tiltPrefix P j,x i=y i) : tiltY x l=tiltY y l := by
  unfold tiltY
  rw [tiltN_depends x y hl h]

theorem tiltWindow_outside {P:Finset ℕ} {j k:ℕ} {i:P} (hi:i∈tiltWindow P j k) :
    i∉tiltPrefix P j := by
  have H: i.val∈lowerPrimes k\lowerPrimes j := (mem_filter.mp hi).2
  exact fun h=>(mem_sdiff.mp H).2 ((mem_filter.mp h).2)

theorem tiltWindow_count_depends {P:Finset ℕ} (x y:TiltBits P) {j k:ℕ}
    (hjk:j≤k) (h:∀ i∉tiltPrefix P j,x i=y i) :
    tiltN x k-tiltN x j=tiltN y k-tiltN y j := by
  rw [←tiltWindow_count x j k hjk,←tiltWindow_count y j k hjk]
  unfold selectedCount
  congr 1
  ext i
  simp only [mem_filter]
  by_cases hi:i∈tiltWindow P j k
  · have H:=h i (tiltWindow_outside hi)
    simp [hi,tiltChosen,H]
  · simp [hi]

theorem tiltY_increment_depends {P:Finset ℕ} (x y:TiltBits P) (j n:ℕ)
    (h:∀ i∉tiltPrefix P j,x i=y i) :
    tiltY x (j+n)-tiltY x j=tiltY y (j+n)-tiltY y j := by
  have hx:tiltN x j≤tiltN x (j+n):=by
    rw [tiltN_prefixMask,tiltN_prefixMask]
    exact card_le_card (filter_subset_filter _ (tiltPrefix_mono P (by omega:j≤j+n)))
  have hy:tiltN y j≤tiltN y (j+n):=by
    rw [tiltN_prefixMask,tiltN_prefixMask]
    exact card_le_card (filter_subset_filter _ (tiltPrefix_mono P (by omega:j≤j+n)))
  have H:=tiltWindow_count_depends x y (show j≤j+n by omega) h
  have HR:((tiltN x (j+n):ℝ)-tiltN x j)=((tiltN y (j+n):ℝ)-tiltN y j) := by
    rw [←Nat.cast_sub hx,←Nat.cast_sub hy,H]
  unfold tiltY
  nlinarith [congrArg (fun r:ℝ=>Real.log 2*r) HR]

theorem tiltFirstVisit_independent (P:Finset ℕ) (B R:ℝ) (t n:ℕ) :
    eventProb (firstVisit (intervalVisit (fun (j:ℕ) (ω:TiltBits P)=>tiltY ω j) B R) t ∩
      incrementEvent (fun (j:ℕ) (ω:TiltBits P)=>tiltY ω j) R t n) =
    eventProb (firstVisit (intervalVisit (fun (j:ℕ) (ω:TiltBits P)=>tiltY ω j) B R) t) *
      eventProb (incrementEvent (fun (j:ℕ) (ω:TiltBits P)=>tiltY ω j) R t n) := by
  apply tilt_cylinder_independent P (tiltPrefix P t)
  · intro x y h
    have H (l:ℕ) (hl:l≤t) : tiltY x l=tiltY y l := tiltY_depends x y hl h
    have he (l:ℕ) (hl:l≤t) : x∈intervalVisit (fun (j:ℕ) (ω:TiltBits P)=>tiltY ω j) B R l ↔
      y∈intervalVisit (fun (j:ℕ) (ω:TiltBits P)=>tiltY ω j) B R l := by
      simp only [intervalVisit,mem_filter,mem_univ,true_and,H l hl]
    simp only [firstVisit,mem_filter,he t le_rfl]
    constructor
    · rintro ⟨ht,hprior⟩
      exact ⟨ht,fun l hl hly=>hprior l hl ((he l hl.le).mpr hly)⟩
    · rintro ⟨ht,hprior⟩
      exact ⟨ht,fun l hl hlx=>hprior l hl ((he l hl.le).mp hlx)⟩
  · intro x y h
    simp only [incrementEvent,mem_filter,mem_univ,true_and,tiltY_increment_depends x y t n h]

def tiltHistoryEvent (P:Finset ℕ) (j k r:ℕ) (A:ℝ) : Finset (TiltBits P) :=
  univ.filter (fun ω=>A<tiltX ω (j+1) ∧ historyCount tiltX ω j k=r)

theorem tiltBand_history_independent (P:Finset ℕ) (B a A:ℝ) (j k r:ℕ) :
    eventProb (band (tiltY (P:=P)) B a r j ∩ tiltHistoryEvent P j k r A)=
    eventProb (band (tiltY (P:=P)) B a r j)*eventProb (tiltHistoryEvent P j k r A) := by
  apply tilt_cylinder_independent P (tiltPrefix P j)
  · intro x y h
    simp only [band,mem_filter,mem_univ,true_and,tiltY_depends x y le_rfl h]
  · intro x y h
    have hx:tiltX x (j+1)=tiltX y (j+1):=by
      unfold tiltX
      simp only [Nat.add_sub_cancel]
      exact tiltWindow_count_depends x y (by omega:j≤j+1) h
    have hh:historyCount tiltX x j k=historyCount tiltX y j k:=by
      rw [tilt_history,tilt_history]
      exact tiltWindow_count_depends x y (by omega:j≤j+1+k) h
    simp only [tiltHistoryEvent,mem_filter,mem_univ,true_and,hx,hh]

#print axioms tiltFirstVisit_independent
#print axioms tiltBand_history_independent
end
end Occupancy

