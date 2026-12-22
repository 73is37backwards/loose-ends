module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def logPrimes (s:ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp s⌋₊+1)).filter Nat.Prime

def primeRecipLog (s:ℝ) : ℝ := ∑ p∈logPrimes s, 1/(p:ℝ)

def MertensRecipQuant : Prop :=
  ∃ C K:ℝ, 0≤K ∧ ∀ s≥Real.log 2, |primeRecipLog s-Real.log s-C|≤K/s^2

theorem mem_logPrimes {s:ℝ} {p:ℕ} :
    p∈logPrimes s ↔ p.Prime ∧ Real.log p≤s := by
  constructor
  · intro hm
    obtain ⟨hr,hp⟩:=Finset.mem_filter.mp hm
    have H: p≤⌊Real.exp s⌋₊:=by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact ⟨hp,(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).2
      ((Nat.le_floor_iff (Real.exp_pos _).le).1 H)⟩
  · rintro ⟨hp,hp'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_floor_iff (Real.exp_pos _).le).2 ((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).1 hp'))),hp⟩

theorem logPrimes_mono : Monotone logPrimes := by
  intro u v huv p hp
  obtain ⟨hprime,hlog⟩:=mem_logPrimes.mp hp
  exact mem_logPrimes.mpr ⟨hprime,hlog.trans huv⟩

/-- Exact reciprocal sum over a log-prime interval. Lower end open, upper
end closed, thus no discarded endpoint terms. -/
theorem primeRecipLog_sub (u v:ℝ) (huv:u≤v) :
    primeRecipLog v-primeRecipLog u =
      ∑ p∈(logPrimes v).filter (fun p:ℕ=>u<Real.log p),1/(p:ℝ) := by
  have H : logPrimes v = logPrimes u ∪ (logPrimes v).filter (fun p:ℕ=>u<Real.log p) := by
    ext p
    simp only [Finset.mem_union,Finset.mem_filter,mem_logPrimes]
    constructor
    · rintro ⟨hp,hv⟩
      rcases le_or_gt (Real.log p) u with hu|hu
      · exact Or.inl ⟨hp,hu⟩
      · exact Or.inr ⟨⟨hp,hv⟩,hu⟩
    · rintro (⟨hp,hu⟩|⟨⟨hp,hv⟩,_⟩)
      · exact ⟨hp,hu.trans huv⟩
      · exact ⟨hp,hv⟩
  have hd : Disjoint (logPrimes u) ((logPrimes v).filter (fun p:ℕ=>u<Real.log p)) := by
    apply Finset.disjoint_left.mpr
    intro p hu hv
    exact (not_lt_of_ge (mem_logPrimes.mp hu).2) (Finset.mem_filter.mp hv).2
  unfold primeRecipLog
  conv_lhs => rw [H]
  rw [Finset.sum_union hd]
  ring

def tailPrimes (H:ℕ) (s:ℝ) : Finset ℕ := (logPrimes s).filter (fun p=>H<p)

theorem tailPrimes_mono (H:ℕ) : Monotone (tailPrimes H) := by
  intro u v huv p hp
  exact Finset.mem_filter.mpr ⟨logPrimes_mono huv (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

theorem mem_tailPrimes {H:ℕ} {s:ℝ} {p:ℕ} :
    p∈tailPrimes H s ↔ p.Prime ∧ H<p ∧ Real.log p≤s := by
  simp only [tailPrimes,Finset.mem_filter,mem_logPrimes]
  tauto

#print axioms primeRecipLog_sub
end
end Occupancy

