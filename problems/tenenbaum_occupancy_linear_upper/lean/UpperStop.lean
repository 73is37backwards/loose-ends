module
public import problems.erdos_hall_separable_density.lean.Blocks
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section

def alive {Ω:Type*} (B:ℝ) (Y:Ω→ℕ→ℝ) (ω:Ω) (j:ℕ) : Prop :=
  ∀ i≤j, Y ω i<B

def aliveInd {Ω:Type*} (B:ℝ) (Y:Ω→ℕ→ℝ) (ω:Ω) (j:ℕ) : ℝ :=
  if alive B Y ω j then 1 else 0

def energyIncrement {Ω:Type*} (E:Ω→ℕ→ℝ) (ω:Ω) (i:ℕ) : ℝ :=
  E ω (i+1)-E ω i

theorem alive_mono {Ω:Type*} {B:ℝ} {Y:Ω→ℕ→ℝ} {ω:Ω} {i j:ℕ} (hij:i≤j)
    (h:alive B Y ω j) : alive B Y ω i := fun k hk=>h k (hk.trans hij)

def stopIndex {Ω:Type*} (B:ℝ) (Y:Ω→ℕ→ℝ) (ω:Ω) (N:ℕ) : ℕ :=
  Nat.find (show ∃j,j=N ∨ B≤Y ω j from ⟨N,Or.inl rfl⟩)

theorem stopIndex_le {Ω:Type*} (B:ℝ) (Y:Ω→ℕ→ℝ) (ω:Ω) (N:ℕ) :
    stopIndex B Y ω N≤N := Nat.find_min' _ (Or.inl rfl)

theorem stopIndex_spec {Ω:Type*} (B:ℝ) (Y:Ω→ℕ→ℝ) (ω:Ω) (N:ℕ) :
    stopIndex B Y ω N=N ∨ B≤Y ω (stopIndex B Y ω N) := by
  unfold stopIndex
  exact Nat.find_spec (show ∃j,j=N ∨ B≤Y ω j from ⟨N,Or.inl rfl⟩)

theorem alive_iff_lt_stopIndex {Ω:Type*} {B:ℝ} {Y:Ω→ℕ→ℝ} {ω:Ω} {j N:ℕ} (hj:j<N) :
    alive B Y ω j ↔ j<stopIndex B Y ω N := by
  constructor
  · intro h
    by_contra! hle
    rcases stopIndex_spec B Y ω N with h'|h'
    · omega
    · exact (not_le_of_gt (h _ hle)) h'
  · intro h i hi
    have H:=Nat.find_min (show ∃j,j=N ∨ B≤Y ω j from ⟨N,Or.inl rfl⟩) (hi.trans_lt h)
    exact lt_of_not_ge (fun hh=>H (Or.inr hh))

theorem stopIndex_no_hit {Ω:Type*} {B:ℝ} {Y:Ω→ℕ→ℝ} {ω:Ω} {N:ℕ}
    (h:alive B Y ω N) : stopIndex B Y ω N=N := by
  rcases stopIndex_spec B Y ω N with H|H
  · exact H
  · exact False.elim ((not_le_of_gt (h _ (stopIndex_le B Y ω N))) H)

theorem telescoping_range (f:ℕ→ℝ) (n:ℕ) :
    ∑ i∈range n,(f (i+1)-f i)=f n-f 0 := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [sum_range_succ,ih];ring

theorem stopped_square_identity {Ω:Type*} (B:ℝ) (Y E:Ω→ℕ→ℝ) (ω:Ω) (N:ℕ) :
    (E ω (stopIndex B Y ω N))^2=(E ω 0)^2+
      ∑i∈range N,aliveInd B Y ω i*((E ω (i+1))^2-(E ω i)^2) := by
  let J:=stopIndex B Y ω N
  have hJ:J≤N:=stopIndex_le B Y ω N
  have he:∑i∈range N,aliveInd B Y ω i*((E ω (i+1))^2-(E ω i)^2)=
      ∑i∈range J,((E ω (i+1))^2-(E ω i)^2) := by
    calc
      _ = ∑i∈range J,aliveInd B Y ω i*((E ω (i+1))^2-(E ω i)^2) := by
        symm
        apply sum_subset (range_mono hJ)
        intro i hi hin
        have hnot:¬alive B Y ω i:=fun h=>hin (mem_range.mpr ((alive_iff_lt_stopIndex (mem_range.mp hi)).mp h))
        simp [aliveInd,hnot]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have hai:alive B Y ω i:=(alive_iff_lt_stopIndex ((mem_range.mp hi).trans_le hJ)).mpr (mem_range.mp hi)
        simp [aliveInd,hai]
  rw [he,telescoping_range (fun i=>(E ω i)^2) J]
  ring

variable {Ω Ω' : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype Ω'] [DecidableEq Ω'] [Nonempty Ω']

omit [DecidableEq Ω] [DecidableEq Ω'] [Nonempty Ω'] in
/-- Stopped second moment, using only already-integrated predictable bounds
for each transition. The final increment before a hit is retained. -/
theorem stopped_second_moment_bound (B:ℝ) (Y E:Ω→ℕ→ℝ) (Y' E':Ω'→ℕ→ℝ)
    (N:ℕ) (C:ℝ) (h0:∀ω,E ω 0=1)
    (hstep:∀ i<N,expect (fun ω=>aliveInd B Y ω i*((E ω (i+1))^2-(E ω i)^2))≤
      C*expect (fun ω'=>aliveInd B Y' ω' i*E' ω' i)) :
    expect (fun ω=>(E ω (stopIndex B Y ω N))^2)≤
      1+C*(∑i∈range N,expect (fun ω'=>aliveInd B Y' ω' i*E' ω' i)) := by
  have he: (fun ω=>(E ω (stopIndex B Y ω N))^2) =
      fun ω=>(1:ℝ)+∑ i∈range N,aliveInd B Y ω i*((E ω (i+1))^2-(E ω i)^2) := by
    funext ω
    rw [stopped_square_identity,h0 ω]
    ring
  rw [he,ErdosHall.expect_add,ErdosHall.expect_const]
  apply add_le_add (le_refl _)
  unfold ErdosHall.expect
  rw [sum_comm, sum_div, mul_sum]
  exact sum_le_sum (fun i hi=>hstep i (mem_range.mp hi))

#print axioms stopped_square_identity
#print axioms stopped_second_moment_bound
end
end Occupancy

