module
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperStop
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section
variable {Ω:Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

omit [DecidableEq Ω] [Nonempty Ω] in
theorem expect_finset_sum {ι:Type*} (I:Finset ι) (f:ι→Ω→ℝ) :
    expect (fun ω=>∑ i∈I,f i ω)=∑ i∈I,expect (f i) := by
  unfold ErdosHall.expect
  rw [←sum_div,sum_comm]

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem energy_path_sum (E:Ω→ℕ→ℝ) (h0:∀ω,E ω 0=1) (ω:Ω) (j:ℕ) :
    E ω j=1+∑i∈range j,energyIncrement E ω i := by
  unfold energyIncrement
  rw [telescoping_range (E ω) j,h0 ω]
  ring

omit [DecidableEq Ω] [Nonempty Ω] in
theorem accumulated_energy_identity (B:ℝ) (Y E:Ω→ℕ→ℝ) (N:ℕ) (h0:∀ω,E ω 0=1) :
    (∑j∈range N,expect (fun ω=>aliveInd B Y ω j*E ω j))=
      (∑j∈range N,expect (fun ω=>aliveInd B Y ω j))+
      ∑i∈range N,∑j∈Ico (i+1) N,expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω j) := by
  have he (j:ℕ) (hj:j∈range N):
      expect (fun ω=>aliveInd B Y ω j*E ω j)=
      expect (fun ω=>aliveInd B Y ω j)+
        ∑ i∈range N,(if i<j then expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω j) else 0) := by
    have hfun:(fun ω=>aliveInd B Y ω j*E ω j)=
        fun ω=>aliveInd B Y ω j+∑ i∈range j,energyIncrement E ω i*aliveInd B Y ω j := by
      funext ω
      rw [energy_path_sum E h0 ω j,mul_add,mul_one,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _=>mul_comm _ _
    rw [hfun,ErdosHall.expect_add,expect_finset_sum,←sum_filter]
    congr 1
    congr 1
    ext i
    simp only [mem_range,mem_filter]
    have hj':=mem_range.mp hj
    omega
  calc
    _ = ∑j∈range N,(expect (fun ω=>aliveInd B Y ω j)+
        ∑i∈range N,(if i<j then expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω j) else 0)) :=
      sum_congr rfl he
    _ = (∑j∈range N,expect (fun ω=>aliveInd B Y ω j))+
      ∑i∈range N,∑j∈range N,(if i<j then expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω j) else 0) := by
      rw [sum_add_distrib,sum_comm (s:=range N) (t:=range N)]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro i _
      rw [←sum_filter]
      congr 1
      ext j
      simp only [mem_range,mem_filter,mem_Ico]
      omega

omit [DecidableEq Ω] in
/-- Integrated conditional drift and weighted visit controls bound the total
energy before a first crossing, uniformly in the finite horizon. -/
theorem accumulated_energy_le (B:ℝ) (Y E:Ω→ℕ→ℝ) (N:ℕ) (K C D:ℝ)
    (hK:0≤K) (hC:0≤C)
    (h0:∀ω,E ω 0=1)
    (hmono:∀ω i,E ω i≤E ω (i+1))
    (hY:∀ω i,Y ω i-1≤Y ω (i+1))
    (hRemain:∀i<N,(∑j∈Ico (i+1) N,expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω j))≤
      K*expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω (i+1)*(B-Y ω (i+1)+1)))
    (hQstep:∀i<N,expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω i*(B-Y ω i+2))≤
      C*expect (fun ω=>aliveInd B Y ω i*Real.exp (Y ω i)*(B-Y ω i+2)))
    (hCount:(∑j∈range N,expect (fun ω=>aliveInd B Y ω j))≤K*(B+1))
    (hBand:(∑i∈range N,expect (fun ω=>aliveInd B Y ω i*Real.exp (Y ω i)*(B-Y ω i+2)))≤D*Real.exp B) :
    (∑j∈range N,expect (fun ω=>aliveInd B Y ω j*E ω j))≤
      K*(B+1)+K*C*D*Real.exp B := by
  rw [accumulated_energy_identity B Y E N h0]
  apply add_le_add hCount
  calc
    _ ≤ ∑i∈range N,K*expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω (i+1)*(B-Y ω (i+1)+1)) :=
      sum_le_sum (fun i hi=>hRemain i (mem_range.mp hi))
    _ ≤ ∑i∈range N,K*expect (fun ω=>energyIncrement E ω i*aliveInd B Y ω i*(B-Y ω i+2)) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ hK
      apply expect_mono
      intro ω
      have hΔ:0≤energyIncrement E ω i:=sub_nonneg.mpr (hmono ω i)
      by_cases h:alive B Y ω (i+1)
      · have hi':=alive_mono (Nat.le_succ i) h
        simp only [aliveInd,h,hi',ite_true,mul_one]
        exact mul_le_mul_of_nonneg_left (by linarith [hY ω i]) hΔ
      · simp only [aliveInd,h,ite_false,mul_zero,zero_mul]
        by_cases hi':alive B Y ω i
        · simp only [hi',ite_true,mul_one]
          exact mul_nonneg hΔ (by linarith [hi' i le_rfl])
        · simp [hi']
    _ ≤ ∑i∈range N,K*(C*expect (fun ω=>aliveInd B Y ω i*Real.exp (Y ω i)*(B-Y ω i+2))) :=
      sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hQstep i (mem_range.mp hi)) hK)
    _ = K*C*(∑i∈range N,expect (fun ω=>aliveInd B Y ω i*Real.exp (Y ω i)*(B-Y ω i+2))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ K*C*(D*Real.exp B) := mul_le_mul_of_nonneg_left hBand (mul_nonneg hK hC)
    _ = _ := by ring

#print axioms accumulated_energy_identity
#print axioms accumulated_energy_le
end
end Occupancy

