module
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperAccumulated
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperRemaining
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerPotential
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section
variable {Ω:Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

def visitBand (Y:Ω→ℕ→ℝ) (B:ℝ) (r j:ℕ) : Finset Ω :=
  intervalVisit (fun (t:ℕ) (ω:Ω)=>Y ω t) (B-r) 1 j

theorem band_geo_sum (M:ℕ) :
    (∑r∈range (M+1),Real.exp (-(r:ℝ))*(r+3:ℕ))≤3/(1-2/Real.exp 1) := by
  let ρ:=2/Real.exp 1
  have hr:0≤ρ:=by positivity
  have hr1:ρ<1:=(div_lt_one (Real.exp_pos _)).mpr Real.exp_one_gt_two
  have hpow (r:ℕ):r+1≤2^r:=by
    induction r with
    | zero=>norm_num
    | succ r ih=>rw [pow_succ];omega
  calc
    _ ≤ ∑r∈range (M+1),(3:ℝ)*ρ^r := by
      apply sum_le_sum
      intro r _
      have H:(r+1:ℕ)≤2^r:=hpow r
      have H':(r+3:ℕ)≤3*2^r:=by omega
      have H'':((r+3:ℕ):ℝ)≤3*(2:ℝ)^r:=by exact_mod_cast H'
      have he:ρ^r=(2:ℝ)^r*Real.exp (-(r:ℝ)):=by
        unfold ρ
        rw [div_pow,←Real.exp_nat_mul,mul_one,div_eq_mul_inv,Real.exp_neg]
      rw [he,←mul_assoc,mul_comm (Real.exp (-(r:ℝ))) _]
      exact mul_le_mul_of_nonneg_right H'' (Real.exp_nonneg _)
    _ = 3*(∑r∈range (M+1),ρ^r) := by rw [mul_sum]
    _ ≤ 3*(1/(1-ρ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa [visitEnvelope] using visitEnvelope_sum 0 M hr hr1
    _ = _ := by unfold ρ;ring

theorem weighted_band_bound (Y:Ω→ℕ→ℝ) (B:ℝ) (_hB:0≤B) (N:ℕ) (K:ℝ) (hK:0≤K)
    (hY:∀ω j,j<N→-(j:ℝ)≤Y ω j)
    (hVisits:∀r:ℕ,(∑j∈range N,eventProb (visitBand Y B r j))≤K) :
    (∑j∈range N,expect (fun ω=>aliveInd B Y ω j*Real.exp (Y ω j)*(B-Y ω j+2)))≤
      (3*K/(1-2/Real.exp 1))*Real.exp B := by
  let M:ℕ:=⌈B+(N:ℝ)⌉₊
  let c (r:ℕ):ℝ:=Real.exp (B-(r:ℝ))*(r+3:ℕ)
  have hc:∀r,0≤c r:=fun _=>by positivity
  have hpoint (j:ℕ) (hj:j<N) (ω:Ω):
      aliveInd B Y ω j*Real.exp (Y ω j)*(B-Y ω j+2)≤
        ∑r∈range (M+1),c r*ind (visitBand Y B r j) ω := by
    by_cases h:alive B Y ω j
    · have hR:0≤B-Y ω j:=sub_nonneg.mpr (h j le_rfl).le
      let r:ℕ:=⌊B-Y ω j⌋₊
      have hr0:(r:ℝ)≤B-Y ω j:=Nat.floor_le hR
      have hr1:B-Y ω j<(r:ℝ)+1:=Nat.lt_floor_add_one _
      have hrM:r≤M:=by
        have hceil:B+(N:ℝ)≤(M:ℝ):=Nat.le_ceil _
        have hn:(j:ℝ)≤N:=by exact_mod_cast hj.le
        exact_mod_cast (show (r:ℝ)≤M by linarith [hY ω j hj])
      have hmem:ω∈visitBand Y B r j:=by
        apply mem_filter.mpr
        exact ⟨mem_univ _,by dsimp only [visitBand,intervalVisit]; constructor <;> linarith⟩
      have H : aliveInd B Y ω j*Real.exp (Y ω j)*(B-Y ω j+2)≤c r := by
        simp only [aliveInd,h,ite_true,one_mul,c,Nat.cast_add,Nat.cast_ofNat]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith) (by linarith) (by positivity)
      apply H.trans
      have HR: c r*ind (visitBand Y B r j) ω=c r:=by simp [ind,hmem]
      rw [←HR]
      exact single_le_sum (fun i _=>mul_nonneg (hc i) (ind_nonneg (visitBand Y B i j) ω)) (mem_range.mpr (by omega))
    · simp only [aliveInd,h,ite_false,zero_mul]
      exact sum_nonneg (fun r _=>mul_nonneg (hc r) (ind_nonneg (visitBand Y B r j) ω))
  calc
    _ ≤ ∑j∈range N,expect (fun ω=>∑r∈range (M+1),c r*ind (visitBand Y B r j) ω) :=
      sum_le_sum (fun j hj=>expect_mono (hpoint j (mem_range.mp hj)))
    _ = ∑j∈range N,∑r∈range (M+1),c r*eventProb (visitBand Y B r j) := by
      apply sum_congr rfl
      intro j _
      rw [expect_finset_sum]
      apply sum_congr rfl
      intro r _
      rw [ErdosHall.expect_mul,expect_ind]
    _ = ∑r∈range (M+1),c r*(∑j∈range N,eventProb (visitBand Y B r j)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
    _ ≤ ∑r∈range (M+1),c r*K :=
      sum_le_sum (fun r _=>mul_le_mul_of_nonneg_left (hVisits r) (hc r))
    _ = K*Real.exp B*(∑r∈range (M+1),Real.exp (-(r:ℝ))*(r+3:ℕ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      unfold c
      rw [Real.exp_sub,div_eq_mul_inv,Real.exp_neg]
      ring
    _ ≤ K*Real.exp B*(3/(1-2/Real.exp 1)) :=
      mul_le_mul_of_nonneg_left (band_geo_sum M) (by positivity)
    _ = _ := by ring

#print axioms weighted_band_bound
end
end Occupancy

