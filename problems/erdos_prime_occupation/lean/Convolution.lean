module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace ErdosPrimeTargets
open Finset PowerSeries
open scoped BigOperators
noncomputable section

def centralWeight (n:ℕ) : ℝ := (Nat.centralBinom n:ℝ)/(4:ℝ)^n
def gapWeight (d:ℕ) : ℝ := if d=0 then 0 else centralWeight (d-1)
def centralSeries : ℝ⟦X⟧ := PowerSeries.mk centralWeight
def gapSeries : ℝ⟦X⟧ := PowerSeries.mk gapWeight

theorem centralWeight_nonneg (n:ℕ) : 0≤centralWeight n := by unfold centralWeight;positivity
theorem centralWeight_pos (n:ℕ) : 0<centralWeight n := by
  unfold centralWeight
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)
theorem centralWeight_recurrence (n:ℕ) :
    ((n:ℝ)+1)*centralWeight (n+1)=((n:ℝ)+1/2)*centralWeight n := by
  have H := Nat.succ_mul_centralBinom_succ n
  have H' : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ)=
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by exact_mod_cast H
  unfold centralWeight
  rw [pow_succ]
  calc
    _ = (((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ))/((4:ℝ)^n*4) := by ring
    _ = _ := by rw [H']; ring

theorem multichoose_recurrence (r:ℝ) (n:ℕ) :
    ((n:ℝ)+1)*Ring.multichoose r (n+1)=(r+(n:ℝ))*Ring.multichoose r n := by
  have H := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (n+1)
  rw [ascPochhammer_succ_right] at H
  simp only [Polynomial.smeval_mul,Polynomial.smeval_add,Polynomial.smeval_X,
    ← Polynomial.C_eq_natCast,Polynomial.smeval_C,nsmul_eq_mul] at H
  rw [←Ring.factorial_nsmul_multichoose_eq_ascPochhammer] at H
  simp only [nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_id,pow_one,pow_zero,mul_one] at H
  have hf : (Nat.factorial n:ℝ)≠0 := by positivity
  apply mul_left_cancel₀ hf
  calc
    _ = (((n:ℝ)+1)*(Nat.factorial n:ℝ))*Ring.multichoose r (n+1) := by ring
    _ = _ := by rw [H]; ring

theorem centralWeight_multichoose (n:ℕ) : centralWeight n=Ring.multichoose (1/2:ℝ) n := by
  induction n with
  | zero => simp [centralWeight,Nat.centralBinom_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n:ℝ)+1≠0 by positivity)
    rw [centralWeight_recurrence,multichoose_recurrence,ih]
    ring

theorem centralSeries_eq_binomial :
    centralSeries=PowerSeries.rescale (-1:ℝ) (PowerSeries.binomialSeries ℝ (-(1/2:ℝ))) := by
  ext n
  rw [centralSeries,coeff_mk,coeff_rescale,binomialSeries_coeff,centralWeight_multichoose,Ring.choose_neg']
  rw [smul_eq_mul,mul_one,Units.smul_def,zsmul_eq_mul,Int.cast_negOnePow_natCast]
  rw [←mul_assoc,←mul_pow]
  norm_num

theorem centralSeries_square : centralSeries^2=(PowerSeries.mk 1:ℝ⟦X⟧) := by
  rw [centralSeries_eq_binomial,←map_pow,pow_two,←binomialSeries_add]
  rw [show -(1/2:ℝ)+ -(1/2:ℝ)= -1 by norm_num]
  ext n
  rw [coeff_rescale,binomialSeries_coeff,coeff_mk,Ring.choose_neg',Ring.multichoose_one]
  rw [smul_eq_mul,mul_one,Units.smul_def,zsmul_eq_mul,Int.cast_negOnePow_natCast]
  rw [←mul_assoc,←mul_pow]
  norm_num

theorem gapSeries_eq : gapSeries=PowerSeries.X*centralSeries := by
  ext n
  cases n with
  | zero => simp [gapSeries,gapWeight]
  | succ n =>
    rw [←pow_one (PowerSeries.X:ℝ⟦X⟧),PowerSeries.coeff_X_pow_mul]
    simp [gapSeries,gapWeight,centralSeries]

def gapTuples (r N:ℕ) : Finset (Fin r→ℕ) :=
  ((range (N+1)).biUnion (Finset.Nat.antidiagonalTuple r)).filter (fun d=>∀i,0<d i)
theorem mem_gapTuples {r N:ℕ} {d:Fin r→ℕ} :
    d∈gapTuples r N↔(∀i,0<d i) ∧ (∑i,d i)≤N := by
  simp only [gapTuples,mem_filter,mem_biUnion,mem_range,Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨⟨n,hn,he⟩,hp⟩
    exact ⟨hp,he ▸ Nat.lt_succ_iff.mp hn⟩
  · rintro ⟨hp,hs⟩
    exact ⟨⟨∑i,d i,Nat.lt_succ_of_le hs,rfl⟩,hp⟩

theorem coefficient_tuple (r n:ℕ) (f:ℝ⟦X⟧) :
    PowerSeries.coeff n (f^r)=
      ∑ d∈Finset.Nat.antidiagonalTuple r n,∏ i,PowerSeries.coeff (d i) f := by
  have H:(f^r)=(∏ _i:Fin r,f) := by simp
  rw [H,PowerSeries.coeff_prod]
  let e : (Fin r→₀ℕ)≃(Fin r→ℕ) := Finsupp.equivFunOnFinite
  have hmap : (finsuppAntidiag (univ:Finset (Fin r)) n).map e.toEmbedding=
      Finset.Nat.antidiagonalTuple r n := by
    ext d
    rw [mem_map,Finset.Nat.mem_antidiagonalTuple]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (mem_finsuppAntidiag.mp ha).1
    · intro hd
      refine ⟨e.symm d,mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩,e.apply_symm_apply d⟩
      simpa [e,Finsupp.coe_equivFunOnFinite_symm] using hd
  rw [←hmap,sum_map]
  rfl

theorem gapWeight_zero : gapWeight 0=0 := by simp [gapWeight]
theorem gapWeight_succ (n:ℕ) : gapWeight (n+1)=centralWeight n := by simp [gapWeight]

theorem cumulative_gap_coefficient (r N:ℕ) :
    PowerSeries.coeff N ((PowerSeries.mk 1:ℝ⟦X⟧)*gapSeries^r)=
      ∑ d∈gapTuples r N,∏i,gapWeight (d i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_mk,Pi.one_apply,one_mul]
  rw [←Finset.sum_range_reflect]
  simp_rw [coefficient_tuple,gapSeries,coeff_mk]
  unfold gapTuples
  rw [sum_filter]
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro n hn
    have he : N-(N.succ-1-n)=n := by have:=mem_range.mp hn;omega
    rw [he]
    apply sum_congr rfl
    intro d hd
    by_cases h:∀i,0<d i
    · simp [h]
    · have hzero : ∃i,d i=0 := by push Not at h; exact ⟨h.choose,by omega⟩
      obtain ⟨i,hi⟩:=hzero
      have H : (∏j,gapWeight (d j))=0 := prod_eq_zero (mem_univ i) (by rw [hi,gapWeight_zero])
      simp [H,h]
  · intro a _ b _ hab
    change Disjoint (Finset.Nat.antidiagonalTuple r a) (Finset.Nat.antidiagonalTuple r b)
    rw [disjoint_left]
    intro d ha hb
    exact hab ((Finset.Nat.mem_antidiagonalTuple.mp ha).symm.trans (Finset.Nat.mem_antidiagonalTuple.mp hb))

theorem even_gap_exact (m N:ℕ) (h:2*m≤N) :
    (∑ d∈gapTuples (2*m) N,∏i,gapWeight (d i))=(Nat.choose (N-m) m:ℝ) := by
  rw [←cumulative_gap_coefficient,gapSeries_eq,mul_pow,show centralSeries^(2*m)=(centralSeries^2)^m by rw [pow_mul],centralSeries_square]
  rw [mul_left_comm,←pow_succ']
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [h,ite_true]
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add,coeff_mk,show m+(N-2*m)=N-m by omega]

#print axioms centralSeries_square
#print axioms coefficient_tuple
#print axioms even_gap_exact
end
end ErdosPrimeTargets

