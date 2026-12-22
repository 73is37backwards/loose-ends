module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.EnergyParameters
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Chernoff
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeBits

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory
namespace Occupancy
noncomputable section
open ErdosHall

def primeB {P : Finset ℕ} (ω : PrimeBits P) (i:P) : Bool := decide (chosen ω i)
def primeQ (P : Finset ℕ) (i:P) : ℝ := 1/(i.val:ℝ)
def primeEll (P : Finset ℕ) (i:P) : ℝ := Real.log i.val

theorem prime_productLaw (P : Finset ℕ) (hp:∀ i : P, 0 < i.val) :
    ProductLaw (primeB (P:=P)) (primeQ P) := by
  intro f
  simpa [primeB,primeQ] using expect_chosen_product P hp f

theorem prime_sqChar (P : Finset ℕ) (ω : PrimeBits P) (θ : ℝ) :
    sqChar primeB (primeEll P) ω θ=(ratioChar P ω θ)^2 := by
  rw [sqChar,ratioChar,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:chosen ω i <;> simp [hi,primeB,primeEll,sqLocal,primeWeight]

theorem sqChar_even {Ω ι : Type*} [Fintype ι] (B : Ω→ι→Bool) (ell : ι→ℝ)
    (ω:Ω) (θ:ℝ) : sqChar B ell ω (-θ)=sqChar B ell ω θ := by
  unfold sqChar
  apply prod_congr rfl
  intro i _
  simp [sqLocal,neg_mul,Real.cos_neg]

theorem prime_full_energy (P : Finset ℕ) (ω : PrimeBits P) (T : ℝ) :
    (∫ θ in -T..T,(ratioChar P ω θ)^2)=2*halfEnergy primeB (primeEll P) ω T := by
  simp_rw [←prime_sqChar]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((sqChar_continuous primeB (primeEll P) ω).intervalIntegrable (-T) 0)
    ((sqChar_continuous primeB (primeEll P) ω).intervalIntegrable 0 T)]
  have he : (∫ θ in -T..0,sqChar primeB (primeEll P) ω θ)
      = ∫ θ in 0..T,sqChar primeB (primeEll P) ω θ := by
    have H := intervalIntegral.integral_comp_neg (f:=sqChar primeB (primeEll P) ω) (a:=0) (b:=T)
    simpa [sqChar_even] using H.symm
  rw [he,halfEnergy]
  ring

def selectedLog {P : Finset ℕ} (ω : PrimeBits P) : ℝ :=
  ∑ i∈selectedIndices ω,Real.log i.val

theorem expect_chosen_ind (P:Finset ℕ) (hp:∀ i : P, 0 < i.val) (i:P) :
    ErdosHall.expect (fun ω:PrimeBits P=>if chosen ω i then (1:ℝ) else 0)=1/(i.val:ℝ) := by
  classical
  let : ∀j:P,Nonempty (Fin j.val) := fun j=>⟨⟨0,hp j⟩⟩
  let f (j:P) : ℝ := if j=i then 2 else 1
  have H := expect_chosen_product P hp f
  have he : (fun ω:PrimeBits P=>∏ j,if chosen ω j then f j else 1) =
      fun ω=>1+(if chosen ω i then (1:ℝ) else 0) := by
    funext ω
    rw [Finset.prod_eq_single i]
    · by_cases hi:chosen ω i <;> norm_num [hi,f]
    · intro j _ hj
      simp [f,hj]
    · simp
  rw [he,ErdosHall.expect_add,ErdosHall.expect_const] at H
  have hf : (∏ j:P, (1+1/(j.val:ℝ)*(f j-1))) = 1+1/(i.val:ℝ) := by
    rw [Finset.prod_eq_single i]
    · norm_num [f]
    · intro j _ hj
      simp [f,hj]
    · simp
  rw [hf] at H
  linarith

theorem selectedLog_expect (P:Finset ℕ) (hp:∀ i : P, 0 < i.val) :
    ErdosHall.expect (fun ω:PrimeBits P=>selectedLog ω)=∑ i:P,Real.log i.val/(i.val:ℝ) := by
  have he : (fun ω:PrimeBits P=>selectedLog ω) =
      fun ω=>∑ i,Real.log i.val*(if chosen ω i then (1:ℝ) else 0) := by
    funext ω
    rw [selectedLog,selectedIndices,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h:chosen ω i <;> simp [h]
  rw [he,ErdosHall.expect_sum]
  apply sum_congr rfl
  intro i _
  rw [ErdosHall.expect_mul,expect_chosen_ind P hp i]
  ring

theorem selectedLog_nonneg (P:Finset ℕ) (hp:∀ i : P, 0 < i.val) (ω:PrimeBits P) :
    0≤selectedLog ω := by
  unfold selectedLog
  exact sum_nonneg (fun i _=>Real.log_nonneg (by exact_mod_cast hp i))

theorem log_bad_probability (P:Finset ℕ) (hp:∀ i : P, 0 < i.val)
    (t M ε w : ℝ) (ht:0<t) (_hε:0<ε) (hw:0<w)
    (hwM:2*M≤ε*w)
    (hM:∑ i:P,Real.log i.val/(i.val:ℝ)≤M*t) :
    eventProb (Finset.univ.filter (fun ω:PrimeBits P=>w*t<selectedLog ω))≤ε/2 := by
  let : ∀i:P,Nonempty (Fin i.val) := fun i=>⟨⟨0,hp i⟩⟩
  let F : Finset (PrimeBits P) := Finset.univ.filter (fun ω=>w*t<selectedLog ω)
  have H := expect_markov F selectedLog (w*t) (selectedLog_nonneg P hp)
    (mul_nonneg hw.le ht.le) (fun ω hω=>(Finset.mem_filter.mp hω).2.le)
  rw [selectedLog_expect P hp] at H
  have h := H.trans hM
  apply le_of_mul_le_mul_left _ (mul_pos hw ht)
  calc
    _ ≤ M*t := h
    _ ≤ w*t*(ε/2) := by nlinarith [mul_le_mul_of_nonneg_right hwM ht.le]

/-- A high-probability energy bound and a high-probability support bound
give the large-measure, bounded-support good event used by fresh blocks. -/
theorem good_past_from_energy (P : Finset ℕ) (hp:∀ i : P, 0 < i.val)
    (length : PrimeBits P→ℝ) (T t b D w ε : ℝ)
    (ht:0<t) (hD:0<D) (hb:0<b) (_hε:0<ε)
    (hlen:∀ω,0≤length ω)
    (hkernel:∀ω,b*D≤length ω*halfEnergy primeB (primeEll P) ω T)
    (henergy:eventProb (Finset.univ.filter (fun ω:PrimeBits P=>D/t<halfEnergy primeB (primeEll P) ω T))≤ε/2)
    (hlog:eventProb (Finset.univ.filter (fun ω:PrimeBits P=>w*t<selectedLog ω))≤ε/2) :
    1-ε≤eventProb (Finset.univ.filter (fun ω:PrimeBits P=>b*t≤length ω ∧ selectedLog ω≤w*t)) := by
  classical
  let : ∀i:P,Nonempty (Fin i.val) := fun i=>⟨⟨0,hp i⟩⟩
  let E := Finset.univ.filter (fun ω:PrimeBits P=>D/t<halfEnergy primeB (primeEll P) ω T)
  let F := Finset.univ.filter (fun ω:PrimeBits P=>w*t<selectedLog ω)
  let G := Finset.univ.filter (fun ω:PrimeBits P=>b*t≤length ω ∧ selectedLog ω≤w*t)
  have hsub : Finset.univ\G⊆E∪F := by
    intro ω hω
    have hng := (Finset.mem_sdiff.mp hω).2
    simp only [G,Finset.mem_filter,Finset.mem_univ,true_and,not_and_or,not_le] at hng
    rcases hng with hL|hLog
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
      by_contra! hE
      have hh := hkernel ω
      have hm := mul_le_mul_of_nonneg_left hE (hlen ω)
      have hd : length ω*(D/t)<(b*t)*(D/t) :=
        mul_lt_mul_of_pos_right hL (div_pos hD ht)
      have he : (b*t)*(D/t)=b*D := by field_simp
      linarith
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLog⟩))
  have hEF : eventProb E + eventProb F ≤ ε := by
    change eventProb (Finset.univ.filter (fun ω:PrimeBits P=>D/t<halfEnergy primeB (primeEll P) ω T)) +
      eventProb (Finset.univ.filter (fun ω:PrimeBits P=>w*t<selectedLog ω)) ≤ ε
    linarith
  have hbad : eventProb (Finset.univ \ G)≤ε :=
    (eventProb_mono hsub).trans ((eventProb_union_le E F).trans hEF)
  rw [eventProb_compl] at hbad
  change 1-ε≤eventProb G
  linarith

#print axioms prime_productLaw
#print axioms prime_full_energy
#print axioms selectedLog_expect
#print axioms good_past_from_energy

end
end Occupancy

