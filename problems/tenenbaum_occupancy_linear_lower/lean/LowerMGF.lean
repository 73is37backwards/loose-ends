module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Chernoff

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators
noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype ι] [DecidableEq ι]

def selectedCount (B:Ω→ι→Bool) (ω:Ω) (I:Finset ι) : ℕ :=
  (I.filter fun i=>B ω i=true).card

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] in
theorem selectedCount_mono (B:Ω→ι→Bool) (ω:Ω) {I J:Finset ι} (h:I⊆J) :
    selectedCount B ω I≤selectedCount B ω J :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem selectedCount_sum (B:Ω→ι→Bool) (ω:Ω) (I:Finset ι) :
    (selectedCount B ω I:ℝ)=∑ i:ι,if i∈I ∧ B ω i=true then 1 else 0 := by
  unfold selectedCount
  rw [←sum_filter]
  have H : univ.filter (fun i=>i∈I ∧ B ω i=true)=I.filter (fun i=>B ω i=true) := by
    ext i
    simp
  rw [H]
  simp

omit [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
/-- Exponential moment bound for weighted independent Bernoulli sums. -/
theorem weighted_mgf (B:Ω→ι→Bool) (q w:ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀i,0≤q i) (hq1:∀i,q i≤1) :
    expect (fun ω=>Real.exp (∑i,if B ω i then w i else 0)) ≤
      Real.exp (∑i,q i*(Real.exp (w i)-1)) := by
  let f (i:ι) := Real.exp (w i)
  have he : (fun ω=>Real.exp (∑i,if B ω i then w i else 0)) =
      fun ω=>∏ i,if B ω i then f i else 1 := by
    funext ω
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro i _
    by_cases h:B ω i=true <;> simp [h,f]
  rw [he,hprod f,Real.exp_sum]
  apply prod_le_prod₀
  · intro i _
    have hf := Real.exp_nonneg (w i)
    unfold f
    nlinarith [mul_nonneg (hq0 i) hf,hq1 i]
  · intro i _
    simpa [add_comm] using Real.add_one_le_exp (q i*(f i-1))

theorem mgf_joint_tail (B:Ω→ι→Bool) (q:ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀i,0≤q i) (hq1:∀i,q i≤1)
    (I J:Finset ι) (hIJ:I⊆J) (A:ℝ) (r:ℕ) :
    eventProb (univ.filter fun ω=>A<(selectedCount B ω I:ℝ) ∧ selectedCount B ω J=r)
      ≤ Real.exp ((Real.exp 2-1)*(∑i∈J,q i)-A-(r:ℝ)) := by
  let w (i:ι) : ℝ := (if i∈I then 1 else 0)+(if i∈J then 1 else 0)
  let F:=univ.filter (fun ω=>A<(selectedCount B ω I:ℝ) ∧ selectedCount B ω J=r)
  have hsum (ω:Ω) : (∑ i,if B ω i then w i else 0) =
      (selectedCount B ω I:ℝ)+(selectedCount B ω J:ℝ) := by
    rw [selectedCount_sum,selectedCount_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h:B ω i=true <;> simp [h,w]
  have hmark := expect_markov F (fun ω=>Real.exp (∑i,if B ω i then w i else 0))
    (Real.exp (A+(r:ℝ))) (fun _=>Real.exp_nonneg _) (Real.exp_nonneg _)
      (fun ω hw=>by
        rw [hsum]
        obtain ⟨ha,hr⟩:=(mem_filter.mp hw).2
        rw [hr]
        exact Real.exp_le_exp.mpr (by linarith))
  have HH := weighted_mgf B q w hprod hq0 hq1
  have hm : (∑ i,q i*(Real.exp (w i)-1))≤(Real.exp 2-1)*(∑i∈J,q i) := by
    rw [mul_sum]
    have he : (∑ i∈J,(Real.exp 2-1)*q i) = ∑ i:ι,if i∈J then (Real.exp 2-1)*q i else 0 := by
      rw [←sum_filter]
      simp
    rw [he]
    apply sum_le_sum
    intro i _
    by_cases hj:i∈J
    · simp [hj,w]
      by_cases hi:i∈I <;> simp [hi]
      · ring_nf; rfl
      · have hx : Real.exp 1≤Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hx 1) (hq0 i)]
    · have hnot : i∉I := fun hi=>hj (hIJ hi)
      simp [hj,hnot,w]
  change eventProb F ≤ _
  apply (le_of_mul_le_mul_left ?_ (Real.exp_pos (A+(r:ℝ))))
  rw [←Real.exp_add]
  have he : (A+(r:ℝ))+((Real.exp 2-1)*(∑i∈J,q i)-A-(r:ℝ))=(Real.exp 2-1)*(∑i∈J,q i) := by ring
  rw [he]
  exact hmark.trans (HH.trans (Real.exp_le_exp.mpr hm))

theorem selected_lower_tail (B:Ω→ι→Bool) (q:ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀i,0≤q i) (hq1:∀i,q i≤1)
    (J:Finset ι) (δ:ℝ) (hδ:0<δ) (hδ1:δ<1) :
    eventProb (univ.filter fun ω=>(selectedCount B ω J:ℝ)≤(1-δ)*(∑i∈J,q i)) ≤
      Real.exp (-(δ^2)*(∑i∈J,q i)/2) := by
  let ell (i:ι) : ℝ := if i∈J then 1 else 0
  have hJ : univ.filter (fun i=>0<ell i)=J := by
    ext i
    by_cases h:i∈J <;> simp [ell,h]
  have hb (ω:Ω) : topCount B ell ω 0=selectedCount B ω J := by
    unfold topCount selectedCount
    congr 1
    ext i
    by_cases h:i∈J <;> simp [ell,h]
  have he : meanAbove q ell 0=∑i∈J,q i := by
    unfold meanAbove
    rw [hJ]
  have H := chernoff_of_product B q ell hprod hq0 hq1 0 δ hδ hδ1
  simpa only [he,hb] using H

#print axioms weighted_mgf
#print axioms mgf_joint_tail
#print axioms selected_lower_tail
end
end Occupancy

