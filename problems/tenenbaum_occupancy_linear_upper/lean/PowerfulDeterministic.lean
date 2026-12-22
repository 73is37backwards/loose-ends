module
public import problems.tenenbaum_occupancy_linear_upper.lean.PowerfulGlobal
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators Topology
namespace Occupancy
noncomputable section

def baselineExp (n:ℕ) : ℕ := if 0<n then 1 else 0
def residualExp (m:PowerMark) : ℕ := if 2 ≤ m.1 then 0 else if 0<m.2.1 ∧ m.2.2=true then 1 else 0

theorem residual_le_baseline (m:PowerMark) : residualExp m ≤ baselineExp m.2.1 := by
  unfold residualExp baselineExp
  split_ifs <;> omega
theorem residual_le_marked (m:PowerMark) : residualExp m ≤ markedExponent m := by
  unfold residualExp markedExponent
  split_ifs <;> omega
theorem marked_tau_split (m:PowerMark) :
    markedExponent m+1=(powerfulExp m.1+1)*(residualExp m+1) := by
  unfold markedExponent powerfulExp residualExp
  split_ifs <;> simp

theorem smoothModel_pos_aux (P:Finset ℕ) (hp:∀ i : ↥P,i.val.Prime) (v:P→ℕ) :
    0<smoothModel (fun i:P=>i.val) v := by
  unfold smoothModel
  exact prod_pos (fun i _=>pow_pos (hp i).pos _)

theorem power_model_mono (P:Finset ℕ) (hp:∀ i : ↥P,i.val.Prime)
    (v w:P→ℕ) (h:∀ i,v i≤w i) :
    occupancy (smoothModel (fun i:P=>i.val) w) ≤ occupancy (smoothModel (fun i:P=>i.val) v) := by
  classical
  let a:ℕ→ℕ := fun p=>if pp:p∈P then v ⟨p,pp⟩ else 0
  let b:ℕ→ℕ := fun p=>if pp:p∈P then w ⟨p,pp⟩ else 0
  have H := product_occupancy_anti P (fun p pp=>hp ⟨p,pp⟩) a b
    (fun p pp=>by simp [a,b,pp,h]) 1 (by decide) (fun _ _=>Nat.coprime_one_left _)
  simp only [one_mul] at H
  have ha : smoothModel (fun i:P=>i.val) v=∏ p∈P,p^a p := by
    unfold smoothModel
    rw [←Finset.prod_coe_sort P (fun p=>p^a p)]
    apply prod_congr rfl
    intro i _; simp [a,i.property]
  have hb : smoothModel (fun i:P=>i.val) w=∏ p∈P,p^b p := by
    unfold smoothModel
    rw [←Finset.prod_coe_sort P (fun p=>p^b p)]
    apply prod_congr rfl
    intro i _; simp [b,i.property]
  rw [ha,hb]
  exact H

theorem cover_dvd_mono {m n:ℕ} (hn:0<n) (hd:m∣n) :
    length 1 (divisorCenters m)≤length 1 (divisorCenters n) := by
  unfold length
  apply measureReal_mono _ (cover_finite _ _)
  intro x hx
  obtain ⟨a,ha,hax,hx⟩:=cover_mem.mp hx
  obtain ⟨d,hd',rfl⟩:=mem_image.mp ha
  have H := Nat.divisors_subset_of_dvd hn.ne' hd hd'
  exact cover_mem.mpr ⟨_,mem_image.mpr ⟨d,H,rfl⟩,hax,hx⟩

theorem smoothModel_dvd_aux (P:Finset ℕ) (v w:P→ℕ) (h:∀ i,v i≤w i) :
    smoothModel (fun i:P=>i.val) v ∣ smoothModel (fun i:P=>i.val) w := by
  unfold smoothModel
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>Nat.pow_dvd_pow _ (h i))

theorem baseline_le_powerOccupancy (P:Finset ℕ) (hp:∀ i : ↥P,i.val.Prime) (ω:P→PowerMark) :
    occupancy (smoothModel (fun i:P=>i.val) (fun i=>baselineExp (ω i).2.1)) ≤
      occupancy (smoothModel (fun i:P=>i.val) (fun i=>markedExponent (ω i))) *
        (∏ i:↥P,powerTau (ω i).1) := by
  classical
  let B:=smoothModel (fun i:P=>i.val) (fun i=>baselineExp (ω i).2.1)
  let R:=smoothModel (fun i:P=>i.val) (fun i=>residualExp (ω i))
  let N:=smoothModel (fun i:P=>i.val) (fun i=>markedExponent (ω i))
  let T:=∏ i:↥P,powerTau (ω i).1
  have hB : occupancy B≤occupancy R :=
    power_model_mono P hp _ _ (fun i=>residual_le_baseline (ω i))
  have hD : R∣N := smoothModel_dvd_aux P _ _ (fun i=>residual_le_marked (ω i))
  have hN := smoothModel_pos_aux P hp (fun i=>markedExponent (ω i))
  have hR := smoothModel_pos_aux P hp (fun i=>residualExp (ω i))
  have hcount : (N.divisors.card:ℝ)=T*(R.divisors.card:ℝ) := by
    dsimp [N,R,T]
    rw [tau_model _ hp Subtype.val_injective,tau_model _ hp Subtype.val_injective]
    push_cast
    simp only [Finset.univ_eq_attach]
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold powerTau
    exact_mod_cast marked_tau_split (ω i)
  have hRcard : 0<(R.divisors.card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd R,hR.ne'⟩⟩)
  have hT : 0<T := prod_pos (fun i _=>by unfold powerTau; positivity)
  have H := cover_dvd_mono hN hD
  change occupancy B≤occupancy N*T
  apply hB.trans
  unfold occupancy
  rw [hcount]
  rw [div_mul_eq_mul_div, mul_comm T, mul_div_mul_right _ _ hT.ne']
  exact div_le_div_of_nonneg_right H hRcard.le

#print axioms baseline_le_powerOccupancy


end
end Occupancy

