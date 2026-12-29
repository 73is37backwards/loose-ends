module

public import problems.lew_compound_laplacian.lean.WavePath
public import problems.lew_compound_laplacian.lean.SectorBudget
public import problems.lew_compound_laplacian.lean.FermionPinBridge
public import problems.lew_compound_laplacian.lean.WaveUpper
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace LewEnergy

open Lew.Pinning Lew.Fermion
open scoped BigOperators

noncomputable section

/-- Ordered edges; halves below compensate for the two directions of each simple edge. -/
def allEdges {ι : Type*} [Fintype ι] (A : ι → ι → Prop) [DecidableRel A] : Finset (ι×ι) :=
  (Finset.univ.product Finset.univ).filter (fun ij => A ij.1 ij.2)

theorem sum_masked {ι σ : Type*} [Fintype ι] [DecidableEq ι] (U : Finset ι)
    (A : ι → ι → Prop) [DecidableRel A] (E : ι → ι → σ → ℝ) (s : σ) :
    (∑ e ∈ allEdges A, masked e.1 e.2 (E e.1 e.2) s U) =
      ∑ i ∈ U, ∑ j ∈ U, if A i j then E i j s else 0 := by
  classical
  simp only [allEdges,Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product,masked]
  let F := fun i j ↦ if A i j then (if i ∈ U ∧ j ∈ U then E i j s else 0) else 0
  change (∑ i, ∑ j, F i j) = _
  calc
    _ = ∑ i ∈ U, ∑ j, F i j :=
      (Finset.sum_subset (Finset.subset_univ U) (fun i _ hi ↦ by simp [F,hi])).symm
    _ = ∑ i ∈ U, ∑ j ∈ U, F i j := Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_subset (Finset.subset_univ U) (fun j _ hj ↦ by simp [F,hj])).symm
    _ = _ := Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by simp [F,hi,hj]

def halfK {n h} (e : Fin n×Fin n) (x y : SectorCfg n h) : ℝ := edgeK e.1 e.2 x y / 2

theorem halfK_energy {n h} (e : Fin n×Fin n) (f : SectorCfg n h → ℝ) :
    Wave.energy (halfK e) f = (Wave.energy (edgeK e.1 e.2) f)/2 := by
  have hnum : Wave.num (halfK e) f = (Wave.num (edgeK e.1 e.2) f)/2 := by
    simp only [Wave.num, halfK, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [Wave.energy,hnum]; ring

/-- A genuine finite-sector graph estimate: there are no variance, probability, CAR,
positivity or pathwise-energy premises on the input. The graph is any loopless symmetric
relation and the amplitude is any real function in degree `h`, including the zero one. -/
theorem sector_upper {n h : ℕ} (hn : 2 ≤ n) (hh : h < n) (A : Fin n → Fin n → Prop)
    [DecidableRel A] (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i)
    (f : SectorCfg n h → ℝ) :
    (∑ e ∈ allEdges A, Wave.energy (halfK e) f) ≤ 25*((n-h : ℕ):ℝ)^(4/3 : ℝ) := by
  classical
  let k : ℝ := ((n-h : ℕ):ℝ)
  have hk : 1 ≤ k := by change (1:ℝ) ≤ ((n-h : ℕ):ℝ); exact_mod_cast (show 1 ≤ n-h by omega)
  have hab (e : Fin n × Fin n) (he : e ∈ allEdges A) : e.1 ≠ e.2 := by
    have H := (Finset.mem_filter.mp he).2
    exact fun h ↦ hirr e.2 (h ▸ H)
  have hM (e : Fin n × Fin n) (_ : e ∈ allEdges A) (j : Fin n) (hi : j ≠ e.1) (hj : j ≠ e.2)
      (x y : SectorCfg n h) (hd : observe x j ≠ observe y j) : halfK e x y=0 := by
    simp [halfK,edgeK_off e.1 e.2 j hi hj x y hd]
  have he (g : SectorCfg n h → ℝ) (U : Finset (Fin n)) :
      (∑ e ∈ allEdges A, masked e.1 e.2 (Wave.energy (halfK e)) g U) =
      (∑ i ∈ U, ∑ j ∈ U, if A i j then (2*zLaw g i j-(Wave.law observe).q g i j) else 0)/2 := by
    rw [sum_masked U A (fun i j ↦ Wave.energy (halfK (i,j))) g]
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases H : A i j
    · have hne : i ≠ j := fun hij ↦ hirr j (hij ▸ H)
      simp [H, halfK_energy,edgeK_energy hne]
    · simp [H]
  have hp (c : ℝ) (hc : 1 ≤ c) (_ : c^3=k) (g : SectorCfg n h → ℝ) (U : Finset (Fin n)) :
      (1/(4*c))*(∑ e ∈ allEdges A, masked e.1 e.2 (Wave.energy (halfK e)) g U)
        ≤ k+D (Wave.law observe) g U+8*(1/(4*c))^3*k^2 := by
    have hc' : 0 < c := by linarith
    have ht : 0 < 1/(4*c) := by positivity
    have hT : 1/(4*c) ≤ 1/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    have hz (i j : Fin n) : zLaw g i j=zLaw g j i := by unfold zLaw density; rw [dotF_comm (op false i _)]
    have H := wave_path observe g U A (1/(4*c)) k (zLaw g) hirr hsym hz ht hT (by linarith)
      (fun a _ ↦ sector_electron_budget a.1 a.2 U) (fun i _ ↦ wave_car g U i)
    rw [he]
    linarith only [H]
  have H := LewSharpOrder.wave_upper_from_scaled observe n hn f Finset.univ (by simp) k hk
    (fun x ↦ sector_electron_budget x.1 x.2 Finset.univ) (allEdges A) Prod.fst Prod.snd halfK hab hM hp
  simpa only [masked, Finset.mem_univ, and_self, ite_true] using H

end
end LewEnergy

#print axioms LewEnergy.sum_masked
#print axioms LewEnergy.halfK_energy
#print axioms LewEnergy.sector_upper
