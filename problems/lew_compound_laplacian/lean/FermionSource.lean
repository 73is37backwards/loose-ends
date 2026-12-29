module
public import problems.lew_compound_laplacian.lean.FermionPinBridge
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

def holeSector {n k} (f : SectorCfg n k → ℝ) (x : SectorCfg n (n-k)) :=
  star (liftSector f) x.val

theorem lift_sector_mem {n k} (f : SectorCfg n k → ℝ) : sector k (liftSector f) := by
  intro x hx; simp [liftSector,hx]

theorem lift_holeSector {n k} (f : SectorCfg n k → ℝ) :
    liftSector (holeSector f) = star (liftSector f) := by
  funext x
  by_cases hx : weight x=n-k
  · simp [liftSector,hx,holeSector]
  · have H := star_sector _ (lift_sector_mem f) x hx
    simp [liftSector,hx,H]

theorem mass_holeSector {n k} (f : SectorCfg n k → ℝ) :
    (Pinning.Wave.wgt (holeSector f)).mass = (Pinning.Wave.wgt f).mass := by
  rw [wave_mass,wave_mass,lift_holeSector,dotF_star]

/-- Lew, Lemma 4.1 before the |E|I shift: each edge touching x contributes one
diagonal unit; an allowed exchange contributes minus its occupied-between sign. -/
def particleK {n k} (i j : Fin n) (x y : SectorCfg n k) : ℝ :=
  (if x.val i || x.val j then 1 else 0) * kronecker x.val y.val -
    hopCoeff i j x.val * kronecker (flip j (flip i x.val)) y.val -
    hopCoeff j i x.val * kronecker (flip i (flip j x.val)) y.val

theorem particleK_apply {n k} (i j : Fin n) (f : SectorCfg n k → ℝ) (x : SectorCfg n k) :
    (∑ y, particleK i j x y * f y) = sourceEdge i j (liftSector f) x.val + f x := by
  simp only [particleK,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    ← Finset.mul_sum,kronecker_apply,lift_mem,sourceEdge,entryHop_coeff]
  cases hi : x.val i <;> cases hj : x.val j <;> simp [occ,hi,hj] ; ring

theorem particleK_num {n k} (i j : Fin n) (f : SectorCfg n k → ℝ) :
    Pinning.Wave.num (particleK i j) f =
      dotF (liftSector f) (sourceEdge i j (liftSector f)) + (Pinning.Wave.wgt f).mass := by
  unfold Pinning.Wave.num dotF
  rw [sum_support (h:=k) _ (by intro x hx; simp [liftSector,hx])]
  simp only [mul_assoc,← Finset.mul_sum,particleK_apply,mul_add,Finset.sum_add_distrib,
    lift_mem,Pinning.Weight.mass,Pinning.Wave.wgt,sq]

theorem particleK_num_shift {n k} {i j : Fin n} (hij : i≠j) (f : SectorCfg n k → ℝ) :
    Pinning.Wave.num (particleK i j) f =
      Pinning.Wave.num (edgeK i j) (holeSector f) + (Pinning.Wave.wgt f).mass := by
  rw [particleK_num,edgeK_num hij,lift_holeSector,← holeEdge_energy,
    ← star_edge hij (liftSector f),dotF_star]

theorem particleK_energy {n k} {i j : Fin n} (hij : i≠j) (f : SectorCfg n k → ℝ)
    (hf : (Pinning.Wave.wgt f).mass ≠ 0) :
    Pinning.Wave.energy (particleK i j) f =
      Pinning.Wave.energy (edgeK i j) (holeSector f) + 1 := by
  rw [Pinning.Wave.energy,particleK_num_shift hij,add_div,div_self hf,
    Pinning.Wave.energy,mass_holeSector]

/-- Finite graph matrix: take one oriented pair per unordered edge, all vertices
(including isolated ones) in Fin n. For a simple graph an edgeset i<j suffices. -/
def lewMatrix {n k α} (T : Finset α) (u v : α → Fin n) (x y : SectorCfg n k) :=
  ∑ e ∈ T, particleK (u e) (v e) x y

theorem matrix_num {n k α} (T : Finset α) (u v : α → Fin n) (f : SectorCfg n k → ℝ) :
    Pinning.Wave.num (lewMatrix T u v) f = ∑ e ∈ T, Pinning.Wave.num (particleK (u e) (v e)) f := by
  simp only [Pinning.Wave.num,lewMatrix,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ x, ∑ e ∈ T, ∑ y, (f x * particleK (u e) (v e) x y) * f y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Exact source-to-hole equality of Rayleigh quotients on the *fixed* k-sector;
no normalization constant, same-graph hypothesis, or transfer premise is omitted. -/
theorem rayleigh_particle_hole {n k α} (T : Finset α) (u v : α → Fin n)
    (h : ∀ e∈T, u e ≠ v e) (f : SectorCfg n k → ℝ)
    (hf : (Pinning.Wave.wgt f).mass ≠ 0) :
    Pinning.Wave.energy (lewMatrix T u v) f - T.card =
      ∑ e ∈ T, Pinning.Wave.energy (edgeK (u e) (v e)) (holeSector f) := by
  have H : Pinning.Wave.energy (lewMatrix T u v) f =
      ∑ e ∈ T, (Pinning.Wave.energy (edgeK (u e) (v e)) (holeSector f) + 1) := by
    unfold Pinning.Wave.energy
    rw [matrix_num,Finset.sum_div]
    exact Finset.sum_congr rfl fun e he => particleK_energy (h e he) f hf
  rw [H,Finset.sum_add_distrib]
  simp

end
end Lew.Fermion
