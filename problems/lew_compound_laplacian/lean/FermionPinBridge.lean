module
public import problems.lew_compound_laplacian.lean.FermionEdges
public import problems.lew_compound_laplacian.lean.LewPinning
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

def scale {n} (t : ℝ) (ψ : Wave n ℝ) : Wave n ℝ := fun x => t * ψ x

theorem op_scale {n} (t : ℝ) (b : Bool) (i : Fin n) (ψ : Wave n ℝ) :
    op b i (scale t ψ) = scale t (op b i ψ) := by
  funext x; by_cases h : x i = b <;> cases hb : signBit i x <;> simp [op,scale,signed,h,hb]

theorem dot_scale {n} (t : ℝ) (ψ φ : Wave n ℝ) :
    dotF (scale t ψ) (scale t φ) = t^2 * dotF ψ φ := by
  simp only [dotF,scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem density_scale {n} (t : ℝ) (ψ : Wave n ℝ) (i j : Fin n) :
    density (scale t ψ) i j = t^2 * density ψ i j := by simp [density,op_scale,dot_scale]

theorem prob_scale {n} (t : ℝ) (ψ : Wave n ℝ) (i : Fin n) :
    prob (scale t ψ) i = t^2 * prob ψ i := by
  rw [← density_diag, ← density_diag, density_scale]

theorem norm_row {n} (ψ : Wave n ℝ) (U : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ U.erase i, (density ψ i j / dotF ψ ψ)^2) ≤
      (prob ψ i / dotF ψ ψ) * (1-(prob ψ i / dotF ψ ψ)) := by
  by_cases h0 : dotF ψ ψ = 0
  · simp [h0]
  have hm := dotF_nonneg ψ
  let t := (Real.sqrt (dotF ψ ψ))⁻¹
  have ht : t^2 = (dotF ψ ψ)⁻¹ := by simp [t,inv_pow,Real.sq_sqrt hm]
  have hu : dotF (scale t ψ) (scale t ψ) = 1 := by rw [dot_scale,ht,inv_mul_cancel₀ h0]
  have H := offdiag_row_contraction (scale t ψ) hu i
  have H' := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset_erase i (Finset.subset_univ U)) (fun j _ _ => sq_nonneg (density (scale t ψ) i j))).trans H
  simpa only [density_scale,prob_scale,ht,div_eq_inv_mul] using H'

abbrev SectorCfg (n h : ℕ) := {x : Config n // weight x = h}
abbrev observe {n h} (x : SectorCfg n h) (i : Fin n) : Bool := x.1 i

def liftSector {n h} (f : SectorCfg n h → ℝ) (x : Config n) : ℝ :=
  if H : weight x=h then f ⟨x,H⟩ else 0

@[simp] theorem lift_mem {n h} (f : SectorCfg n h → ℝ) (x : SectorCfg n h) :
    liftSector f x.val = f x := by simp [liftSector,x.prop]

theorem sum_support {n h} (g : Config n → ℝ) (hz : ∀ x, weight x ≠ h → g x=0) :
    (∑ x, g x) = ∑ x : SectorCfg n h, g x.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Config n => weight x=h) g]
  have H : ∀ y : {x : Config n // ¬ weight x=h}, g y.val=0 := fun y => hz _ y.prop
  simp only [H,Finset.sum_const_zero,add_zero]

theorem wave_mass {n h} (f : SectorCfg n h → ℝ) :
    (Pinning.Wave.wgt f).mass = dotF (liftSector f) (liftSector f) := by
  unfold dotF
  rw [sum_support (h:=h) _ (by intro x hx; simp [liftSector,hx])]
  simp [Pinning.Weight.mass,Pinning.Wave.wgt,sq]

theorem wave_p {n h} (f : SectorCfg n h → ℝ) (i : Fin n) :
    (Pinning.Wave.law observe).p f i = prob (liftSector f) i / dotF (liftSector f) (liftSector f) := by
  change _ / (Pinning.Wave.wgt f).mass = _
  rw [wave_mass]
  congr 1
  unfold prob
  rw [sum_support (h:=h) _ (by intro x hx; simp [liftSector,hx])]
  simp [Pinning.Weight.mass,Pinning.Weight.cut,Pinning.Wave.wgt]

theorem wave_q {n h} (f : SectorCfg n h → ℝ) (i j : Fin n) :
    (Pinning.Wave.law observe).q f i j = joint (liftSector f) i j / dotF (liftSector f) (liftSector f) := by
  change _ / (Pinning.Wave.wgt f).mass = _
  rw [wave_mass]
  congr 1
  unfold joint
  rw [sum_support (h:=h) _ (by intro x hx; simp [liftSector,hx])]
  unfold Pinning.Weight.mass Pinning.Weight.cut Pinning.Wave.wgt
  apply Finset.sum_congr rfl; intro x _
  cases hx : x.val i <;> cases hy : x.val j <;> simp [occ,observe,hx,hy]

def zLaw {n h} (f : SectorCfg n h → ℝ) (i j : Fin n) :=
  density (liftSector f) i j / dotF (liftSector f) (liftSector f)

theorem wave_car {n h} (f : SectorCfg n h → ℝ) (U : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ U.erase i, (zLaw f i j)^2) ≤
      ((Pinning.Wave.law observe).p f i)*(1-(Pinning.Wave.law observe).p f i) := by
  rw [wave_p]; exact norm_row _ _ _

def kronecker {n} (x y : Config n) : ℝ := if x=y then 1 else 0

def hopCoeff {n} (i j : Fin n) (x : Config n) : ℝ :=
  if x i = true ∧ x j = false then signed (betweenBit i j x) 1 else 0

theorem entryHop_coeff {n} (i j : Fin n) (ψ : Wave n ℝ) (x : Config n) :
    entryHop i j ψ x = hopCoeff i j x * ψ (flip j (flip i x)) := by
  by_cases H : x i = true ∧ x j = false <;> cases hb : betweenBit i j x <;>
    simp [entryHop,hopCoeff,signed,H,hb]

/-- Concrete symmetric hole-edge kernel restricted to h-element subsets: two oppositely
oriented signed transfer coefficients and a negative joint-occupation diagonal. -/
def edgeK {n h} (i j : Fin n) (x y : SectorCfg n h) : ℝ :=
  hopCoeff i j x.val * kronecker (flip j (flip i x.val)) y.val +
  hopCoeff j i x.val * kronecker (flip i (flip j x.val)) y.val -
  (occ i x.val * occ j x.val) * kronecker x.val y.val

theorem kronecker_apply {n h} (f : SectorCfg n h → ℝ) (z : Config n) :
    (∑ y : SectorCfg n h, kronecker z y.val * f y) = liftSector f z := by
  by_cases hz : weight z=h
  · let w : SectorCfg n h := ⟨z,hz⟩
    have H (y : SectorCfg n h) : z=y.val ↔ w=y :=
      ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp [kronecker,H,liftSector,hz,ite_mul,w]
  · have H (y : SectorCfg n h) : z≠y.val := fun e => hz (e ▸ y.prop)
    simp [kronecker,H,liftSector,hz]

theorem edgeK_apply {n h} {i j : Fin n} (hij : i ≠ j) (f : SectorCfg n h → ℝ)
    (x : SectorCfg n h) :
    (∑ y, edgeK i j x y * f y) = holeEdge i j (liftSector f) x.val := by
  simp only [edgeK,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,kronecker_apply]
  simp only [holeEdge,← entryHop_eq hij,← entryHop_eq (Ne.symm hij),entryHop_coeff,lift_mem,mul_assoc]

theorem edgeK_off {n h} (i j a : Fin n) (hi : a≠i) (hj : a≠j) (x y : SectorCfg n h)
    (hd : observe x a ≠ observe y a) : edgeK i j x y=0 := by
  have hxy : x.val ≠ y.val := fun e => hd (congrFun e a)
  have hij : flip j (flip i x.val) ≠ y.val := by
    intro e; exact hd (by simpa [hi,hj] using congrFun e a)
  have hji : flip i (flip j x.val) ≠ y.val := by
    intro e; exact hd (by simpa [hi,hj] using congrFun e a)
  simp [edgeK,kronecker,hxy,hij,hji]

theorem edgeK_num {n h} {i j : Fin n} (hij : i ≠ j) (f : SectorCfg n h → ℝ) :
    Pinning.Wave.num (edgeK i j) f = 2*density (liftSector f) i j - joint (liftSector f) i j := by
  rw [← holeEdge_energy]
  unfold Pinning.Wave.num dotF
  rw [sum_support (h:=h) _ (by intro x hx; simp [liftSector,hx])]
  simp only [mul_assoc,← Finset.mul_sum,edgeK_apply hij,lift_mem]

theorem edgeK_energy {n h} {i j : Fin n} (hij : i≠j) (f : SectorCfg n h → ℝ) :
    Pinning.Wave.energy (edgeK i j) f = 2*zLaw f i j - (Pinning.Wave.law observe).q f i j := by
  simp [Pinning.Wave.energy,edgeK_num hij,wave_mass,wave_q,zLaw,sub_div,mul_div_assoc]

end
end Lew.Fermion
