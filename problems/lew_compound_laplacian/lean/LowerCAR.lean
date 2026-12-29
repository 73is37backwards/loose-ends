module
public import problems.lew_compound_laplacian.lean.FermionLargest
public import problems.lew_compound_laplacian.lean.LowerModes
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Finset Matrix
namespace LewLower
open Lew.Bits Lew.Fermion
noncomputable section

abbrev WF (n : ℕ) := Wave n ℝ
abbrev EndW (n : ℕ) := Module.End ℝ (WF n)

def opL {n : ℕ} (b : Bool) (i : Fin n) : EndW n where
  toFun := op b i
  map_add' x y := by funext z; by_cases h : z i=b <;> cases hs : signBit i z <;> simp [op,signed,h,hs, add_comm]
  map_smul' c x := by funext z; by_cases h : z i=b <;> cases hs : signBit i z <;> simp [op,signed,h,hs]

def C {n : ℕ} (i : Fin n) := opL true i
def D {n : ℕ} (i : Fin n) := opL false i

theorem dc_car {n : ℕ} (i j : Fin n) :
    D i * C j + C j * D i = if i=j then 1 else 0 := by
  apply LinearMap.ext
  intro ψ
  funext x
  change op false i (op true j ψ) x + op true j (op false i ψ) x = _
  by_cases hij : i=j
  · subst j
    have h1 := op_diag (R:=ℝ) neg_neg false i ψ x
    have h2 := op_diag (R:=ℝ) neg_neg true i ψ x
    change op false i (op true i ψ) x = _ at h1
    change op true i (op false i ψ) x = _ at h2
    rw [h1,h2]
    cases h : x i <;> simp
  · have H := op_anti (R:=ℝ) neg_zero neg_neg false true hij ψ x
    rw [H]
    simp [hij]

theorem cc_anticomm {n : ℕ} (i j : Fin n) : C i * C j + C j * C i = 0 := by
  apply LinearMap.ext
  intro ψ
  funext x
  change op true i (op true j ψ) x + op true j (op true i ψ) x = 0
  by_cases hij : i=j
  · subst j
    by_cases h : x i = true <;> simp [op,h,signed_zero (R:=ℝ) neg_zero]
  · rw [op_anti (R:=ℝ) neg_zero neg_neg true true hij ψ x]
    ring

def create {n : ℕ} (v : Fin n → ℝ) : EndW n := ∑ i, v i • C i

def hop {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : EndW n :=
  ∑ i, ∑ j, A i j • (C i * D j)

theorem d_create {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    D i * create v + create v * D i = v i • (1 : EndW n) := by
  simp only [create, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, dc_car]
  simp [smul_ite]

theorem hop_create_one {n : ℕ} (i j a : Fin n) :
    (C i * D j) * C a - C a * (C i * D j) = if j=a then C i else 0 := by
  have h₁ : D j * C a = (if j=a then 1 else 0) - C a * D j := eq_sub_of_add_eq (dc_car j a)
  have h₂ : C a * C i = -(C i * C a) := eq_neg_of_add_eq_zero_left (cc_anticomm a i)
  rw [← mul_assoc (C a), mul_assoc (C i), h₁,h₂]
  rw [mul_sub]
  have he : (-(C i * C a)) * D j = -(C i * (C a * D j)) := by rw [← mul_assoc]; exact neg_mul (C i * C a) (D j)
  rw [he,sub_neg_eq_add,sub_add_cancel]
  by_cases h : j=a <;> simp [h]

theorem hop_create {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    hop A * create v - create v * hop A = create (A *ᵥ v) := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ a, (A i j * v a) • ((C i * D j) * C a - C a * (C i * D j)) := by
      unfold hop create
      simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,smul_sum,smul_smul]
      have hfirst :
          (∑ a, ∑ i, ∑ j, (v a * A i j) • (C i * D j * C a)) =
          ∑ i, ∑ j, ∑ a, (A i j * v a) • (C i * D j * C a) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [mul_comm (v _)]
      rw [hfirst]
      simp only [smul_sub,Finset.sum_sub_distrib]
    _ = _ := by
      simp only [hop_create_one,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      simp [create,Matrix.mulVec,dotProduct,Finset.sum_smul]

def vac {n : ℕ} : WF n := fun x => if x = fun _ => false then 1 else 0

theorem vac_ne {n : ℕ} : (vac : WF n) ≠ 0 := by
  intro h; have := congrFun h (fun _ => false); simp [vac] at this

theorem D_vac {n : ℕ} (i : Fin n) : D i vac = 0 := by
  funext x
  change op false i vac x = 0
  by_cases h : x i = false
  · have H : flip i x ≠ fun _ => false := by intro hh; have := congrFun hh i; simp [h] at this
    simp [op,h,vac,H,signed]
  · simp [op,h]

theorem hop_vac {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : hop A vac = 0 := by
  simp [hop,LinearMap.sum_apply,LinearMap.smul_apply,D_vac]

theorem vac_sector {n : ℕ} : sector 0 (vac : WF n) := by
  intro x hx
  have H : x ≠ fun _ => false := by intro h; subst x; simp [weight] at hx
  simp [vac,H]

theorem weight_flip_true {n : ℕ} {x : Config n} {i : Fin n} (h : x i = true) :
    weight (flip i x) + 1 = weight x := by
  unfold weight
  rw [← Finset.sum_erase_add (s:=Finset.univ) (f:=fun a => if flip i x a then 1 else 0) (Finset.mem_univ i), ← Finset.sum_erase_add (s:=Finset.univ) (f:=fun a => if x a then 1 else 0) (Finset.mem_univ i)]
  simp only [flip_at,h,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [flip_off _ (Finset.ne_of_mem_erase hj)]

theorem create_sector {n h : ℕ} {ψ : WF n} (H : sector h ψ) (v : Fin n → ℝ) :
    sector (h+1) (create v ψ) := by
  intro x hx
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change v i * op true i ψ x = 0
  by_cases hi : x i = true
  · have hw := weight_flip_true hi
    have H' : weight (flip i x) ≠ h := by omega
    simp [op,hi,H _ H',signed]
  · simp [op,hi]

end
end LewLower
#print axioms LewLower.dc_car
#print axioms LewLower.hop_create
#print axioms LewLower.create_sector
