module
public import problems.lew_compound_laplacian.lean.LowerCAR
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Finset Matrix
namespace LewLower
open Lew.Bits Lew.Fermion
noncomputable section

theorem create_scale {n : ℕ} (q : ℝ) (v : Fin n → ℝ) :
    create (q • v) = q • create v := by
  simp [create,smul_sum,smul_smul]

theorem create_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (q E : ℝ) (ψ : WF n)
    (hv : A *ᵥ v = q • v) (hψ : hop A ψ = E • ψ) :
    hop A (create v ψ) = (E+q) • create v ψ := by
  have H := hop_create A v
  rw [hv,create_scale] at H
  have HH := DFunLike.congr_fun H ψ
  change hop A (create v ψ) - create v (hop A ψ) = q • create v ψ at HH
  rw [hψ,map_smul] at HH
  rw [add_smul]
  exact eq_add_of_sub_eq' HH

theorem D_create_apply {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (ψ : WF n) :
    D i (create v ψ) + create v (D i ψ) = v i • ψ := by
  have HH := DFunLike.congr_fun (d_create i v) ψ
  exact HH

theorem D_create_pivot {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (ψ : WF n)
    (hi : v i = 1) (hψ : D i ψ = 0) : D i (create v ψ) = ψ := by
  simpa [hi,hψ] using D_create_apply i v ψ

theorem D_create_zero {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (ψ : WF n)
    (hi : v i = 0) (hψ : D i ψ = 0) : D i (create v ψ) = 0 := by
  simpa [hi,hψ] using D_create_apply i v ψ

/-- Apply the creation maps one at a time; the given pivot functionals
    certify nonvanishing via CAR. No exterior-order convention is assumed. -/
theorem fill_modes {n : ℕ} {I : Type*} [DecidableEq I]
    (A : Matrix (Fin n) (Fin n) ℝ) (U : I → Fin n → ℝ)
    (q : ℝ) (p : I → Fin n)
    (hU : ∀ a, A *ᵥ U a = q • U a)
    (hp : ∀ a b, U b (p a) = if a=b then 1 else 0)
    (L : List I) (hL : L.Nodup) :
    ∃ ψ : WF n, ψ ≠ 0 ∧ sector L.length ψ ∧
      hop A ψ = ((L.length:ℝ)*q) • ψ ∧
      ∀ a, a ∉ L → D (p a) ψ = 0 := by
  induction L with
  | nil => exact ⟨vac,vac_ne,vac_sector,by simp [hop_vac],fun a _ => D_vac _⟩
  | cons b L ih =>
    have H := List.nodup_cons.mp hL
    obtain ⟨ψ,hne,hsec,he,hfree⟩ := ih H.2
    refine ⟨create (U b) ψ,?_,create_sector hsec _,?_,?_⟩
    · have hpb := D_create_pivot (p b) (U b) ψ (by simp [hp]) (hfree b H.1)
      intro heq
      rw [heq,map_zero] at hpb
      exact hne hpb.symm
    · rw [create_eigen A (U b) q _ ψ (hU b) he]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    · intro a ha
      have hh : a ≠ b ∧ a ∉ L := by simpa [List.mem_cons] using ha
      apply D_create_zero
      · simp [hp,hh.1]
      · exact hfree a hh.2

end
end LewLower
#print axioms LewLower.fill_modes
