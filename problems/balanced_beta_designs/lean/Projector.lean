module
public import problems.balanced_beta_designs.lean.SpectralData
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
theorem q_projector_eigen {k R : ℕ} {p : ℚ[X]}
    (hpoly : (Q k R).charpoly=(X-C ((k:ℚ)^2))*p) (v : Fin (R+1)→ℚ) :
    Q k R *ᵥ (Polynomial.aeval (Q k R) p *ᵥ v) =
      (k:ℚ)^2 • (Polynomial.aeval (Q k R) p *ᵥ v) := by
  have H := Matrix.aeval_self_charpoly (Q k R)
  rw [hpoly,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at H
  rw [sub_mul,sub_eq_zero,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at H
  rw [Matrix.mulVec_mulVec,H,Matrix.smul_mulVec]
theorem q_projector_e0 {k R : ℕ} (hR : 0<R) {p : ℚ[X]} (hm : p.Monic)
    (hd : p.natDegree=R)
    (hpoly : (Q k R).charpoly=(X-C ((k:ℚ)^2))*p)
    (hconst : ∀ f : Fin (R+1)→ℚ, Q k R *ᵥ f=(k:ℚ)^2 • f →
      ∀ i j, f i=f j) :
    Polynomial.aeval (Q k R) p *ᵥ Pi.single 0 1 =
      fun _ => (k:ℚ)*R*((R-1).factorial:ℚ)^2 := by
  have H := q_projector_eigen hpoly (Pi.single 0 1)
  funext i
  rw [hconst _ H i ⟨R,by omega⟩]
  rw [Matrix.mulVec_single_one]
  exact q_poly_last_first hR hm hd
theorem nonprincipal_eval_principal {k r : ℕ} {a : Fin r→ℕ}
    (ha : ∀ i, a i≤k) :
    (nonprincipal k r a).eval ((k:ℚ)^2) =
      (k:ℚ)*(k+1:ℕ)*(∏ i : Fin r, ((k-a i:ℕ):ℚ)*((k+a i+1:ℕ):ℚ)) := by
  unfold nonprincipal
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_prod]
  rw [show (k:ℚ)^2 - -(k:ℚ) = (k:ℚ)*(k+1:ℕ) by push_cast; ring]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [rootVal,Nat.cast_sub (ha i)]
  ring
theorem sphere_factorization {k R F : ℕ} (hk : 0<k) (hR : 0<R)
    {a : Fin (R-1)→ℕ} (ha : ∀ i, a i≤k)
    (h : (nonprincipal k (R-1) a).eval ((k:ℚ)^2) =
          ((k:ℚ)*R*((R-1).factorial:ℚ)^2)*(F:ℚ)) :
    (R-1).factorial*R.factorial*F =
      (k+1)*∏ i : Fin (R-1), (k-a i)*(k+a i+1) := by
  rw [nonprincipal_eval_principal ha] at h
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  have H : ((k+1:ℕ):ℚ)*(∏ i : Fin (R-1), ((k-a i:ℕ):ℚ)*((k+a i+1:ℕ):ℚ)) =
      (R:ℚ)*((R-1).factorial:ℚ)^2*(F:ℚ) := by
    apply mul_left_cancel₀ hkq
    simpa [mul_assoc] using h
  have HC : ((R-1).factorial:ℚ)*(R.factorial:ℚ)*(F:ℚ)=
      (R:ℚ)*((R-1).factorial:ℚ)^2*(F:ℚ) := by
    have HR : R.factorial=R*(R-1).factorial := by
      have V := Nat.factorial_succ (R-1)
      rw [Nat.sub_add_cancel (by omega : 1≤R)] at V
      exact V
    rw [HR]
    push_cast
    ring
  rw [←HC] at H
  exact_mod_cast H.symm
end BalancedBeta
