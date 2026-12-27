module
public import problems.balanced_beta_designs.lean.ProjectorValue
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
def rootVal (k a : ℕ) : ℚ := (a:ℚ)*((a:ℚ)+1)-k
theorem rootVal_strictMono (k : ℕ) : StrictMono (rootVal k) := by
  intro a b hab
  have H : (a:ℚ)<(b:ℚ) := by exact_mod_cast hab
  have ha : (0:ℚ)≤a := by positivity
  unfold rootVal
  nlinarith [mul_pos (sub_pos.mpr H) (show (0:ℚ)<a+b+1 by positivity)]
theorem rootVal_zero (k : ℕ) : rootVal k 0=-(k:ℚ) := by simp [rootVal]
theorem rootVal_self (k : ℕ) : rootVal k k=(k:ℚ)^2 := by simp [rootVal]; ring
noncomputable def nonprincipal (k r : ℕ) (a : Fin r→ℕ) : ℚ[X] :=
  (X-C (-(k:ℚ)))*∏ i : Fin r, (X-C (rootVal k (a i)))
theorem nonprincipal_monic (k r : ℕ) (a : Fin r→ℕ) : (nonprincipal k r a).Monic := by
  unfold nonprincipal
  exact (monic_X_sub_C _).mul (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))
theorem nonprincipal_natDegree (k r : ℕ) (a : Fin r→ℕ) :
    (nonprincipal k r a).natDegree=r+1 := by
  unfold nonprincipal
  rw [natDegree_mul (monic_X_sub_C _).ne_zero
    (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero]
  rw [natDegree_X_sub_C]
  simp [Nat.add_comm]
theorem q_spectral_data {k R : ℕ} (hk : 0<k) (hR : 0<R)
    (hAnn : Polynomial.aeval (Q k R)
      (∏ x ∈ (Finset.range (k+1)).image (rootVal k), (X-C x))=0)
    (hprincipal : (Q k R).charpoly.IsRoot ((k:ℚ)^2))
    (hbottom : (Q k R).charpoly.IsRoot (-(k:ℚ))) :
    ∃ a : Fin (R-1)→ℕ, Function.Injective a ∧ (∀ i, 0<a i ∧ a i<k) ∧
      (Q k R).charpoly=(X-C ((k:ℚ)^2))*nonprincipal k (R-1) a ∧
      ∀ i, (Q k R).charpoly.IsRoot (rootVal k (a i)) := by
  classical
  obtain ⟨S,hS,hcard,hpoly⟩ := q_root_set hk _ hAnn
  have hroot (x:ℚ) : (Q k R).charpoly.IsRoot x ↔ x∈S := by
    rw [hpoly, ←Polynomial.mem_roots ((monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero),
      Polynomial.roots_prod_X_sub_C]
    rfl
  have hP := (hroot _).mp hprincipal
  have hB := (hroot _).mp hbottom
  have hnk : (-(k:ℚ)) ≠ (k:ℚ)^2 := by
    have H : (0:ℚ)<(k:ℚ) := by exact_mod_cast hk
    intro he
    nlinarith [sq_nonneg (k:ℚ)]
  let T := (S.erase ((k:ℚ)^2)).erase (-(k:ℚ))
  have hB' : -(k:ℚ)∈S.erase ((k:ℚ)^2) := mem_erase.mpr ⟨hnk,hB⟩
  have hc : T.card = R-1 := by
    rw [show T=(S.erase ((k:ℚ)^2)).erase (-(k:ℚ)) by rfl,
      card_erase_of_mem hB',card_erase_of_mem hP,hcard]
    omega
  let e : Fin (R-1) ≃ T := (Finset.equivFinOfCardEq hc).symm
  have hex (i:Fin (R-1)) : ∃ a : ℕ, 0<a ∧ a<k ∧ rootVal k a=(e i:ℚ) := by
    have hm := (e i).2
    have hs : (e i:ℚ)∈S := (mem_erase.mp (mem_erase.mp hm).2).2
    obtain ⟨a,ha,he⟩ := mem_image.mp (hS hs)
    have hle : a≤k := by simpa using ha
    have hnot0 : a≠0 := by
      intro h; rw [h,rootVal_zero] at he
      exact (mem_erase.mp hm).1 he.symm
    have hnotk : a≠k := by
      intro h; rw [h,rootVal_self] at he
      exact (mem_erase.mp (mem_erase.mp hm).2).1 he.symm
    exact ⟨a,by omega,by omega,he⟩
  let a := fun i => Classical.choose (hex i)
  have ha (i : Fin (R-1)) := Classical.choose_spec (hex i)
  have hai : Function.Injective a := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [←(ha i).2.2,←(ha j).2.2]
    exact congrArg (rootVal k) h
  refine ⟨a,hai,fun i=>⟨(ha i).1,(ha i).2.1⟩,?_,?_⟩
  · rw [hpoly,←mul_prod_erase _ _ hP,←mul_prod_erase _ _ hB']
    unfold nonprincipal
    congr 2
    calc
      ∏ x ∈ T, (X-C x) = ∏ x:T,(X-C (x:ℚ)) := (Finset.prod_coe_sort _ _).symm
      _ = ∏ i : Fin (R-1),(X-C (rootVal k (a i))) :=
        Fintype.prod_equiv e.symm _ _ (fun x=>by rw [(ha (e.symm x)).2.2]; simp)
  · intro i
    apply (hroot _).mpr
    rw [(ha i).2.2]
    exact (mem_erase.mp (mem_erase.mp (e i).2).2).2
end BalancedBeta
