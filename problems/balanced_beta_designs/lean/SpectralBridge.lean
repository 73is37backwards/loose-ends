module
public import problems.balanced_beta_designs.lean.StrengthRoots
public import problems.balanced_beta_designs.lean.QuotientSpectralBound
public import problems.balanced_beta_designs.lean.Width
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
theorem q_data {k R : ℕ} (hk : R<k) (hR : 2≤R)
    (hAnn : Polynomial.aeval (Q k R)
      (∏ j ∈ Finset.range (k+1), (X-C (((k:ℚ)-j)^2-j)))=0) :
    ∃ a : Fin (R-1)→ℕ, Function.Injective a ∧ (∀ i, 0<a i ∧ a i<k) ∧
      (∀ i,(a i)*(a i+1)≤4*(R-1)*k) ∧
      (R=3 → ∀ i,(a i)*(a i+1)≤7*k) ∧
      (Q k R).charpoly=(X-C ((k:ℚ)^2))*nonprincipal k (R-1) a ∧
      (∀ i, (Q k R).charpoly.IsRoot (rootVal k (a i))) ∧
      (Polynomial.aeval (Q k R) (nonprincipal k (R-1) a) *ᵥ Pi.single 0 1 =
        fun _ => (k:ℚ)*R*((R-1).factorial:ℚ)^2) := by
  rw [johnson_annihilator_product] at hAnn
  have hkpos : 0<k := by omega
  have hRp : 0<R := by omega
  obtain ⟨a,hai,ha,hchar,hroot⟩ := q_spectral_data hkpos hRp hAnn
    (q_root_principal hk.le hRp) (q_root_bottom hk.le hRp)
  have hlt : ∀ i, rootVal k (a i)<(k:ℚ)^2 := by
    intro i
    rw [←rootVal_self]
    exact rootVal_strictMono k (ha i).2
  have hw : ∀ i, a i*(a i+1)≤4*(R-1)*k := by
    intro i
    have H := q_nonprincipal_bound hk.le hR (hlt i) (hroot i)
    unfold rootVal at H
    have H' : (a i:ℚ)*((a i:ℚ)+1)≤4*((R-1:ℕ):ℚ)*k := by
      simpa only [Nat.cast_sub (show 1≤R by omega),Nat.cast_one,sub_add_cancel] using H
    exact_mod_cast H'
  have hw3 : R=3 → ∀ i, a i*(a i+1)≤7*k := by
    intro hr
    subst R
    intro i
    have H := q_nonprincipal_three_bound hk.le (hlt i) (hroot i)
    unfold rootVal at H
    have H' : (a i:ℚ)*((a i:ℚ)+1)≤7*(k:ℚ) := by linarith
    exact_mod_cast H'
  refine ⟨a,hai,ha,hw,hw3,hchar,hroot,?_⟩
  apply q_projector_e0 hRp (nonprincipal_monic _ _ _)
  · rw [nonprincipal_natDegree]; omega
  · exact hchar
  · intro f he i j
    have he' (l : Fin (R+1)) : (Q k R).mulVec f l=(k:ℚ)^2*f l := by
      simpa [Pi.smul_apply,smul_eq_mul] using congrFun he l
    exact (q_principal_const hk hRp f he' i).trans (q_principal_const hk hRp f he' j).symm
theorem max_root_index {k R : ℕ} (hR : 3≤R) (hk : 2*R*(R+2)≤k)
    (a : Fin (R-1)→ℕ) (ha : ∀ i, 0<a i ∧ a i<k)
    (hw : ∀ i, a i*(a i+1)≤4*(R-1)*k)
    (hw3 : R=3→∀ i, a i*(a i+1)≤7*k) :
    ∃ A : ℕ, (∃ i, A=a i) ∧ (∀ i, a i≤A) ∧ A<k ∧
      A*(A+1)≤4*(R-1)*k ∧ 2*A+1≤k := by
  have hne : (Finset.univ : Finset (Fin (R-1))).Nonempty := by
    exact ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (R-1))) a hne
  refine ⟨a i,⟨i,rfl⟩,fun j=>hi j (Finset.mem_univ _),(ha i).2,hw i,?_⟩
  exact width_localization hR hk (hw i) (fun h => hw3 h i)
end BalancedBeta
