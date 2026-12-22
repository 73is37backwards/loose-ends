module

public import problems.erdos_hall_separable_density.lean.Endpoint
public import problems.erdos_hall_separable_density.lean.Schedule
public import problems.erdos_hall_separable_density.lean.PrimeEstimates
public import problems.erdos_hall_separable_density.lean.Success
public import problems.erdos_hall_separable_density.lean.PrimeModel
public import problems.erdos_hall_separable_density.lean.Past
public import problems.erdos_hall_separable_density.lean.BadPast
public import problems.erdos_hall_separable_density.lean.GoodBlock
public import problems.erdos_hall_separable_density.lean.ModelBridge
public import problems.erdos_hall_separable_density.lean.Rough

@[expose] public section
namespace ErdosHall
open Finset Filter Function
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
local instance assemblyPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- All but a density-zero set have the required two large divisor gaps.
Only the three classical Mertens estimates are inputs. -/
theorem doubleGap_hasDensity_one (hW:MertensWeighted) (hS:MertensRecip) (hP:MertensProd) :
    HasDensity {n:ℕ | DoubleGap n} 1 := by
  apply density_one_of_approx
  intro ε hε
  let e : ℝ := ε/3
  have he : 0<e := by positivity
  obtain ⟨D,hD,hWD⟩ := weighted_log_bound hW
  obtain ⟨C0,hC0⟩ := exists_nat_gt (2*D/e)
  let C := max C0 2
  have hC : 2≤C := le_max_right _ _
  have hCpos : 0<C := by omega
  have hCR : (0:ℝ)<C := by exact_mod_cast hCpos
  have hCC0 : (C0:ℝ)≤C := by exact_mod_cast le_max_left C0 2
  have hDC : D/(C:ℝ)≤e/2 := by
    apply (div_le_iff₀ hCR).2
    have H := (div_lt_iff₀ he).1 hC0
    have H' := mul_le_mul_of_nonneg_right hCC0 he.le
    nlinarith
  obtain ⟨Y0,hY0⟩ := oneMean_large hS (e/2) (by positivity)
  obtain ⟨γ,hγ,Y1,hY1⟩ := block_success_lower hS hP C hCpos
  let Y := max 2 (max Y0 Y1)
  have hY : 2≤Y := le_max_left _ _
  have hYY0 : Y0≤Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYY1 : Y1≤Y := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨k,hk,hkγ⟩ := choose_blocks e γ he hγ
  let Z := blockY Y C k
  let cap := Z^C
  let P := primesUpTo Z
  have hp (i : P) : Nat.Prime i.val := (mem_filter.mp i.property).2
  let : ∀ i:P,Nonempty (Fin (i.val^(cap+1))) := fun i=>⟨⟨0,pow_pos (hp i).pos _⟩⟩
  let Ω := ∀ i:P, Fin (i.val^(cap+1))
  have hYZ : Y≤Z := blockY_ge (by omega) hCpos k
  have hZ : 2≤Z := hY.trans hYZ
  have hcap : 1≤cap := by dsimp [cap]; exact Nat.one_le_pow _ _ (by omega)
  let y (j : Fin k) := blockY Y C j.val
  have hyY (j : Fin k) : Y≤y j := blockY_ge (by omega) hCpos j.val
  have hy2 (j : Fin k) : 2≤y j := hY.trans (hyY j)
  have hyZ (j : Fin k) : (y j)^(20*C)≤Z := by
    change (blockY Y C j.val)^(20*C)≤blockY Y C k
    rw [←blockY_succ]
    exact blockY_mono (by omega) hCpos (by have := j.isLt; omega)
  have hyC (j : Fin k) : (y j)^C≤cap := by
    exact Nat.pow_le_pow_left (blockY_mono (by omega) hCpos j.isLt.le) C
  let E : Fin k→Finset Ω := fun j=>success P cap (y j) C
  let B : Fin k→Finset Ω := fun j=>badPast P cap (y j) C
  have hE (j : Fin k) : γ≤eventProb (E j) := by
    change γ≤eventProb (success (primesUpTo Z) cap (y j) C)
    rw [success_probability Z cap (y j) C (hy2 j) hCpos hcap (hyZ j)]
    exact hY1 (y j) (hYY1.trans (hyY j))
  have hB (j : Fin k) : eventProb (B j)≤e := by
    obtain ⟨hμ4,hμ⟩ := hY0 (y j) (hYY0.trans (hyY j))
    have hcover : primesUpTo (y j)⊆P := primesUpTo_mono (blockY_mono (by omega) hCpos j.isLt.le)
    exact (badPast_probability hp hcover (hy2 j) hcap hCpos D (e/2) (by positivity)
      (hWD (y j) (hy2 j)) hμ4 hμ).trans (by linarith) 
  have hind : ∀ i j:Fin k,i≠j → eventProb (E i∩E j)=eventProb (E i)*eventProb (E j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hYij : (y i)^(20*C)≤y j := by
        change (blockY Y C i.val)^(20*C)≤blockY Y C j.val
        rw [←blockY_succ]
        exact blockY_mono (by omega) hCpos (by omega)
      exact success_pair_independent hp (hy2 i) (hy2 j) hCpos hYij
    · have hYji : (y j)^(20*C)≤y i := by
        change (blockY Y C j.val)^(20*C)≤blockY Y C i.val
        rw [←blockY_succ]
        exact blockY_mono (by omega) hCpos (by omega)
      simpa only [inter_comm,mul_comm] using success_pair_independent hp (hy2 j) (hy2 i) hCpos hYji
  have hBad : ∀ j,eventProb (E j∩B j)≤e*eventProb (E j) := by
    intro j
    have hEq : eventProb (E j∩B j)=eventProb (E j)*eventProb (B j) :=
      success_past_independent hp (hy2 j) hCpos (B j) (fun x y h=>badPast_depends x y h)
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left (hB j) (eventProb_nonneg _)).trans (le_of_eq (mul_comm _ _))
  have hmass : (k:ℝ)*γ≤∑ j,eventProb (E j) := by
    calc
      _ = ∑ _j:Fin k,γ := by simp
      _ ≤ _ := sum_le_sum (fun j _=>hE j)
  have hμ : 4<e*∑ j,eventProb (E j) :=
    hkγ.trans_le (mul_le_mul_of_nonneg_left hmass he.le)
  let G : Finset Ω := univ.biUnion (fun j=>E j\B j)
  have hG : 1-3*e≤eventProb G := good_success_probability E B e he hind hBad hμ
  have hpP : ∀ p∈P,p.Prime := fun p h=>(mem_filter.mp h).2
  let sample (n : ℕ) : Ω := modelResidue P hpP cap n
  let A : Set ℕ := {n | sample n∈G}
  have hA : HasDensity A (eventProb G) := model_preimage_hasDensity P hpP cap G
  have hFinite : (A\{n:ℕ | DoubleGap n}).Finite := by
    apply (Set.finite_Iic (Z^(6*C))).subset
    intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    · have hnA : sample n∈G := hn.1
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hnA
      obtain ⟨hjE,hjB⟩ := mem_sdiff.mp hj
      have hh : n≤(y j)^(6*C) ∨ DoubleGap n := good_model_event_to_DoubleGap hpP (by omega : 0<n) (hy2 j) hC (hyC j) (hyZ j) hjE hjB
      rcases hh with hh | hh
      · exact hh.trans (Nat.pow_le_pow_left (blockY_mono (by omega) hCpos j.isLt.le) _)
      · exact False.elim (hn.2 hh)
  exact ⟨A,eventProb G,by dsimp [e] at hG; linarith,hA,hFinite⟩

/-- Erdős–Hall's asymptotic density-zero question, with the
analytic inputs exposed as hypotheses: a consequence of the Maier–Tenenbaum
theorem (`MTInput`) and the classical Mertens estimates. -/
theorem erdos_hall_separable_density (hMT:MTInput) (hW:MertensWeighted)
    (hS:MertensRecip) (hP:MertensProd) :
    HasDensity {n | separable n} 0 := by
  apply separable_density_reduction hMT _ (doubleGap_hasDensity_one hW hS hP)
  intro ε hε
  obtain ⟨P,hP2,hPε⟩ := rough_primeProd_small hP ε hε
  exact ⟨P,primeProd P,by omega,hPε,rough_hasDensity P⟩

#print axioms doubleGap_hasDensity_one
#print axioms erdos_hall_separable_density
end
end ErdosHall

