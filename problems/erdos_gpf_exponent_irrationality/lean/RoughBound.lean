module

public import problems.erdos_gpf_exponent_irrationality.lean.SmoothIE
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset Filter
open scoped Topology

def pickedPrime (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.max' h else 0

theorem pickedPrime_mem {S : Finset ℕ} (h : S.Nonempty) : pickedPrime S∈S := by
  simp [pickedPrime,h,Finset.max'_mem]

theorem rough_card_bound (Y p : ℕ) : (roughSets Y p).card ≤ 1 +
    ∑ S ∈ (highPrimes Y p).powerset, (highPrimes (Y/(∏ q∈S,q)) p).card := by
  let E := (roughSets Y p).filter Finset.Nonempty
  let T := (highPrimes Y p).powerset.sigma (fun S => highPrimes (Y/(∏ q∈S,q)) p)
  have he : E.card ≤ T.card := by
    apply card_le_card_of_injOn (fun S : Finset ℕ =>
      (⟨S.erase (pickedPrime S),pickedPrime S⟩ : Sigma (fun _ : Finset ℕ => ℕ)))
    · intro S hS
      obtain ⟨hS',hn⟩ := mem_filter.mp hS
      have hs := (mem_roughSets.mp hS').1
      have hpr := pickedPrime_mem hn
      have hhi := mem_highPrimes.mp (hs hpr)
      have hp : (pickedPrime S) * (∏ q∈S.erase (pickedPrime S),q) = ∏ q∈S,q := mul_prod_erase _ (id : ℕ → ℕ) hpr
      change (⟨S.erase (pickedPrime S),pickedPrime S⟩ : Sigma (fun _ : Finset ℕ => ℕ)) ∈ T
      rw [mem_sigma]
      refine ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),mem_highPrimes.mpr ⟨hhi.1,?_,hhi.2.2⟩⟩
      apply (Nat.le_div_iff_mul_le (high_prod_pos ((erase_subset _ _).trans hs))).mpr
      rw [hp]
      exact (mem_roughSets.mp hS').2
    · intro S hS U hU h
      have hs : S.Nonempty := (mem_filter.mp hS).2
      have hu : U.Nonempty := (mem_filter.mp hU).2
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg Sigma.snd h
      change S.erase (pickedPrime S)=U.erase (pickedPrime U) at h1
      change pickedPrime S=pickedPrime U at h2
      rw [←insert_erase (pickedPrime_mem hs),h1,h2,insert_erase (pickedPrime_mem hu)]
  have hc : ((roughSets Y p).filter (fun S => ¬S.Nonempty)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have h1 : a=∅ := not_nonempty_iff_eq_empty.mp (mem_filter.mp ha).2
    have h2 : b=∅ := not_nonempty_iff_eq_empty.mp (mem_filter.mp hb).2
    rw [h1,h2]
  have hsplit := card_filter_add_card_filter_not (s:=roughSets Y p) Finset.Nonempty
  change E.card + _ = _ at hsplit
  rw [card_sigma] at he
  omega

theorem high_prime_count_bound {C : ℝ} (hC : 0<C)
    (hcheb : ∀ x:ℕ, 2≤x → (primeCount x:ℝ)≤C*x/Real.log x)
    {p : ℕ} (hp : 2≤p) (Y : ℕ) :
    ((highPrimes Y p).card:ℝ) ≤ C*Y/Real.log p := by
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  by_cases h : Y≤p
  · have hs : highPrimes Y p=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have := mem_highPrimes.mp hq
      omega
    simp [hs,div_nonneg (by positivity : 0≤C*(Y:ℝ)) (Real.log_pos hp').le]
  · have hY : 2≤Y := by omega
    have hY' : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
    have he : ((highPrimes Y p).card:ℝ) ≤ primeCount Y := by
      unfold primeCount highPrimes
      exact_mod_cast card_filter_le _ _
    apply he.trans ((hcheb Y hY).trans ?_)
    refine div_le_div_of_nonneg_left (by positivity) (Real.log_pos hp') ?_
    exact Real.log_le_log (by linarith : 0<(p:ℝ)) (by exact_mod_cast (show p≤Y by omega))

theorem rough_card_real_bound {C : ℝ} (hC : 0<C)
    (hcheb : ∀ x:ℕ, 2≤x → (primeCount x:ℝ)≤C*x/Real.log x)
    {p : ℕ} (hp : 2≤p) (Y : ℕ) :
    ((roughSets Y p).card:ℝ) ≤ 1 + C*Y/Real.log p * Real.exp (∑ q∈highPrimes Y p,(q:ℝ)⁻¹) := by
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hlp := Real.log_pos hp'
  have h1 : ((roughSets Y p).card:ℝ) ≤ 1+ ∑ S∈(highPrimes Y p).powerset,
      ((highPrimes (Y/(∏ q∈S,q)) p).card:ℝ) := by exact_mod_cast rough_card_bound Y p
  have h2 : (∑ S ∈ (highPrimes Y p).powerset,
      ((highPrimes (Y/(∏ q∈S,q)) p).card:ℝ)) ≤
      ∑ S∈(highPrimes Y p).powerset, C*Y/Real.log p * ((∏ q∈S,q : ℕ):ℝ)⁻¹ := by
    apply sum_le_sum
    intro S hS
    have hpos : (0:ℝ)<(∏ q∈S,q : ℕ) := by exact_mod_cast high_prod_pos (mem_powerset.mp hS)
    refine (high_prime_count_bound hC hcheb hp _).trans ?_
    have hcast : ((Y/(∏ q∈S,q) : ℕ):ℝ) ≤ (Y:ℝ)/(∏ q∈S,q : ℕ) := Nat.cast_div_le
    calc
      _ ≤ C*((Y:ℝ)/((∏ q∈S,q:ℕ):ℝ))/Real.log p := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hC.le) hlp.le
      _ = _ := by ring
  have h3 : (∑ S∈(highPrimes Y p).powerset, ((∏ q∈S,q : ℕ):ℝ)⁻¹) ≤
      Real.exp (∑ q∈highPrimes Y p,(q:ℝ)⁻¹) := by
    simp only [Nat.cast_prod,←prod_inv_distrib,←prod_one_add,Real.exp_sum]
    apply prod_le_prod₀
    · intro i hi; positivity
    · intro i hi
      simpa [add_comm] using Real.add_one_le_exp ((i:ℝ)⁻¹)
  rw [←mul_sum] at h2
  exact h1.trans (add_le_add_right (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) _)

end ErdosGPF
