module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Defs
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators
open Filter Asymptotics
noncomputable section

/-- Count the h-subsets of an initial segment by their sums. -/
private lemma choose_bound_of_log_reps (h : ℕ) (X : Set ℕ) (K : ℝ)
    (hK : 0 < K) (hu : ∀ n : ℕ, ((reps h X n).card : ℝ) ≤
      K*(1+Real.log ((n : ℝ)+1))) (n : ℕ) :
    (((initialSegment X n).card.choose h : ℕ) : ℝ) ≤
      ((h : ℝ)*n+1)*K*(1+Real.log ((h : ℝ)*n+1)) := by
  classical
  let T := Finset.range (h*n+1)
  let P := (initialSegment X n).powersetCard h
  let f : Finset ℕ → ℕ := fun t => ∑ a ∈ t, a
  have hmaps : Set.MapsTo f (P : Set _) (T : Set _) := by
    intro t ht
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp ht
    have H : ∑ a ∈ t, a ≤ ∑ _a ∈ t, n := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := hsub ha
      simp only [initialSegment, Finset.mem_filter, Finset.mem_range] at ha'
      exact Nat.le_of_lt_succ ha'.1
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at H
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le H)
  have hcount := Finset.card_eq_sum_card_fiberwise hmaps
  have hcount' : (P.card : ℝ) = ∑ m ∈ T, ((P.filter (fun t => f t = m)).card : ℝ) := by
    exact_mod_cast hcount
  have hbound (m : ℕ) (hm : m ∈ T) :
      ((P.filter (fun t => f t = m)).card : ℝ) ≤ K*(1+Real.log ((h : ℝ)*n+1)) := by
    have hsub : P.filter (fun t => f t = m) ⊆ reps h X m := by
      intro t ht
      obtain ⟨htP,htF⟩ := Finset.mem_filter.mp ht
      obtain ⟨htSub,htCard⟩ := Finset.mem_powersetCard.mp htP
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_,htCard⟩,htF⟩
      intro a ha
      have hA := htSub ha
      have haE : a ∈ X := (Finset.mem_filter.mp hA).2
      have ham : a ≤ m := by
        rw [← htF]
        exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ham),haE⟩
    have hfc : ((P.filter (fun t => f t = m)).card : ℝ) ≤ (reps h X m).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hm' : (m : ℝ) ≤ (h : ℝ)*n := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hlog := Real.log_le_log (by positivity : 0 < (m : ℝ)+1) (by linarith : (m : ℝ)+1 ≤ (h : ℝ)*n+1)
    exact hfc.trans ((hu m).trans (mul_le_mul_of_nonneg_left (by linarith) hK.le))
  calc
    (((initialSegment X n).card.choose h : ℕ) : ℝ) = P.card := by
      rw [Finset.card_powersetCard]
    _ = ∑ m ∈ T, ((P.filter (fun t => f t = m)).card : ℝ) := hcount'
    _ ≤ ∑ _m ∈ T, K*(1+Real.log ((h : ℝ)*n+1)) := Finset.sum_le_sum hbound
    _ = ((h : ℝ)*n+1)*K*(1+Real.log ((h : ℝ)*n+1)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      push_cast
      ring

private lemma power_bound_of_log_reps (h : ℕ) (X : Set ℕ) (K : ℝ)
    (hK : 0 < K) (hu : ∀ n : ℕ, ((reps h X n).card : ℝ) ≤
      K*(1+Real.log ((n : ℝ)+1))) (C : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      ((initialSegment X n).card + C : ℝ)^h ≤
        D*n*(1+Real.log ((h : ℝ)*n+1)) := by
  let D : ℝ := 2^h * h.factorial * (h+1) * K + (2*(h+C : ℝ))^h
  have hfact : 0 < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro n hn
  let m := (initialSegment X n).card
  let L : ℝ := 1+Real.log ((h : ℝ)*n+1)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    have : 0 ≤ Real.log ((h : ℝ)*n+1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
    dsimp [L]; linarith
  have hLn : 1 ≤ (n : ℝ)*L := by
    nlinarith
  have hM : (h : ℝ)*n+1 ≤ (h+1 : ℝ)*n := by nlinarith
  by_cases hm : 2*h+C ≤ m
  · have hh : h ≤ m+1 := by omega
    have hm' : (2*h+C : ℝ) ≤ m := by exact_mod_cast hm
    have H1 : (m+C : ℝ) ≤ 2*((m+1-h : ℕ) : ℝ) := by
      rw [Nat.cast_sub hh]
      push_cast
      linarith
    have H2 := pow_le_pow_left₀ (by positivity : 0 ≤ (m+C : ℝ)) H1 h
    rw [mul_pow] at H2
    have H3 : (((m+1-h : ℕ) : ℝ)^h)/(h.factorial : ℝ) ≤ (m.choose h : ℝ) :=
      Nat.pow_le_choose h m
    have H4 := (div_le_iff₀ hfact).mp H3
    have H5 : (m.choose h : ℝ) ≤ ((h : ℝ)*n+1)*K*L :=
      choose_bound_of_log_reps h X K hK hu n
    have H6 : (((m+1-h : ℕ) : ℝ)^h) ≤ (h.factorial : ℝ)*((h+1 : ℝ)*n)*K*L := by
      calc
        _ ≤ (m.choose h : ℝ)*(h.factorial : ℝ) := H4
        _ ≤ (((h : ℝ)*n+1)*K*L) * h.factorial := mul_le_mul_of_nonneg_right H5 hfact.le
        _ ≤ (((h+1 : ℝ)*n)*K*L) * h.factorial := by
          gcongr
        _ = _ := by ring
    calc
      (m+C : ℝ)^h ≤ 2^h * (((m+1-h : ℕ) : ℝ)^h) := H2
      _ ≤ 2^h * ((h.factorial : ℝ)*((h+1 : ℝ)*n)*K*L) :=
        mul_le_mul_of_nonneg_left H6 (by positivity)
      _ = (2^h*h.factorial*(h+1)*K : ℝ)*n*L := by ring
      _ ≤ D*n*L := by
        gcongr
        dsimp [D]
        exact le_add_of_nonneg_right (by positivity)
  · have hm' : (m : ℝ) ≤ 2*h+C := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hm))
    have H1 : (m+C : ℝ) ≤ 2*(h+C : ℝ) := by linarith
    have H2 := pow_le_pow_left₀ (by positivity : 0 ≤ (m+C : ℝ)) H1 h
    calc
      (m+C : ℝ)^h ≤ (2*(h+C : ℝ))^h := H2
      _ ≤ D := by dsimp [D]; exact le_add_of_nonneg_left (by positivity)
      _ ≤ D*n*L := by
        rw [mul_assoc]
        nlinarith

/-- A logarithmic upper bound on the number of strict h-term representations
implies the sparsity condition required for the finite packet argument. -/
theorem sparsity_of_log_reps (h : ℕ) (X : Set ℕ) (hh : 2 ≤ h)
    (hu : ∃ K : ℝ, 0<K ∧ ∀ n : ℕ,
      ((reps h X n).card : ℝ) ≤ K*(1+Real.log ((n : ℝ)+1))) :
    ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
      ((initialSegment X n).card + C : ℝ)^(h-1) ≤ ε*n := by
  obtain ⟨K,hK,hU⟩ := hu
  intro C ε he
  obtain ⟨D,hD,hbound⟩ := power_bound_of_log_reps h X K hK hU C
  let B : ℝ := ε^h / ((2*D)^(h-1)*(h+1))
  have hB : 0 < B := by dsimp [B]; positivity
  have H := (isLittleO_iff.mp (Real.isLittleO_pow_log_id_atTop (n:=h-1))) hB
  obtain ⟨Y,hY⟩ := eventually_atTop.mp H
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max Y (Real.exp 1)) 1)
  refine ⟨N,?_⟩
  intro n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by
    exact (le_max_right _ _).trans (hN.le.trans hn')
  have hn1nat : 1 ≤ n := by exact_mod_cast hn1
  let x : ℝ := (h : ℝ)*n+1
  have hxn : (n : ℝ) ≤ x := by
    have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    dsimp [x]; nlinarith
  have hxY : Y ≤ x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hN.le.trans (hn'.trans hxn)))
  have hxex : Real.exp 1 ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (hN.le.trans (hn'.trans hxn)))
  have hx1 : 1 ≤ x := hn1.trans hxn
  have hlog : 1 ≤ Real.log x := by
    have H' := Real.log_le_log (Real.exp_pos 1) hxex
    simpa only [Real.log_exp] using H'
  have hsmall := hY x hxY
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log x) _),
    abs_of_nonneg (by linarith : 0 ≤ x)] at hsmall
  have hxb : x ≤ (h+1 : ℝ)*n := by dsimp [x]; nlinarith
  have hsm : (2*D)^(h-1)*(Real.log x)^(h-1) ≤ ε^h*n := by
    have H' : (2*D)^(h-1)*(Real.log x)^(h-1) ≤ (2*D)^(h-1)*(B*((h+1 : ℝ)*n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hsmall.trans (mul_le_mul_of_nonneg_left hxb hB.le)
    have hNZ : (2*D)^(h-1)*(h+1 : ℝ) ≠ 0 := by positivity
    convert H' using 1
    dsimp [B]
    field_simp
  let z : ℝ := (initialSegment X n).card+C
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hb : z^h ≤ 2*D*n*Real.log x := by
    calc
      z^h ≤ D*n*(1+Real.log x) := hbound n hn1nat
      _ ≤ D*n*(2*Real.log x) := by gcongr; linarith
      _ = _ := by ring
  have hp := pow_le_pow_left₀ (pow_nonneg hz _) hb (h-1)
  apply (pow_le_pow_iff_left₀ (pow_nonneg hz _) (mul_nonneg he.le (Nat.cast_nonneg n)) (by omega : h ≠ 0)).mp
  calc
    (z^(h-1))^h = (z^h)^(h-1) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2*D*n*Real.log x)^(h-1) := hp
    _ = (n : ℝ)^(h-1)*((2*D)^(h-1)*(Real.log x)^(h-1)) := by simp only [mul_pow]; ring
    _ ≤ (n : ℝ)^(h-1)*(ε^h*n) := mul_le_mul_of_nonneg_left hsm (by positivity)
    _ = (ε*n)^h := by
      have H' : (n : ℝ)^(h-1)*(n : ℝ) = n^h := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [mul_pow, mul_comm (ε^h), ← H']
      ring

end
end SquarefreeOscillation
