module

public import problems.erdos_hall_separable_density.lean.SmoothCore
public import problems.erdos_hall_separable_density.lean.FactorGap

@[expose] public section
open scoped BigOperators
open Finset
namespace ErdosHall
noncomputable section

/-- A full smooth part cannot cross a very large gap twice. -/
theorem smooth_gap_card {m n y z : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hi : Interlock m n) (hg : DivisorGap n y z) (hz : y^3 < z) :
    tau (smoothPart m y) = countLe m y ∨
      tau (smoothPart m y) = countLe m y+1 := by
  classical
  rcases hg with ⟨hy,hyz,hyN,hzN,hgap⟩
  obtain ⟨q,hq,huniq⟩ := unique_gap hm hn hi hy hyz hyN hzN hgap
  have hM : smoothPart m y < z := by
    by_contra hb
    obtain ⟨d,e,hd,he,hdy,hde,hez⟩ := smooth_large_two_divisors hy hz
      (by omega : z≤smoothPart m y) (smoothPart_smooth hm y)
    have hdq := huniq d ⟨dvd_trans hd (smoothPart_dvd m y),hdy,by omega⟩
    have heq := huniq e ⟨dvd_trans he (smoothPart_dvd m y),by omega,hez⟩
    omega
  have hlow :
      ((smoothPart m y).divisors.filter (·≤y)) = m.divisors.filter (·≤y) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hdy⟩
      exact ⟨⟨dvd_trans hd (smoothPart_dvd m y),hm.ne'⟩,hdy⟩
    · rintro ⟨⟨hd,_⟩,hdy⟩
      exact ⟨⟨dvd_smoothPart_of_le hm hd hdy,(smoothPart_pos hm y).ne'⟩,hdy⟩
  have hhigh : ((smoothPart m y).divisors.filter (fun d => ¬ d≤y)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro d hd e he
    obtain ⟨hd',hdy⟩ := mem_filter.mp hd
    obtain ⟨he',hey⟩ := mem_filter.mp he
    have hdM : d∣smoothPart m y := Nat.dvd_of_mem_divisors hd'
    have heM : e∣smoothPart m y := Nat.dvd_of_mem_divisors he'
    have hdle := Nat.le_of_dvd (smoothPart_pos hm y) hdM
    have hele := Nat.le_of_dvd (smoothPart_pos hm y) heM
    have Hd := huniq d ⟨dvd_trans hdM (smoothPart_dvd m y),by omega,by omega⟩
    have He := huniq e ⟨dvd_trans heM (smoothPart_dvd m y),by omega,by omega⟩
    omega
  have h := Finset.card_filter_add_card_filter_not
    (s:=(smoothPart m y).divisors) (fun d => d≤y)
  rw [hlow] at h
  change countLe m y + _ = tau (smoothPart m y) at h
  omega

theorem smoothPart_tau_odd {m : ℕ} (hm : 0<m) (hO : Odd (tau m)) (y : ℕ) :
    Odd (tau (smoothPart m y)) := by
  by_contra h
  have he : Even (tau (smoothPart m y)) := Nat.not_odd_iff_even.mp h
  have H := dvd_trans (even_iff_two_dvd.mp he) (smoothPart_card_dvd hm y)
  have hE : Even (tau m) := even_iff_two_dvd.mpr H
  rcases hE with ⟨u,hu⟩
  rcases hO with ⟨v,hv⟩
  omega

theorem odd_smooth_gap_card {m n y z : ℕ} (hm : 0<m) (hn : 0<n)
    (hi : Interlock m n) (hg : DivisorGap n y z) (hz : y^3<z) (hO : Odd (tau m)) :
    tau (smoothPart m y) = if Even (countLe m y) then countLe m y+1 else countLe m y := by
  have H := smooth_gap_card hm hn hi hg hz
  have h := smoothPart_tau_odd hm hO y
  by_cases he : Even (countLe m y)
  · simp only [he, ite_true]
    rcases H with H|H
    · exfalso
      rcases he with ⟨r,hr⟩
      rcases h with ⟨s,hs⟩
      omega
    · exact H
  · simp only [he, ite_false]
    rcases H with H|H
    · exact H
    · have hodd : Odd (countLe m y) := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨r,hr⟩
      rcases h with ⟨s,hs⟩
      omega

theorem countLe_le_tau (n y : ℕ) : countLe n y ≤ tau n := by
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem unequal_tau_impossible {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (hi : Interlock m n) (hDG : DoubleGap n) : tau m=tau n := by
  rcases hDG with ⟨a,p,R,g1,g2,hbig1,hbig2,hk,hke,hk2,hnEven⟩
  have hτ : 4 ≤ tau n := le_trans hk (countLe_le_tau n a)
  have hnest : tau (smoothPart m a) ∣ tau (smoothPart m (a*p)) := by
    apply smoothPart_card_nested_dvd hm
    have hp : 1≤p := by omega
    simpa using Nat.mul_le_mul_left a hp
  rcases tau_cases hm hn hi hτ with he|hsmall|hlarge
  · exact he
  · exfalso
    have hmOdd : Odd (tau m) := by
      rcases hnEven with ⟨u,hu⟩
      exact ⟨u-1, by omega⟩
    have h1 := countLe_of_tau_smaller hm hn hi hτ g1.2.2.1 g1.1 hsmall
    have h2 := countLe_of_tau_smaller hm hn hi hτ g2.2.2.1 g2.1 hsmall
    have h1O : ¬ Even (countLe m a) := by
      rintro ⟨s,hs⟩
      rcases hke with ⟨t,ht⟩
      omega
    have h2O : ¬ Even (countLe m (a*p)) := by
      rintro ⟨s,hs⟩
      omega
    rw [odd_smooth_gap_card hm hn hi g1 hbig1 hmOdd,
        odd_smooth_gap_card hm hn hi g2 hbig2 hmOdd,
        ite_eq_right h1O, ite_eq_right h2O] at hnest
    have hD : countLe m a ∣ 1 := by
      have Hd : countLe m a ∣ countLe m (a*p) - 2*countLe m a :=
        Nat.dvd_sub hnest (Nat.dvd_mul_left _ _)
      convert Hd using 1
      omega
    have he := Nat.dvd_one.mp hD
    omega
  · exfalso
    have hmOdd : Odd (tau m) := by
      rcases hnEven with ⟨u,hu⟩
      exact ⟨u,by omega⟩
    have h1 := countLe_of_tau_larger hm hn hi hτ g1.2.2.1 g1.1 hlarge
    have h2 := countLe_of_tau_larger hm hn hi hτ g2.2.2.1 g2.1 hlarge
    have h1E : Even (countLe m a) := h1.symm ▸ hke
    have h2E : Even (countLe m (a*p)) := ⟨countLe n a,by omega⟩
    rw [odd_smooth_gap_card hm hn hi g1 hbig1 hmOdd,
        odd_smooth_gap_card hm hn hi g2 hbig2 hmOdd,
        ite_eq_left h1E, ite_eq_left h2E] at hnest
    have hD : countLe m a+1 ∣ 1 := by
      have Hd : countLe m a+1 ∣ 2*(countLe m a+1)-(countLe m (a*p)+1) :=
        Nat.dvd_sub (Nat.dvd_mul_left _ _) hnest
      convert Hd using 1
      omega
    have he := Nat.dvd_one.mp hD
    omega

end
end ErdosHall
