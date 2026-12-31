module
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section

namespace RLOUpper

noncomputable def binomMass (N j : ℕ) : ℝ :=
  (N.choose j : ℝ) / (2 : ℝ)^N

theorem binomMass_nonneg (N j : ℕ) : 0 ≤ binomMass N j := by
  unfold binomMass
  positivity

theorem binomMass_symm (N j : ℕ) (hj : j ≤ N) :
    binomMass N (N-j) = binomMass N j := by
  simp [binomMass, Nat.choose_symm hj]

theorem binomMass_middle_even (m : ℕ) :
    binomMass (2*m) m ≤ 1 / Real.sqrt ((m : ℝ)+1) := by
  have H : ∀ a : ℕ, ((a : ℝ)+1) * (binomMass (2*a) a)^2 ≤ 1 := by
    intro a
    induction a with
    | zero => norm_num [binomMass]
    | succ a ih =>
      have hr : binomMass (2*(a+1)) (a+1) =
          binomMass (2*a) a * (2*(a:ℝ)+1)/(2*((a:ℝ)+1)) := by
        have h := Nat.succ_mul_centralBinom_succ a
        simp only [Nat.centralBinom_eq_two_mul_choose] at h
        have hc : ((a:ℝ)+1)*((2*(a+1)).choose (a+1):ℝ) =
          2*(2*(a:ℝ)+1)*((2*a).choose a:ℝ) := by exact_mod_cast h
        unfold binomMass
        rw [show 2*(a+1)=2*a+2 by omega, pow_add]
        field_simp
        rw [show 2*a+2=2*(a+1) by omega]
        nlinarith
      rw [hr]
      push_cast
      have ha : 0 ≤ (a:ℝ) := by positivity
      have hd : 0 < 2*((a:ℝ)+1) := by positivity
      have ht : ((a:ℝ)+2)*((2*(a:ℝ)+1)/(2*((a:ℝ)+1)))^2 ≤
          (a:ℝ)+1 := by
        rw [div_pow, ← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < (2*((a:ℝ)+1))^2 by positivity)).2
        nlinarith
      calc
        ((a:ℝ)+1+1) *
          (binomMass (2*a) a * (2*(a:ℝ)+1)/(2*((a:ℝ)+1)))^2
            = (((a:ℝ)+2)*((2*(a:ℝ)+1)/(2*((a:ℝ)+1)))^2) *
                (binomMass (2*a) a)^2 := by ring
        _ ≤ ((a:ℝ)+1)*(binomMass (2*a) a)^2 :=
          mul_le_mul_of_nonneg_right ht (sq_nonneg _)
        _ ≤ 1 := ih
  have hp := binomMass_nonneg (2*m) m
  have hs : 0 < Real.sqrt ((m:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have he := Real.sq_sqrt (show 0 ≤ (m:ℝ)+1 by positivity)
  apply (le_div_iff₀ hs).2
  by_contra! h
  have h1 : 1 < (binomMass (2*m) m * Real.sqrt ((m:ℝ)+1))^2 := by
    nlinarith [sq_nonneg (binomMass (2*m) m * Real.sqrt ((m:ℝ)+1)-1)]
  rw [mul_pow, he] at h1
  nlinarith [H m]

theorem binomMass_even_all (m j : ℕ) :
    binomMass (2*m) j ≤ 1 / Real.sqrt ((m:ℝ)+1) := by
  apply le_trans _ (binomMass_middle_even m)
  unfold binomMass
  gcongr
  exact_mod_cast Nat.choose_le_centralBinom j m

theorem binomMass_uniform (N j : ℕ) (hN:0<N) :
    binomMass N j ≤ 2 / Real.sqrt (N:ℝ) := by
  have help (m : ℕ) (h : N = 2*m ∨ N = 2*m+1) :
      binomMass N j ≤ 1 / Real.sqrt ((m:ℝ)+1) := by
    rcases h with rfl | rfl
    · exact binomMass_even_all m j
    · cases j with
      | zero =>
        have hp : binomMass (2*m+1) 0 = binomMass (2*m) 0 / 2 := by
          simp [binomMass, pow_add]
          ring
        rw [hp]
        exact (div_le_self (binomMass_nonneg _ _) (by norm_num)).trans
            (binomMass_even_all m 0)
      | succ j =>
        have hp : binomMass (2*m+1) (j+1) =
          (binomMass (2*m) j + binomMass (2*m) (j+1))/2 := by
          rw [binomMass, Nat.choose_succ_succ', Nat.cast_add]
          simp only [binomMass, pow_add, pow_one]
          ring
        rw [hp]
        linarith [binomMass_even_all m j, binomMass_even_all m (j+1)]
  let m := N/2
  have hn : N=2*m ∨ N=2*m+1 := by omega
  apply (help m hn).trans
  have hs : Real.sqrt (N:ℝ) ≤ 2 * Real.sqrt ((m:ℝ)+1) := by
    have h : (N:ℝ) ≤ 4*((m:ℝ)+1) := by
      rcases hn with h | h <;> rw [h] <;> push_cast <;>
        nlinarith [show 0≤(m:ℝ) by positivity]
    calc
      Real.sqrt (N:ℝ) ≤ Real.sqrt (4*((m:ℝ)+1)) := Real.sqrt_le_sqrt h
      _ = 2 * Real.sqrt ((m:ℝ)+1) := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]; norm_num
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hm : 0 < Real.sqrt ((m:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hNs := Real.sqrt_pos.2 hN'
  apply (div_le_div_iff₀ hm hNs).2
  simpa using hs

theorem binomMass_step (N j : ℕ) (hj:j<N) :
    binomMass N (j+1) = binomMass N j * ((N:ℝ)-(j:ℝ))/((j:ℝ)+1) := by
  have h := Nat.choose_succ_right_eq N j
  have hc : (N.choose (j+1):ℝ)*((j:ℝ)+1)=
      (N.choose j:ℝ)*((N:ℝ)-(j:ℝ)) := by
    rw [← Nat.cast_sub (Nat.le_of_lt hj)]
    exact_mod_cast h
  unfold binomMass
  field_simp
  nlinarith

theorem binomMass_tail_high (N j : ℕ) (hN:0<N)
    (hj : (N+1)/2 ≤ j) (hjN : j ≤ N) :
    binomMass N j ≤ 2 / Real.sqrt (N:ℝ) *
      Real.exp ((1 - (2*(j:ℝ)-(N:ℝ))^2)/(4*(N:ℝ))) := by
  let c := (N+1)/2
  obtain ⟨d,hd⟩ : ∃ d : ℕ, j=c+d := ⟨j-c, by omega⟩
  subst j
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  induction d with
  | zero =>
    simp only [add_zero]
    have hc : 2*c=N ∨ 2*c=N+1 := by omega
    have hs : (2*(c:ℝ)-(N:ℝ))^2≤1 := by
      rcases hc with h | h
      · have : 2*(c:ℝ)=(N:ℝ) := by exact_mod_cast h
        rw [this]
        norm_num
      · have : 2*(c:ℝ)=(N:ℝ)+1 := by exact_mod_cast h
        rw [this]
        ring_nf
        norm_num
    have hex : 1 ≤ Real.exp ((1-(2*(c:ℝ)-(N:ℝ))^2)/(4*(N:ℝ))) :=
      Real.one_le_exp (div_nonneg (sub_nonneg.mpr hs) (by positivity))
    have hC : 0 ≤ 2 / Real.sqrt (N:ℝ) := by positivity
    calc
      binomMass N c ≤ 2 / Real.sqrt (N:ℝ) := binomMass_uniform N c hN
      _ = (2 / Real.sqrt (N:ℝ))*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hex hC
  | succ d ih =>
    let q := c+d
    have hq : q<N := by omega
    have hq2 : N≤2*q := by omega
    have hq' : (q:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hq
    have hnum : 0 ≤ 2*(q:ℝ)-(N:ℝ)+1 := by
      have hh : (N:ℝ)≤2*(q:ℝ)+1 := by exact_mod_cast (show N≤2*q+1 by omega)
      linarith
    have hratio : ((N:ℝ)-(q:ℝ))/((q:ℝ)+1) ≤
        Real.exp (-(2*(q:ℝ)-(N:ℝ)+1)/(N:ℝ)) := by
      calc
        ((N:ℝ)-(q:ℝ))/((q:ℝ)+1)
            = 1-(2*(q:ℝ)-(N:ℝ)+1)/((q:ℝ)+1) := by
              field_simp
              ring
        _ ≤ 1-(2*(q:ℝ)-(N:ℝ)+1)/(N:ℝ) := by
          exact sub_le_sub_left (div_le_div_of_nonneg_left hnum (by positivity) hq') _
        _ ≤ Real.exp (-(2*(q:ℝ)-(N:ℝ)+1)/(N:ℝ)) := by
          convert Real.add_one_le_exp (-(2*(q:ℝ)-(N:ℝ)+1)/(N:ℝ)) using 1
          ring
    have hprev : binomMass N q ≤ 2 / Real.sqrt (N:ℝ) *
      Real.exp ((1 - (2*(q:ℝ)-(N:ℝ))^2)/(4*(N:ℝ))) :=
      ih (by omega) (by omega)
    have hqnon : 0≤((N:ℝ)-(q:ℝ))/((q:ℝ)+1) :=
      div_nonneg (sub_nonneg.mpr (by linarith [hq'])) (by positivity)
    change binomMass N (q+1) ≤ _
    rw [binomMass_step N q hq]
    rw [show binomMass N q * ((N:ℝ)-(q:ℝ))/((q:ℝ)+1) =
      binomMass N q * (((N:ℝ)-(q:ℝ))/((q:ℝ)+1)) by ring]
    calc
      _ ≤ (2 / Real.sqrt (N:ℝ) * Real.exp ((1-(2*(q:ℝ)-(N:ℝ))^2)/(4*(N:ℝ)))) *
         Real.exp (-(2*(q:ℝ)-(N:ℝ)+1)/(N:ℝ)) :=
        mul_le_mul hprev hratio hqnon (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        simp only [q,Nat.cast_add]
        field_simp
        ring

theorem binomMass_le (N j : ℕ) (hN:0<N) :
    binomMass N j ≤ 2 / Real.sqrt (N:ℝ) *
      Real.exp ((1 - (2*(j:ℝ)-(N:ℝ))^2)/(4*(N:ℝ))) := by
  by_cases hjN : j ≤ N
  · by_cases hj : (N+1)/2 ≤ j
    · exact binomMass_tail_high N j hN hj hjN
    · have hJ : (N+1)/2 ≤ N-j := by omega
      have h := binomMass_tail_high N (N-j) hN hJ (by omega)
      rw [binomMass_symm N j hjN, Nat.cast_sub hjN] at h
      convert h using 3
      ring
  · simp [binomMass, Nat.choose_eq_zero_of_lt (by omega : N<j)]
    positivity

theorem lattice_count (s : Finset ℕ) (a b d c : ℝ)
    (hd : 0<d) (hab:a≤b) (h:∀ j∈s, a≤d*(j:ℝ)+c ∧ d*(j:ℝ)+c≤b) :
    (s.card:ℝ) ≤ (b-a)/d+1 := by
  by_cases hs : s.Nonempty
  · let lo := s.min' hs
    let hi := s.max' hs
    have hlo : lo ∈ s := Finset.min'_mem _ _
    have hhi : hi ∈ s := Finset.max'_mem _ _
    have hle : lo≤hi := s.min'_le _ hhi
    have hsub : s⊆Finset.Icc lo hi := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨s.min'_le _ hj,s.le_max' _ hj⟩
    have hc : s.card ≤ hi+1-lo := by
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hc' : (s.card:ℝ) ≤ (hi:ℝ)+1-(lo:ℝ) := by
      have hh : lo≤hi+1 := by omega
      exact_mod_cast (show s.card ≤ hi+1-lo from hc)
    have hdiff : (hi:ℝ)-(lo:ℝ) ≤ (b-a)/d := by
      apply (le_div_iff₀ hd).2
      linarith [(h lo hlo).1,(h hi hhi).2]
    linarith
  · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]
    positivity

#print axioms lattice_count
#print axioms binomMass_uniform
#print axioms binomMass_le
end RLOUpper
