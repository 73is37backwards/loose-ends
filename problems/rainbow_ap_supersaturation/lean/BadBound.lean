module

public import problems.rainbow_ap_supersaturation.lean.Extraction

@[expose] public section

namespace RainbowAmplification
open Finset
lemma bad_card_le (t M n p : ℕ) (c : ℕ → Fin 3) (i : Fin 3)
    (hp : 0<p) (hci : (colorSet t M c i).card=n) :
    ((bad t M n p c i).card:ℝ)*(n:ℝ)^2 ≤ 16*p*v (colorSet t M c i) p := by
  let A := colorSet t M c i
  have hh : ∀ r∈bad t M n p c i, (n:ℝ)^2≤16*(g A p r)^2 := by
    intro r hr
    obtain ⟨hr',hb⟩ := mem_filter.mp hr
    have hrp := mem_range.mp hr'
    have hb' : (4:ℝ)*p*cnt A p r<3*n := by exact_mod_cast hb
    have hg : g A p r = (p:ℝ)*cnt A p r-n := by
      unfold g
      rw [Nat.mod_eq_of_lt hrp]
      change _ - ((colorSet t M c i).card:ℝ)=_
      rw [hci]
    have hng : (n:ℝ)≤-4*g A p r := by linarith
    have h := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)) hng 2
    nlinarith
  calc
    _ = ∑ r ∈ bad t M n p c i, (n:ℝ)^2 := by simp
    _ ≤ ∑ r ∈ bad t M n p c i, 16*(g A p r)^2 := sum_le_sum hh
    _ ≤ ∑ r ∈ range p, 16*(g A p r)^2 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro x _ _
      positivity
    _ = 16*p*v A p := by
      rw [←mul_sum,v]
      field_simp [show (p:ℝ)≠0 by positivity]

theorem total_bad_le (s : Finset ℕ) (L M k Q n : ℕ)
    (c : ℕ → Fin 3) (hL : 0<L) (hQ : 0<Q) (_hn : 0<n)
    (hci : ∀ i, (colorSet (k*L) M c i).card=n)
    (hs : ∀ p∈s, p.Prime ∧ p≤Q)
    (herr : (s.card:ℝ)^2*((Q:ℝ)^2/L)^k*(2*((Q:ℝ)*n)^2)≤1) :
    (∑ p ∈ s, ∑ i : Fin 3, ((bad (k*L) M n p c i).card:ℝ))*(n:ℝ)^2 ≤
      48*Q*(1+2*(n:ℝ)*M) := by
  have hi : ∀ i : Fin 3, (∑ p ∈ s, ((bad (k*L) M n p c i).card:ℝ))*(n:ℝ)^2 ≤
      16*Q*(1+2*(n:ℝ)*M) := by
    intro i
    let A := colorSet (k*L) M c i
    have hA : A⊆Ico (k*L) M := filter_subset _ _
    have ha : A.card=n := hci i
    have hd := residue_discrepancy s A L M k Q n hL hQ hA (by omega) hs herr
    rw [ha] at hd
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ s, 16*p*v A p := sum_le_sum (fun p hp => bad_card_le (k*L) M n p c i (hs p hp).1.pos (hci i))
      _ ≤ ∑ p ∈ s, 16*Q*v A p := by
        apply sum_le_sum
        intro p hp
        gcongr
        · exact v_nonneg A p
        · exact (hs p hp).2
      _ = 16*Q*(∑ p ∈ s,v A p) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  rw [sum_comm,sum_mul]
  calc
    _ ≤ ∑ i : Fin 3, 16*Q*(1+2*(n:ℝ)*M) := sum_le_sum (fun i _ => hi i)
    _ = _ := by simp [mul_add]; ring

theorem quantitative_amplification (H : finiteRainbowTheorem) (s : Finset ℕ)
    (L M k Q n : ℕ) (c : ℕ → Fin 3) (hL : 0<L) (hQ : 0<Q) (hn : 0<n)
    (hM : M=k*L+3*n)
    (hci : ∀ i, (colorSet (k*L) M c i).card=n)
    (hs : ∀ p∈s, p.Prime ∧ p≤Q ∧ 10*p<3*n)
    (hpq : ∀ p∈s, ∀ q∈s, p≠q → 3*n<p*q)
    (herr : (s.card:ℝ)^2*((Q:ℝ)^2/L)^k*(2*((Q:ℝ)*n)^2)≤1) :
    (∑ p ∈ s, (p:ℝ)) ≤
      ((rainbows (k*L) M c).card:ℝ)+48*Q*(1+2*(n:ℝ)*M)/(n:ℝ)^2 := by
  have hbad := total_bad_le s L M k Q n c hL hQ hn hci
      (fun p hp=>⟨(hs p hp).1,(hs p hp).2.1⟩) herr
  have hgood := good_inject_rainbows H s (k*L) M n c hM
      (fun p hp=>⟨(hs p hp).1,(hs p hp).2.2⟩) hpq
  have hcount : ∑ p ∈ s,p ≤ ∑ p ∈ s, (good (k*L) M n p c).card +
      ∑ p ∈ s, ∑ i : Fin 3, (bad (k*L) M n p c i).card := by
    rw [←sum_add_distrib]
    exact sum_le_sum (fun p _ => good_bad_card (k*L) M n p c)
  have hcount' : (∑ p ∈ s,(p:ℝ)) ≤ ∑ p ∈ s, ((good (k*L) M n p c).card:ℝ) +
      ∑ p ∈ s, ∑ i : Fin 3, ((bad (k*L) M n p c i).card:ℝ) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hcount
    push_cast at hh
    exact hh
  have hgood' : (∑ p ∈ s, ((good (k*L) M n p c).card:ℝ)) ≤ ((rainbows (k*L) M c).card:ℝ) := by
    exact_mod_cast hgood
  have hbad' := (le_div_iff₀ (by positivity : 0<(n:ℝ)^2)).mpr hbad
  linarith
#print axioms quantitative_amplification
end RainbowAmplification
