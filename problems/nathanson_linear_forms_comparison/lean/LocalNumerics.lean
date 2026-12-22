module

public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace NathansonComparison
noncomputable section

/-- The probability choice is a rational Bernoulli parameter: floor(p^(1/h))/p. -/
theorem root_mean_bounds {h p : ℕ} (hh : 3≤h) (hp : 0<p) :
    let q : ℝ := (Nat.nthRoot h p : ℝ)/(p:ℝ)
    1/(2:ℝ)^h ≤ (p:ℝ)^(h-1)*q^h ∧ (p:ℝ)^(h-1)*q^h≤1 := by
  let m := Nat.nthRoot h p
  let q : ℝ := (m:ℝ)/(p:ℝ)
  change 1/(2:ℝ)^h ≤ (p:ℝ)^(h-1)*q^h ∧ (p:ℝ)^(h-1)*q^h≤1
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have hm : 1≤m := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using (show 1≤p by omega))
  have huv : m^h≤p := Nat.pow_nthRoot_le (.inl (by omega))
  have hlv : p<(m+1)^h := Nat.lt_pow_nthRoot_add_one (by omega) p
  have hlv' : p ≤ (2*m)^h := hlv.le.trans (Nat.pow_le_pow_left (by omega) _)
  have H : (p:ℝ)^(h-1)*q^h=(m:ℝ)^h/(p:ℝ) := by
    dsimp [q]
    rw [div_pow]
    have he : (p:ℝ)^h=(p:ℝ)^(h-1)*(p:ℝ) := by rw [←pow_succ]; congr 1; omega
    rw [he]
    field_simp

  rw [H]
  constructor
  · have hL : (p:ℝ) ≤ (2:ℝ)^h*(m:ℝ)^h := by exact_mod_cast (show p≤2^h*m^h from by simpa [mul_pow] using hlv')
    apply (div_le_div_iff₀ (by positivity) hp0).2
    simpa [one_mul,mul_comm] using hL
  · apply (div_le_iff₀ hp0).2
    simpa only [one_mul] using (show (m:ℝ)^h ≤ (p:ℝ) by exact_mod_cast huv)

/-- If the root is at least M, every positive overlap contributes at most C/M. -/
theorem overlap_term_bound {h p s : ℕ} (hh : 3≤h) (hp : 0<p) (hs : 0<s) (hsh : s<h) :
    let m := Nat.nthRoot h p
    let q : ℝ := (m:ℝ)/(p:ℝ)
    (p:ℝ)^(2*h-s-2)*q^(2*h-s) ≤ 1/(m:ℝ) := by
  let m := Nat.nthRoot h p
  let q : ℝ := (m:ℝ)/(p:ℝ)
  let v := 2*h-s
  change (p:ℝ)^(v-2)*q^v≤1/(m:ℝ)
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have hm : 1≤m := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using (show 1≤p by omega))
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have huv : m^h≤p := Nat.pow_nthRoot_le (.inl (by omega))
  have hpow : m^v*m≤p^2 := by
    rw [←pow_succ]
    calc
      m^(v+1) ≤ m^(2*h) := Nat.pow_le_pow_right (by omega) (by dsimp [v]; omega)
      _ = (m^h)^2 := by rw [←pow_mul]; congr 1; omega
      _ ≤ p^2 := Nat.pow_le_pow_left huv _
  have H : (p:ℝ)^(v-2)*q^v=(m:ℝ)^v/(p:ℝ)^2 := by
    dsimp [q]
    rw [div_pow]
    have he : (p:ℝ)^v=(p:ℝ)^(v-2)*(p:ℝ)^2 := by rw [←pow_add]; congr 1; dsimp [v]; omega
    rw [he]
    field_simp
  rw [H]
  apply (div_le_div_iff₀ (by positivity) hm0).2
  simpa only [one_mul] using (show (m:ℝ)^v*(m:ℝ)≤(p:ℝ)^2 by exact_mod_cast hpow)

/-- Explicit numerical threshold for all the local first- and second-moment estimates. -/
theorem local_root_threshold (h : ℕ) (hh : 3≤h) :
    ∃ B : ℕ, ∀ p : ℕ, B≤p →
      let m := Nat.nthRoot h p
      let q : ℝ := (m:ℝ)/(p:ℝ)
      0<p ∧ 0≤q ∧ q≤1 ∧
      1/(2:ℝ)^h ≤ (p:ℝ)^(h-1)*q^h ∧ (p:ℝ)^(h-1)*q^h≤1 ∧
      (∀ U : ℕ,U≤4*h*h → (p:ℝ)^(h-1)/2 ≥ ((h*h+h*U)*p^(h-2):ℕ)) ∧
      (∑ s ∈ Ico 1 h, ((2*h)^(2*h):ℕ)*(p:ℝ)^(2*h-s-2)*q^(2*h-s))≤1 := by
  let C := (2*h)^(2*h)
  let M := h*C
  refine ⟨max 1 (max (2*(h*h+h*(4*h*h))) (M^h)),?_⟩
  intro p hp
  let m := Nat.nthRoot h p
  let q : ℝ := (m:ℝ)/(p:ℝ)
  have hp1 : 1≤p := le_trans (le_max_left _ _) hp
  have hp0 : 0<p := by omega
  have hp0' : (0:ℝ)<p := by exact_mod_cast hp0
  have hM : M^h≤p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hN : 2*(h*h+h*(4*h*h))≤p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hmM : M≤m := (Nat.le_nthRoot_iff (by omega)).2 hM
  have hC : 0<C := by dsimp [C]; positivity
  have hM0 : 0<M := by dsimp [M]; positivity
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hmle : m≤p := by
    calc
      m = m^1 := (pow_one m).symm
      _ ≤ m^h := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ p := Nat.pow_nthRoot_le (.inl (by omega))
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := by dsimp [q]; apply (div_le_iff₀ hp0').2; simpa using (show (m:ℝ)≤p by exact_mod_cast hmle)
  have ⟨hml,hmu⟩ := root_mean_bounds hh hp0
  refine ⟨hp0,hq,hq1,hml,hmu,?_,?_⟩
  · intro U hU
    have H : 2*(h*h+h*U)≤p := (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _)).trans hN
    have HE : (p:ℝ)^(h-1)=(p:ℝ)^(h-2)*(p:ℝ) := by rw [←pow_succ]; congr 1; omega
    push_cast
    rw [HE]
    have H' : (2:ℝ)*((h:ℝ)*h+h*U)≤p := by exact_mod_cast H
    have H'' := mul_le_mul_of_nonneg_right H' (pow_nonneg hp0'.le (h-2))
    linarith
  · change (∑ s ∈ Ico 1 h, (C:ℝ)*(p:ℝ)^(2*h-s-2)*q^(2*h-s))≤1
    calc
      _ ≤ ∑ s ∈ Ico 1 h,(C:ℝ)/(m:ℝ) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨hs1,hsh⟩ := mem_Ico.mp hs
        have H := overlap_term_bound hh hp0 (by omega : 0<s) hsh
        rw [mul_assoc, ←mul_one_div]
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
      _ = ((h-1:ℕ):ℝ)*((C:ℝ)/(m:ℝ)) := by simp
      _ ≤ (h:ℝ)*((C:ℝ)/(m:ℝ)) := by gcongr; exact_mod_cast Nat.sub_le h 1
      _ ≤ 1 := by
        rw [←mul_div_assoc]
        apply (div_le_iff₀ hm0).2
        simpa [one_mul, M, Nat.cast_mul] using (show (M:ℝ)≤m by exact_mod_cast hmM)

#print axioms local_root_threshold
end
end NathansonComparison
