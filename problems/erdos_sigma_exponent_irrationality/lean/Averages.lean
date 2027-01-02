module
public import problems.erdos_sigma_exponent_irrationality.lean.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section

namespace ErdosSigmaExponent
open Finset

def apTargets (M r j K : ℕ) : Finset ℕ :=
  (range K).image (fun i => r + M * i + j)

def apPreimages (M r j K : ℕ) : Finset ℕ :=
  (range (r + M*K + j)).filter (fun n => expn n ∈ apTargets M r j K)

private theorem target_le {M r j K i : ℕ} (hi : i < K) :
    r + M*i + j ≤ r + M*K + j := by
  have := Nat.mul_le_mul_left M (Nat.le_of_lt hi)
  omega

private theorem ap_injective {M : ℕ} (hM : 0 < M) (r j : ℕ) :
    Function.Injective (fun i : ℕ => r + M*i + j) := by
  intro a b hab
  change r + M*a + j = r + M*b + j at hab
  have he : M*a = M*b := by omega
  exact Nat.eq_of_mul_eq_mul_left hM he

theorem sum_coeff_ap {M : ℕ} (hM : 0 < M) (r j K : ℕ) :
    ∑ i ∈ range K, coeff (r + M*i + j) = (apPreimages M r j K).card := by
  have he : ∀ k ∈ apTargets M r j K,
      (range k).filter (fun n => expn n = k) =
        (range (r+M*K+j)).filter (fun n => expn n = k) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hb := target_le (M:=M) (r:=r) (j:=j) (mem_range.mp hi)
    ext n; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hn, he⟩; exact ⟨lt_of_lt_of_le hn hb, he⟩
    · rintro ⟨_, he⟩; exact ⟨by rw [← he]; exact index_lt_expn n, he⟩
  calc
    ∑ i ∈ range K, coeff (r + M*i + j) = ∑ k ∈ apTargets M r j K, coeff k := by
      unfold apTargets
      rw [sum_image (fun a _ b _ hab => ap_injective hM r j hab)]
    _ = ∑ k ∈ apTargets M r j K,
        ((range (r+M*K+j)).filter (fun n => expn n = k)).card := by
      apply sum_congr rfl
      intro k hk; rw [coeff, he k hk]
    _ = (apPreimages M r j K).card := by
      unfold apPreimages
      exact sum_card_fiberwise_eq_card_filter _ _ _

theorem sum_coeff_ap_crude {M : ℕ} (hM : 0 < M) (r j K : ℕ) :
    ∑ i ∈ range K, coeff (r + M*i + j) ≤ r+M*K+j := by
  rw [sum_coeff_ap hM]
  unfold apPreimages
  exact (card_filter_le _ _).trans_eq (card_range _)

/-- Cardinal bound for good preimages in a single residue class. -/
private theorem good_count {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (r j K : ℕ)
    (hg : ∀ n : ℕ, (n+1) % M = (r+j) % M → D*(n+1) ≤ expn n) :
    ((apPreimages M r j K).filter (fun n => M ∣ sig (n+1))).card ≤
      (r+M*K+j)/(D*M)+1 := by
  let S := (apPreimages M r j K).filter (fun n => M ∣ sig (n+1))
  have member_data : ∀ n ∈ S, (n+1) % M = (r+j) % M ∧ D*(n+1) ≤ r+M*K+j := by
    intro n hn
    have hd := (mem_filter.mp hn).2
    obtain ⟨i, hi, hei⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hn).1).2
    have he := target_le (M:=M) (r:=r) (j:=j) (mem_range.mp hi)
    have hmod : (n+1) % M = (r+j) % M := by
      have hd' := Nat.mod_eq_zero_of_dvd hd
      have h1 : expn n % M = (n+1) % M := by
        unfold expn
        simp [Nat.add_mod (n+1) (sig (n+1)) M, hd']
      rw [← h1, ← hei]
      rw [show r+M*i+j = (r+j)+M*i by omega]
      simp
    exact ⟨hmod, (hg n hmod).trans (hei ▸ he)⟩
  refine card_le_card_of_injOn (fun n : ℕ => (n+1)/M) ?_ ?_ |>.trans_eq (card_range _)
  · intro n hn
    change (n+1)/M ∈ range ((r+M*K+j)/(D*M)+1)
    rw [mem_range]
    have hnd := (member_data n hn).2
    have hDm : 0 < D*M := Nat.mul_pos hD hM
    have hh : ((n+1)/M)*(D*M) ≤ r+M*K+j := by
      calc
        ((n+1)/M)*(D*M) = D*(((n+1)/M)*M) := by ring
        _ ≤ D*(n+1) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ _ := hnd
    exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hDm).2 hh)
  · intro a ha b hb hab
    change (a+1)/M = (b+1)/M at hab
    have ham := (member_data a ha).1
    have hbm := (member_data b hb).1
    have ha' := Nat.mod_add_div (a+1) M
    have hb' := Nat.mod_add_div (b+1) M
    rw [ham, hab] at ha'
    rw [hbm] at hb'
    omega

/-- Finite AP averaging from the published density-one divisibility lemma.
For any fixed j, and a fixed residue class where D*n ≤ n+sigma(n),
its mean exponent multiplicity is eventually at most 1/D + epsilon. -/
theorem sum_coeff_ap_eventually (hdiv : SigmaDivisibility) {M D : ℕ}
    (hM : 0 < M) (hD : 0 < D) (r j : ℕ)
    (hg : ∀ n : ℕ, (n+1) % M = (r+j) % M → D*(n+1) ≤ expn n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      (∑ i ∈ range K, (coeff (r+M*i+j) : ℝ)) ≤ ((D:ℝ)⁻¹ + ε)*K := by
  let C : ℝ := M+r+j+1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := hdiv M hM (ε/(2*C)) (by positivity)
  let A : ℝ := ((r:ℝ)+j)/((D:ℝ)*M)+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N', hN'⟩ := exists_nat_ge (2*A/ε)
  refine ⟨max (max N N') 1, ?_⟩
  intro K hK
  have hKN : N ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKN' : N' ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK1 : 1 ≤ K := (le_max_right _ _).trans hK
  let B := r+M*K+j
  have hKB : K ≤ B := by
    dsimp [B]
    have hh := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hM)
    simp at hh; omega
  have hB : (B:ℝ) ≤ C*K := by
    dsimp [B, C]
    push_cast
    have hkr : (1:ℝ) ≤ K := by exact_mod_cast hK1
    have hr : (0:ℝ) ≤ r := by positivity
    have hj : (0:ℝ) ≤ j := by positivity
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hkr), mul_nonneg hj (sub_nonneg.mpr hkr)]
  have hbad := hN B (hKN.trans hKB)
  have hbad' : (((apPreimages M r j K).filter (fun n => ¬ M ∣ sig (n+1))).card : ℝ)
      ≤ ε/2*K := by
    have hsubset : (apPreimages M r j K).filter (fun n => ¬ M ∣ sig (n+1)) ⊆
        (range B).filter (fun n => ¬ M ∣ sig (n+1)) := by
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    calc
      _ ≤ (((range B).filter (fun n => ¬ M ∣ sig (n+1))).card : ℝ) := by
        exact_mod_cast card_le_card hsubset
      _ ≤ (ε/(2*C))*(B:ℝ) := hbad
      _ ≤ (ε/(2*C))*(C*K) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = ε/2*K := by field_simp [ne_of_gt hC]
  have hgood := good_count hM hD r j K hg
  have hgood' : (((apPreimages M r j K).filter (fun n => M ∣ sig (n+1))).card : ℝ)
      ≤ ((D:ℝ)⁻¹)*K + A := by
    have hD' : (0:ℝ) < D := by exact_mod_cast hD
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    have hDM : (0:ℝ) < (D:ℝ)*M := mul_pos hD' hM'
    have hdvd : ((B/(D*M) : ℕ):ℝ) ≤ (B:ℝ)/((D:ℝ)*M) := by
      apply (le_div_iff₀ hDM).2
      exact_mod_cast Nat.div_mul_le_self B (D*M)
    have hg' : (((apPreimages M r j K).filter (fun n => M ∣ sig (n+1))).card : ℝ)
        ≤ ((B/(D*M):ℕ):ℝ)+1 := by exact_mod_cast hgood
    calc
      _ ≤ ((B/(D*M):ℕ):ℝ)+1 := hg'
      _ ≤ (B:ℝ)/((D:ℝ)*M)+1 := by linarith
      _ = ((D:ℝ)⁻¹)*K + A := by
        dsimp [B, A]; push_cast
        field_simp [ne_of_gt hD', ne_of_gt hM']; ring
  have hA' : A ≤ ε/2*K := by
    have hh : 2*A/ε ≤ (K:ℝ) := hN'.trans (by exact_mod_cast hKN')
    have := (div_le_iff₀ hε).1 hh
    nlinarith
  have hp := card_filter_add_card_filter_not (s:=apPreimages M r j K) (fun n => M ∣ sig (n+1))
  rw [← Nat.cast_sum, sum_coeff_ap hM, ← hp, Nat.cast_add]
  linarith

end ErdosSigmaExponent
