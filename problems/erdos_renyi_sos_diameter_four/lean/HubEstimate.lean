module
public import problems.erdos_renyi_sos_diameter_four.lean.HubCounting
@[expose] public section

namespace ERSDiameterFour
open Finset SimpleGraph
variable {W : Type*} [Fintype W]

/-- The quantitative core estimate. D is the real cube root of the degree cap.
Every leaf parent pair is adjacent or has a common midpoint; a hub with p
parents in its neighborhood forces at least p−1 surplus edges. -/
theorem hub_lower_param [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : Finset W) (k r : ℕ) (D : ℝ)
    (hk : 60 ≤ k) (hD : 1 ≤ D) (hDcube : D^3 = (k:ℝ))
    (hmin : ∀ v, 2 ≤ H.degree v)
    (hrank : ecard H+1 = Fintype.card W+r)
    (hE : ecard H ≤ 31*k) (hq : k ≤ S.card+30)
    (hclose : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      H.Adj s t ∨ ∃ w, H.Adj s w ∧ H.Adj t w)
    (hfar : ∀ h, (H.neighborFinset h ∩ S).card ≤ r+1) :
    (k:ℝ) ≤ (r:ℝ)+1+500*D^2 := by
  classical
  let B := hubs H D
  let d : W → ℕ := fun s => ((H.neighborFinset s) ∩ B).card
  let S₀ := S.filter (fun s => d s = 0)
  let S₁ := S.filter (fun s => d s = 1)
  let Q : ℝ := ∑ s ∈ S, ((badPartners H S B s).card:ℝ)
  have hDpos : 0 < D := by linarith
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hkR : (60:ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (k:ℝ) ≤ (S.card:ℝ)+30 := by exact_mod_cast hq
  have hER : (ecard H:ℝ) ≤ 31*(k:ℝ) := by exact_mod_cast hE
  have hDleD2 : D ≤ D^2 := by nlinarith [mul_nonneg hDpos.le (sub_nonneg.mpr hD)]
  have hD2 : 1 ≤ D^2 := hD.trans hDleD2
  have hBmass : (B.card:ℝ)*D ≤ 2*(ecard H:ℝ) := by
    calc
      _ = ∑ _b ∈ B, D := by simp [nsmul_eq_mul]
      _ ≤ ∑ b ∈ B, (H.degree b:ℝ) := sum_le_sum (fun b hb => (mem_hubs_iff H D b).1 hb)
      _ ≤ ∑ b : W, (H.degree b:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = _ := sum_degree_real H
  have hBcard : (B.card:ℝ) ≤ 62*D^2 := by
    apply (mul_le_mul_iff_left₀ hDpos).mp
    calc
      (B.card:ℝ)*D ≤ 2*(ecard H:ℝ) := hBmass
      _ ≤ 62*(k:ℝ) := by linarith
      _ = (62*D^2)*D := by rw [← hDcube]; ring
  have hQ : Q ≤ 62*(k:ℝ)*(1+D) := by
    calc
      Q ≤ (1+D)*2*(ecard H:ℝ) := bad_total_bound H S D hDpos.le hclose
      _ ≤ (1+D)*2*(31*(k:ℝ)) := by gcongr
      _ = _ := by ring
  have hS0row (s : W) (hs : s ∈ S₀) :
      (badPartners H S B s).card = S.card-1 := by
    have hsS : s ∈ S := (mem_filter.mp hs).1
    have hzero : d s = 0 := (mem_filter.mp hs).2
    rw [bad_row_zero_hub H S B s hzero, card_erase_of_mem hsS]
  have hSpos : 1 ≤ S.card := by omega
  have hS0mass : (S₀.card:ℝ)*((S.card:ℝ)-1) ≤ Q := by
    have hS0rowR (s : W) (hs : s ∈ S₀) :
        ((badPartners H S B s).card:ℝ) = (S.card:ℝ)-1 := by
      rw [hS0row s hs, Nat.cast_sub hSpos]
      norm_num
    calc
      _ = ∑ _s ∈ S₀, ((S.card:ℝ)-1) := by simp [nsmul_eq_mul, mul_sub]
      _ = ∑ s ∈ S₀, ((badPartners H S B s).card:ℝ) :=
        sum_congr rfl (fun s hs => (hS0rowR s hs).symm)
      _ ≤ Q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hqthird : (k:ℝ)/3 ≤ (S.card:ℝ)-1 := by linarith
  have hS0card : (S₀.card:ℝ) ≤ 372*D := by
    have hh : (S₀.card:ℝ)*((k:ℝ)/3) ≤ Q :=
      (mul_le_mul_of_nonneg_left hqthird (by positivity)).trans hS0mass
    have hz : (S₀.card:ℝ)*(k:ℝ) ≤ (186*(1+D))*(k:ℝ) := by
      calc
        _ = 3*((S₀.card:ℝ)*((k:ℝ)/3)) := by ring
        _ ≤ 3*Q := by gcongr
        _ ≤ 3*(62*(k:ℝ)*(1+D)) := by gcongr
        _ = _ := by ring
    have hh' := (mul_le_mul_iff_left₀ hkpos).mp hz
    linarith
  by_cases hsmall : (S₁.card:ℝ) ≤ D^2
  · have hiNat : 2*S.card ≤ (∑ s ∈ S, d s) + 2*S₀.card+S₁.card :=
      incidence_deficit H S B
    have hi : 2*(S.card:ℝ) ≤ (∑ s ∈ S, (d s:ℝ)) + 2*(S₀.card:ℝ)+(S₁.card:ℝ) := by
      exact_mod_cast hiNat
    have huNat : ∑ s ∈ S, d s ≤ ∑ b ∈ B, H.degree b := incidence_upper H S B
    have hu : ∑ s ∈ S, (d s:ℝ) ≤ ∑ b ∈ B, (H.degree b:ℝ) := by exact_mod_cast huNat
    have hsurp := surplus_bound H r hrank hmin B
    linarith
  · have hlarge : D^2 < (S₁.card:ℝ) := lt_of_not_ge hsmall
    have hcardpos : 0 < S₁.card := by
      have hR : 0 < (S₁.card:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hD2.trans hlarge.le)
      exact_mod_cast hR
    obtain ⟨s,hs,hminrow⟩ := Finset.exists_min_image S₁
      (fun s => (badPartners H S B s).card) (card_pos.mp hcardpos)
    have hrowMass : (S₁.card:ℝ)*((badPartners H S B s).card:ℝ) ≤ Q := by
      calc
        _ = ∑ _t ∈ S₁, ((badPartners H S B s).card:ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ t ∈ S₁, ((badPartners H S B t).card:ℝ) :=
          sum_le_sum (fun t ht => by exact_mod_cast hminrow t ht)
        _ ≤ Q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hrowD : D^2*((badPartners H S B s).card:ℝ) ≤ Q :=
      (mul_le_mul_of_nonneg_right hlarge.le (by positivity)).trans hrowMass
    have hrow : ((badPartners H S B s).card:ℝ) ≤ 124*D^2 := by
      have hz : (((badPartners H S B s).card:ℝ))*D^2 ≤ (62*D*(1+D))*D^2 := by
        calc
          _ = D^2*((badPartners H S B s).card:ℝ) := by ring
          _ ≤ Q := hrowD
          _ ≤ 62*(k:ℝ)*(1+D) := hQ
          _ = _ := by rw [← hDcube]; ring
      have hh := (mul_le_mul_iff_left₀ (by positivity : 0<D^2)).mp hz
      nlinarith
    have hs1 : d s = 1 := (mem_filter.mp hs).2
    obtain ⟨h,hh⟩ := card_eq_one.mp hs1
    have hcover := one_hub_row_cover H S B s h hh
    have hcNat : S.card ≤ (H.neighborFinset h ∩ S).card + (badPartners H S B s).card :=
      (card_le_card hcover).trans (card_union_le _ _)
    have hc : (S.card:ℝ) ≤ ((H.neighborFinset h ∩ S).card:ℝ) +
        ((badPartners H S B s).card:ℝ) := by exact_mod_cast hcNat
    have hhfar : ((H.neighborFinset h ∩ S).card:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hfar h
    linarith


end ERSDiameterFour
