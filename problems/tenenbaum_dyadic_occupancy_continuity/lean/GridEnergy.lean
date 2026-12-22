module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioSigns
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
open scoped BigOperators
open MeasureTheory Set
namespace Occupancy
noncomputable section
def centerCover {ι:Type*} (c:ι→ℝ) (η:ℝ) : Set ℝ := ⋃ i, Icc (c i-η) (c i+η)
def centerBin {ι:Type*} (η:ℝ) (c:ι→ℝ) (i:ι) : ℤ := ⌊c i/η⌋
def binInterval (η:ℝ) (j:ℤ) : Set ℝ := Ico (η*j) (η*(j+1))
theorem center_mem_bin {ι:Type*} (η:ℝ) (hη:0 < η) (c:ι→ℝ) (i:ι) :
    c i∈binInterval η (centerBin η c i) := by
  unfold binInterval centerBin
  constructor
  · have H := (le_div_iff₀ hη).mp (Int.floor_le (c i/η))
    linarith
  · have H := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one (c i/η))
    linarith
theorem binInterval_disjoint (η:ℝ) (hη:0 < η) {j k:ℤ} (hne:j≠k) :
    Disjoint (binInterval η j) (binInterval η k) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_left hh hη.le
    exact (not_lt_of_ge (hm.trans hy.1)) hx.2
  · have hh : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
    have hm := mul_le_mul_of_nonneg_left hh hη.le
    exact (not_lt_of_ge (hm.trans hx.1)) hy.2
theorem same_bin_close {ι:Type*} (η:ℝ) (hη:0 < η) (c:ι→ℝ) {i j:ι}
    (h:centerBin η c i=centerBin η c j) : |c i-c j|≤η := by
  have hi := center_mem_bin η hη c i
  have hj := center_mem_bin η hη c j
  rw [← h] at hj
  exact abs_le.mpr ⟨by linarith [hi.1,hj.2],by linarith [hi.2,hj.1]⟩
theorem occupied_bins_length {ι:Type*} [Fintype ι] (η:ℝ) (hη:0 < η) (c:ι→ℝ)
    (hfinite:volume (centerCover c η)≠⊤) :
    ((Finset.univ.image (centerBin η c)).card:ℝ)*η ≤ volume.real (centerCover c η) := by
  classical
  let B := Finset.univ.image (centerBin η c)
  have hsub : (⋃ j∈B,binInterval η j) ⊆ centerCover c η := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hjB,hxj⟩ := Set.mem_iUnion.mp hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hjB
    have hc := center_mem_bin η hη c i
    exact Set.mem_iUnion.mpr ⟨i,⟨by linarith [hxj.1,hc.2],by linarith [hxj.2,hc.1]⟩⟩
  have hmeasure : volume.real (⋃ j∈B,binInterval η j) = (B.card:ℝ)*η := by
    rw [measureReal_biUnion_finset (fun j _ k _ hne=>binInterval_disjoint η hη hne)
      (fun j _=>measurableSet_Ico) (fun j _=>by unfold binInterval; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
    have H (j:ℤ) : volume.real (binInterval η j)=η := by
      unfold binInterval
      rw [Real.volume_real_Ico_of_le (by nlinarith)]
      ring
    simp [H, nsmul_eq_mul]
  rw [← hmeasure]
  exact measureReal_mono hsub hfinite
theorem grid_kernel_bound {ι:Type*} [Fintype ι] (η:ℝ) (hη:0 < η) (c:ι→ℝ) (K:ℝ→ℝ)
    (hfinite:volume (centerCover c η)≠⊤)
    (hK:∀x,0≤K x) (hclose:∀x,|x|≤η → 1≤4*η*K x) :
    (Fintype.card ι:ℝ)^2 ≤ 4*volume.real (centerCover c η)*(∑i,∑j,K (c i-c j)) := by
  classical
  let b := centerBin η c
  let B := Finset.univ.image b
  let m (j:ℤ) : ℝ := ((Finset.univ.filter fun i:ι=>b i=j).card:ℝ)
  have hmaps : ∀ i∈(Finset.univ:Finset ι), b i∈B := fun i hi=>Finset.mem_image_of_mem b hi
  have hsum : ∑ j∈B,m j = (Fintype.card ι:ℝ) := by
    simpa [m] using Finset.sum_fiberwise_of_maps_to hmaps (fun _:ι=>(1:ℝ))
  have hsq : ∑ j∈B,m j^2 = ∑ i:ι,m (b i) := by
    calc
      _ = ∑ j∈B,∑ i∈(Finset.univ.filter fun i:ι=>b i=j),m j := by
        apply Finset.sum_congr rfl
        intro j _
        simp [m,pow_two,nsmul_eq_mul]
      _ = _ := Finset.sum_fiberwise_of_maps_to' hmaps m
  have hcauchy : (Fintype.card ι:ℝ)^2 ≤ (B.card:ℝ)*(∑ j∈B,m j^2) := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq B (fun _:ℤ=>(1:ℝ)) m
    simpa [hsum] using H
  have hpair : ∑ i:ι,m (b i) ≤ 4*η*(∑ i:ι,∑ j:ι,K (c i-c j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    have hm : m (b i) = ∑ j:ι, if b j=b i then (1:ℝ) else 0 := by
      simp [m]
    rw [hm]
    apply Finset.sum_le_sum
    intro j _
    by_cases h:b j=b i
    · simp only [h,ite_true]
      exact hclose _ (same_bin_close η hη c h.symm)
    · simp only [h,ite_false]
      exact mul_nonneg (by positivity) (hK _)
  have hB := occupied_bins_length η hη c hfinite
  change (B.card:ℝ)*η ≤ volume.real (centerCover c η) at hB
  have hnon : 0≤∑ i:ι,∑ j:ι,K (c i-c j) := Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>hK _
  calc
    _ ≤ (B.card:ℝ)*(∑ j∈B,m j^2) := hcauchy
    _ ≤ (B.card:ℝ)*(4*η*(∑ i:ι,∑ j:ι,K (c i-c j))) := by rw [hsq]; exact mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = 4*((B.card:ℝ)*η)*(∑ i:ι,∑ j:ι,K (c i-c j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hnon
end
end Occupancy

