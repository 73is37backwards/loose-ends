module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

open Finset Set MeasureTheory Occupancy
open scoped BigOperators
namespace OccupancySupport
noncomputable section
def progressionCover (a δ:ℝ) (n:ℕ) : Set ℝ :=
  ⋃ j∈Finset.range (n+1), Ico (a+(j:ℝ)*δ) (a+(j:ℝ)*δ+1)
theorem progressionCover_eq (a δ:ℝ) (hδ:0 ≤ δ) (hδ1:δ ≤ 1) (n:ℕ) :
    progressionCover a δ n=Ico a (a+(n:ℝ)*δ+1) := by
  induction n with
  | zero =>
    ext x; simp [progressionCover]
  | succ n ih =>
    have he : progressionCover a δ (n+1) =
        progressionCover a δ n ∪ Ico (a+((n+1:ℕ):ℝ)*δ) (a+((n+1:ℕ):ℝ)*δ+1) := by
      ext x
      simp only [progressionCover,Set.mem_iUnion,Set.mem_union,Finset.mem_range]
      constructor
      · rintro ⟨j,hj,hxj⟩
        by_cases h : j=n+1
        · right; simpa [h] using hxj
        · left; exact ⟨j,by omega,hxj⟩
      · rintro (⟨j,hj,hxj⟩|hxj)
        · exact ⟨j,by omega,hxj⟩
        · exact ⟨n+1,by omega,hxj⟩
    rw [he,ih]
    ext x
    simp only [Set.mem_union,Set.mem_Ico,Nat.cast_add,Nat.cast_one]
    have h₁ : a≤a+((n:ℝ)+1)*δ := le_add_of_nonneg_right (mul_nonneg (by positivity) hδ)
    have h₂ : a+((n:ℝ)+1)*δ≤a+(n:ℝ)*δ+1 := by linarith
    have h₃ : a+(n:ℝ)*δ+1≤a+((n:ℝ)+1)*δ+1 := by linarith
    constructor
    · rintro (h|h) <;> constructor <;> linarith [h.1,h.2]
    · intro h
      by_cases hh : x<a+(n:ℝ)*δ+1
      · exact Or.inl ⟨h.1,hh⟩
      · exact Or.inr ⟨by linarith,h.2⟩

def gridCenters (A δ:ℝ) (k:ℕ) : Finset ℝ :=
  (Finset.range (k+1) ×ˢ Finset.range (k+1)).image
      (fun ij : ℕ×ℕ => ((ij.1+ij.2:ℕ):ℝ)*A+(ij.2:ℝ)*δ)
def rowInterval (A δ:ℝ) (k t:ℕ) : Set ℝ :=
  Ico ((t:ℝ)*A+((t-k:ℕ):ℝ)*δ) ((t:ℝ)*A+((min t k:ℕ):ℝ)*δ+1)
theorem grid_cover_rows (A δ:ℝ) (hδ:0 ≤ δ) (hδ1:δ ≤ 1) (k:ℕ) :
    cover 1 (gridCenters A δ k) = ⋃ t∈Finset.range (2*k+1), rowInterval A δ k t := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hx0,hx1⟩ := cover_mem.mp hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hi' : i≤k := by simpa using hi
    have hj' : j≤k := by simpa using hj
    have hl : i+j-k≤j := by omega
    have hu : j≤min (i+j) k := by omega
    have hlR : ((i+j-k:ℕ):ℝ)≤j := by exact_mod_cast hl
    have huR : (j:ℝ)≤(min (i+j) k:ℕ) := by exact_mod_cast hu
    exact Set.mem_iUnion.mpr ⟨i+j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by nlinarith [mul_le_mul_of_nonneg_right hlR hδ],
       by nlinarith [mul_le_mul_of_nonneg_right huR hδ]⟩⟩⟩
  · intro hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
    obtain ⟨ht',hxt⟩ := Set.mem_iUnion.mp ht
    have ht2 : t≤2*k := by simpa using ht'
    let l := t-k
    let u := min t k
    have hlu : l≤u := by dsimp [l,u]; omega
    have hladd : l+(u-l)=u := Nat.add_sub_of_le hlu
    have he : rowInterval A δ k t =
        progressionCover ((t:ℝ)*A+(l:ℝ)*δ) δ (u-l) := by
      rw [progressionCover_eq _ _ hδ hδ1]
      unfold rowInterval
      have hh : (l:ℝ)+((u-l:ℕ):ℝ)=(u:ℝ) := by exact_mod_cast hladd
      congr 1
      dsimp [l,u] at hh ⊢
      linarith [congrArg (fun y:ℝ=>y*δ) hh]
    rw [he] at hxt
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hxt
    obtain ⟨hj',hxj⟩ := Set.mem_iUnion.mp hj
    have hjl : j≤u-l := by simpa using hj'
    let v := l+j
    let i := t-v
    have hv : v≤u := by dsimp [v]; omega
    have hvk : v≤k := hv.trans (min_le_right _ _)
    have hvt : v≤t := hv.trans (min_le_left _ _)
    have hik : i≤k := by dsimp [i,v,l] at *; omega
    have hit : i+v=t := Nat.sub_add_cancel hvt
    have hsum : (i:ℝ)+(v:ℝ)=t := by exact_mod_cast hit
    have hvsum : (v:ℝ)=(l:ℝ)+j := by dsimp [v]; push_cast; ring
    let c := ((i+v:ℕ):ℝ)*A+(v:ℝ)*δ
    have hc : c∈gridCenters A δ k := Finset.mem_image.mpr
      ⟨(i,v),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,rfl⟩
    refine cover_mem.mpr ⟨c,hc,?_,?_⟩
    · dsimp [c]; rw [hit,hvsum]; linarith [hxj.1]
    · dsimp [c]; rw [hit,hvsum]; linarith [hxj.2]
theorem rowIntervals_disjoint (A δ:ℝ) (k:ℕ) (hδ:0 ≤ δ)
    (hgap : (k:ℝ)*δ+1 < A) {s t:ℕ} (hne:s≠t) :
    Disjoint (rowInterval A δ k s) (rowInterval A δ k t) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hA : 0<A := by nlinarith
  have bound (j:ℕ) : ((min j k:ℕ):ℝ)*δ≤(k:ℝ)*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right j k) hδ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : (s:ℝ)+1≤(t:ℝ) := by exact_mod_cast (show s + 1 ≤ t by omega)
    have hm := mul_le_mul_of_nonneg_right hh hA.le
    have hp : 0≤((t-k:ℕ):ℝ)*δ := by positivity
    dsimp [rowInterval] at hx hy
    nlinarith [hx.2,hy.1,bound s]
  · have hh : (t:ℝ)+1≤(s:ℝ) := by exact_mod_cast (show t + 1 ≤ s by omega)
    have hm := mul_le_mul_of_nonneg_right hh hA.le
    have hp : 0≤((s-k:ℕ):ℝ)*δ := by positivity
    dsimp [rowInterval] at hx hy
    nlinarith [hy.2,hx.1,bound t]
def gridPairs (k:ℕ) : Finset (ℕ×ℕ) := Finset.range (k+1) ×ˢ Finset.range (k+1)
theorem grid_fiber_card (k t:ℕ) (ht:t≤2*k) :
    ((gridPairs k).filter (fun ij=>ij.1+ij.2=t)).card = min t k+1-(t-k) := by
  classical
  let S := (gridPairs k).filter (fun ij=>ij.1+ij.2=t)
  have he : S.image Prod.snd = Finset.Icc (t-k) (min t k) := by
    ext j
    constructor
    · intro hj
      obtain ⟨⟨i,v⟩,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hi'
      simp only [Finset.mem_range] at h1 h2
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro hj
      obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
      refine Finset.mem_image.mpr ⟨(t-j,j),?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,by omega⟩
  have hcard : (S.image Prod.snd).card=S.card := Finset.card_image_of_injOn (fun a ha b hb he=>by
    obtain ⟨_,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hb'⟩ := Finset.mem_filter.mp hb
    exact Prod.ext (by omega) he)
  rw [he,Nat.card_Icc] at hcard
  exact hcard.symm
theorem grid_fiber_sum (k:ℕ) :
    (∑ t∈Finset.range (2*k+1), (min t k+1-(t-k)))=(k+1)^2 := by
  have hmaps : ∀ i∈gridPairs k, i.1+i.2∈Finset.range (2*k+1) := by
    intro i hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hi
    simp only [Finset.mem_range] at hi1 hi2 ⊢
    omega
  have H := Finset.sum_fiberwise_of_maps_to hmaps (fun _:ℕ×ℕ=>(1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
  rw [show (gridPairs k).card=(k+1)^2 by simp [gridPairs,pow_two]] at H
  have H' : (∑ t∈Finset.range (2*k+1), ((gridPairs k).filter (fun ij=>ij.1+ij.2=t)).card)=(k+1)^2 := by simpa using H
  rw [← H']
  exact Finset.sum_congr rfl fun t ht=> (grid_fiber_card k t (by simpa using ht)).symm
theorem grid_length (A δ:ℝ) (k:ℕ) (hδ:0 ≤ δ) (hδ1:δ ≤ 1)
    (hgap:(k:ℝ)*δ+1 < A) :
    length 1 (gridCenters A δ k) = (2*(k:ℝ)+1)+(k:ℝ)^2*δ := by
  unfold length
  rw [grid_cover_rows A δ hδ hδ1 k,
    measureReal_biUnion_finset (fun s _ t _ hne=>rowIntervals_disjoint A δ k hδ hgap hne)
      (fun t _=>measurableSet_Ico) (fun t _=>by unfold rowInterval; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
  have he (t:ℕ) (ht:t∈Finset.range (2*k+1)) :
      volume.real (rowInterval A δ k t) =
       1+(((min t k+1-(t-k):ℕ):ℝ)-1)*δ := by
    have hlt : t≤2*k := by simpa using ht
    have hl : t-k≤min t k := by omega
    have hlR : ((t-k:ℕ):ℝ)≤(min t k:ℕ) := by exact_mod_cast hl
    unfold rowInterval
    rw [Real.volume_real_Ico_of_le (by nlinarith [mul_le_mul_of_nonneg_right hlR hδ]),Nat.cast_sub (by omega : t-k≤min t k+1)]
    push_cast
    ring
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    ← Nat.cast_sum,grid_fiber_sum]
  simp [Nat.cast_add,Nat.cast_mul]
  ring_nf
  simp
theorem two_prime_grid (p q k:ℕ) (hp:p.Prime) (hq:q.Prime) :
    divisorCenters (p^k*q^k) = gridCenters (Real.logb 2 p) (Real.logb 2 q-Real.logb 2 p) k := by
  rw [divisorCenters_mul,divisorCenters_prime_pow p k hp,divisorCenters_prime_pow q k hq]
  unfold sumCenters gridCenters
  ext x
  constructor
  · intro hx
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,?_⟩
    simp
    ring
  · intro hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    refine Finset.mem_image.mpr ⟨((i:ℝ)*Real.logb 2 p,(j:ℝ)*Real.logb 2 q),Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩,?_⟩
    simp
    ring
theorem two_prime_occupancy (p q k:ℕ) (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hδ:0≤Real.logb 2 q-Real.logb 2 p) (hδ1:Real.logb 2 q-Real.logb 2 p≤1)
    (hgap:(k:ℝ)*(Real.logb 2 q-Real.logb 2 p)+1 < Real.logb 2 p) :
    occupancy (p^k*q^k) =
      ((2*(k:ℝ)+1)+(k:ℝ)^2*(Real.logb 2 q-Real.logb 2 p))/((k:ℝ)+1)^2 := by
  unfold occupancy
  rw [two_prime_grid p q k hp hq,grid_length _ _ k hδ hδ1 hgap,
    divisor_count_mul (Nat.coprime_pow_primes _ _ hp hq hne),Nat.divisors_prime_pow hp,
    Nat.divisors_prime_pow hq,Finset.card_map,Finset.card_map]
  simp only [Finset.card_range]
  push_cast
  ring
end
end OccupancySupport

