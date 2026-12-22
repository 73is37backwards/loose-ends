module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.LawTransfer
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Finset Filter
open scoped Topology BigOperators
namespace Occupancy
noncomputable section

def scaleStart (j:ℕ) : ℕ := ⌊Real.exp ((2:ℝ)^j)⌋₊

def smoothAt (y n:ℕ) : ℕ :=
  ∏ p∈y.primesLE,p^n.factorization p

def phaseAt (j n:ℕ) : ℝ := uyarPhaseMean (smoothAt (scaleStart j) n)

def occupancyAt (j n:ℕ) : ℝ := occupancy (smoothAt (scaleStart j) n)

theorem scaleStart_unbounded : Tendsto scaleStart atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))

/-- Exact statement of Uyar's all_collision_count lemma, specialized to our
coincident upper-bin convention and its explicit scaleStart. -/
def UyarCollision (splitAverage : ℕ→ℕ→ℝ) : Prop :=
  ∀ η δ:ℝ,0<η → 0<δ → ∀ᶠ j in atTop,∀ X:ℕ,
    (((range X).filter (fun i=>η < |upperDyadicRatio (i+1)-splitAverage (scaleStart j) (i+1)|)).card:ℝ)≤X*δ

/-- Uyar's splitAverage_mixing lemma in the equivalent raw count form (its
freq counts n<X, and multiplying by X is legitimate eventually). -/
def UyarMixing (splitAverage : ℕ→ℕ→ℝ) : Prop :=
  ∀ y:ℕ,∀ η δ:ℝ,0<η → 0<δ → ∀ᶠ X in atTop,
    (((range X).filter (fun n=>η < |splitAverage y n-uyarPhaseMean (smoothAt y n)|)).card:ℝ)≤X*δ

theorem shift_count_eq (P:ℕ→Prop) [DecidablePred P] (N:ℕ) :
    ((range N).filter (fun i=>P (i+1))).card = ((Icc 1 N).filter P).card := by
  let S:Finset ℕ := (range N).filter (fun i=>P (i+1))
  have he : S.image (·+1)= (Icc 1 N).filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      obtain ⟨hi,hp⟩:=mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := mem_range.mp hi;omega⟩,hp⟩
    · intro hx
      obtain ⟨hx,hp⟩:=mem_filter.mp hx
      have ⟨hx1,hx2⟩:=mem_Icc.mp hx
      exact mem_image.mpr ⟨x-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hx1]⟩,by omega⟩
  rw [←he,card_image_of_injective _ (fun x y h=>by omega)]

theorem uyar_approximation (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage) :
    ∀ η δ:ℝ,0<η → 0<δ → ∀ K:ℕ,∃ j≥K,∀ᶠ N in atTop,
      (exceptionCount upperDyadicRatio (occupancyAt j) η N:ℝ)≤N*δ := by
  intro η δ hη hδ K
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hC (η/2) (δ/2) (by positivity) (by positivity))
  let j:=max J K
  refine ⟨j,by omega,?_⟩
  have hc:=hJ j (le_max_left J K)
  have hm := (tendsto_add_atTop_nat 1).eventually (hM (scaleStart j) (η/2) (δ/4) (by positivity) (by positivity))
  filter_upwards [hm,eventually_ge_atTop (1:ℕ)] with N hm hN
  let A:=((Icc 1 N).filter (fun n=>η/2 < |upperDyadicRatio n-splitAverage (scaleStart j) n|))
  let B:=((range (N+1)).filter (fun n=>η/2 < |splitAverage (scaleStart j) n-uyarPhaseMean (smoothAt (scaleStart j) n)|))
  have ha : (A.card:ℝ)≤N*(δ/2) := by
    dsimp [A]
    rw [←shift_count_eq]
    exact hc N
  have hb : (B.card:ℝ)≤(N+1:ℝ)*(δ/4) := by simpa [B,Function.comp_def] using hm
  have hsub : ((Icc 1 N).filter (fun n=>η < |upperDyadicRatio n-occupancyAt j n|)) ⊆ A∪B := by
    intro n hn
    obtain ⟨hn,hb⟩:=mem_filter.mp hn
    by_cases h : η/2 < |upperDyadicRatio n-splitAverage (scaleStart j) n|
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,h⟩))
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hn).2;omega),?_⟩))
      by_contra! h'
      rw [uyar_phase_mean_exact] at h'
      have H := abs_sub_le (upperDyadicRatio n) (splitAverage (scaleStart j) n) (occupancyAt j n)
      dsimp [occupancyAt] at H hb
      linarith
  have hc' : (exceptionCount upperDyadicRatio (occupancyAt j) η N:ℝ)≤A.card+B.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  nlinarith [mul_nonneg (sub_nonneg.mpr hN') hδ.le]

#print axioms uyar_approximation
#print axioms scaleStart_unbounded
end
end Occupancy
