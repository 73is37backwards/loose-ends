module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section
namespace ErdosHall
open Finset Filter
open scoped Topology
noncomputable section
local instance densityPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Count positive integers at most N in the given set. -/
def prefixSet (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n=>n∈A)

def prefixCount (A : Set ℕ) (N : ℕ) : ℕ := (prefixSet A N).card

/-- Natural-density ratio (empty at N=0 by the usual convention). -/
def densityAt (A : Set ℕ) (N : ℕ) : ℝ :=
  (prefixCount A N:ℝ)/(N:ℝ)

def HasDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (densityAt A) atTop (𝓝 d)

theorem density_nonneg (A : Set ℕ) (N : ℕ) : 0≤densityAt A N := by
  unfold densityAt
  positivity

theorem prefixCount_le (A : Set ℕ) (N : ℕ) : prefixCount A N≤N := by
  calc
    _ ≤ (Finset.Icc 1 N).card := card_filter_le _ _
    _ = _ := by simp

theorem density_le_one (A : Set ℕ) (N : ℕ) : densityAt A N≤1 := by
  by_cases h : N=0
  · simp [densityAt,h]
  · have hN : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hN).2
    simpa using (show (prefixCount A N:ℝ)≤N by exact_mod_cast prefixCount_le A N)

theorem prefixCount_mono {A B : Set ℕ} (N : ℕ) (h : ∀ n, 0<n → n∈A → n∈B) :
    prefixCount A N≤prefixCount B N := by
  unfold prefixCount prefixSet
  apply card_le_card
  intro n hn
  obtain ⟨hnM,hnA⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnM,h n (by have := (mem_Icc.mp hnM).1; omega) hnA⟩

theorem density_mono {A B : Set ℕ} (N : ℕ) (h : ∀ n, 0<n → n∈A → n∈B) :
    densityAt A N≤densityAt B N := by
  unfold densityAt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast prefixCount_mono N h

theorem prefixCount_union_le (A B : Set ℕ) (N : ℕ) :
    prefixCount (A∪B) N≤prefixCount A N+prefixCount B N := by
  unfold prefixCount
  have he : prefixSet (A∪B) N = prefixSet A N ∪ prefixSet B N := by
    ext n
    simp [prefixSet,and_or_left]
  rw [he]
  exact card_union_le _ _

theorem density_union_le (A B : Set ℕ) (N : ℕ) :
    densityAt (A∪B) N≤densityAt A N+densityAt B N := by
  unfold densityAt
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast prefixCount_union_le A B N

theorem prefixCount_compl (A : Set ℕ) (N : ℕ) :
    prefixCount A N+prefixCount Aᶜ N=N := by
  unfold prefixCount
  have he : prefixSet Aᶜ N = Icc 1 N \ prefixSet A N := by
    ext n
    simp only [prefixSet,Finset.mem_filter,Set.mem_compl_iff,Finset.mem_sdiff]
    tauto
  rw [he]
  have hs : prefixSet A N⊆Icc 1 N := by
    unfold prefixSet
    exact filter_subset _ _
  rw [Nat.add_comm,card_sdiff_add_card_eq_card hs]
  simp

theorem density_compl (A : Set ℕ) (N : ℕ) (hN:0<N) :
    densityAt Aᶜ N=1-densityAt A N := by
  have hN' : (N:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
  have h := prefixCount_compl A N
  have h' : (prefixCount A N:ℝ)+(prefixCount Aᶜ N:ℝ)=N := by exact_mod_cast h
  unfold densityAt
  field_simp
  linarith

theorem hasDensity_compl {A : Set ℕ} {d : ℝ} (h : HasDensity A d) :
    HasDensity Aᶜ (1-d) := by
  unfold HasDensity at *
  have ht : Tendsto (fun N=>1-densityAt A N) atTop (𝓝 (1-d)) :=
    (tendsto_const_nhds (x:=(1:ℝ))).sub h
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact (density_compl A N (by omega)).symm

theorem hasDensity_zero_of_le {A B : Set ℕ} (hB:HasDensity B 0)
    (hAB : ∀ n,0<n → n∈A → n∈B) : HasDensity A 0 := by
  exact squeeze_zero (density_nonneg A) (fun N=>density_mono N hAB) hB

theorem hasDensity_zero_union {A B : Set ℕ} (hA:HasDensity A 0) (hB:HasDensity B 0) :
    HasDensity (A∪B) 0 := by
  have ht : Tendsto (fun N=>densityAt A N+densityAt B N) atTop (𝓝 0) := by
    simpa using hA.add hB
  exact squeeze_zero (density_nonneg _) (density_union_le A B) ht

/-- Sets of zero density can be neglected in finite union estimates. -/
theorem density_zero_of_arbitrary_small_cover (A : Set ℕ)
    (h : ∀ ε:ℝ,0<ε → ∃ B C : Set ℕ,∃ d : ℝ,
      d<ε ∧ HasDensity B d ∧ HasDensity C 0 ∧
        ∀ n,0<n → n∈A → n∈B∪C) : HasDensity A 0 := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    exact Filter.Eventually.of_forall (fun N=>hl.trans_le (density_nonneg A N))
  · intro l hl
    obtain ⟨B,C,d,hd,hB,hC,hcover⟩ := h l hl
    have H : Tendsto (fun N=>densityAt B N+densityAt C N) atTop (𝓝 d) := by
      simpa using hB.add hC
    have He : ∀ᶠ N in atTop,densityAt B N+densityAt C N<l := H.eventually (gt_mem_nhds hd)
    filter_upwards [He] with N hN
    exact (le_trans (density_mono N hcover) (density_union_le B C N)).trans_lt hN

theorem hasDensity_finite {A : Set ℕ} (hA : A.Finite) : HasDensity A 0 := by
  classical
  have hc : ∀ N,prefixCount A N≤hA.toFinset.card := by
    intro N
    unfold prefixCount prefixSet
    apply card_le_card
    intro n hn
    exact hA.mem_toFinset.mpr (mem_filter.mp hn).2
  have H : Tendsto (fun N:ℕ=>(hA.toFinset.card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero (density_nonneg A)
    (fun N=>div_le_div_of_nonneg_right (by exact_mod_cast hc N) (by positivity)) H

/-- If sets of density at least 1−ε (up to a finite exceptional set) lie
inside A for every ε, then A has density one. -/
theorem density_one_of_approx (A : Set ℕ)
    (h : ∀ ε:ℝ,0<ε → ∃ B : Set ℕ,∃ d : ℝ,
      1-ε≤d ∧ HasDensity B d ∧ (B\A).Finite) : HasDensity A 1 := by
  have H : HasDensity Aᶜ 0 := by
    apply density_zero_of_arbitrary_small_cover
    intro ε hε
    obtain ⟨B,d,hd,hB,hfin⟩ := h (ε/2) (by positivity)
    refine ⟨Bᶜ,B\A,1-d,by linarith,hasDensity_compl hB,hasDensity_finite hfin,?_⟩
    intro n _ hn
    by_cases hB : n∈B
    · exact Or.inr ⟨hB,hn⟩
    · exact Or.inl hB
  have H' := hasDensity_compl H
  simpa using H'

#print axioms density_zero_of_arbitrary_small_cover
#print axioms density_one_of_approx
end
end ErdosHall
