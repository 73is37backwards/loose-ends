module

public import Mathlib.Tactic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace NathansonRMinimal
open Finset Filter
open scoped Topology
noncomputable section

/-- Count excluded terms in the interval [0,n]. -/
def excludedCount (F : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter (· ∈ F)).card

/-- A set of natural density zero, using prefixes beginning at zero. -/
def SparseSet (F : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => (excludedCount F n : ℝ) / (n+1 : ℝ)) atTop (𝓝 0)

/-- More than half the elements of [0,n] are outside F, so n is a sum
of two elements outside F. Both summands are allowed to coincide. -/
theorem two_sum_of_small_exclusion (F : Set ℕ) (n : ℕ)
    (h : 2 * excludedCount F n < n+1) :
    ∃ a b : ℕ, a ∉ F ∧ b ∉ F ∧ a+b=n := by
  classical
  let R := Finset.range (n+1)
  let bad := R.filter (·∈F)
  let good := R.filter (·∉F)
  have hc : good.card + bad.card = n+1 := by
    simpa [R,bad,good,add_comm] using Finset.card_filter_add_card_filter_not (s:=R) (fun x=>x∈F)
  have hbad : bad.card = excludedCount F n := rfl
  by_contra! hno
  have hinj : Set.InjOn (fun a : ℕ=>n-a) (↑good : Set ℕ) := by
    intro a ha b hb eq
    change n-a=n-b at eq
    have ha' : a≤n := by simpa [good,R] using (Finset.mem_filter.mp (show a∈good from ha)).1
    have hb' : b≤n := by simpa [good,R] using (Finset.mem_filter.mp (show b∈good from hb)).1
    omega
  have hmap : ∀ a∈good,n-a∈bad := by
    intro a ha
    obtain ⟨har,haF⟩ := Finset.mem_filter.mp ha
    have ha' : a≤n := by simpa [R] using har
    have hbF : n-a∈F := by
      by_contra hb
      exact hno a (n-a) haF hb (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hbF⟩
  have hle : good.card ≤ bad.card := Finset.card_le_card_of_injOn (fun a : ℕ=>n-a) hmap hinj
  omega

/-- Eventual two-sum property of a set of density one survives arbitrary
finite exclusion. The density convention uses [0,n]. -/
theorem two_sum_of_dense (D S : Set ℕ) (hS : S.Finite)
    (hD : Tendsto (fun n : ℕ =>
      (excludedCount D n : ℝ) / (n+1 : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℕ, a ∈ D ∧ a ∉ S ∧ b ∈ D ∧ b ∉ S ∧ a+b=n := by
  classical
  have hd := (tendsto_order.1 hD).1 (3/4) (by norm_num)
  filter_upwards [hd, eventually_ge_atTop (4*hS.toFinset.card+1)] with n hn hlarge
  let R := Finset.range (n+1)
  let d := R.filter (·∈D)
  let good := R.filter (fun x => x∈D ∧ x∉S)
  let bad := R.filter (fun x => ¬(x∈D ∧ x∉S))
  have he : good.card + bad.card = n+1 := by
    simpa [R,good,bad] using
      Finset.card_filter_add_card_filter_not (s:=R) (fun x=>x∈D ∧ x∉S)
  have hds : d ⊆ good ∪ hS.toFinset := by
    intro x hx
    obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hx
    by_cases h : x∈S
    · exact Finset.mem_union.mpr (Or.inr (hS.mem_toFinset.mpr h))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hr,hd,h⟩))
  have hcard : d.card ≤ good.card + hS.toFinset.card :=
    (Finset.card_le_card hds).trans (Finset.card_union_le _ _)
  have hn' : 3/4*((n:ℝ)+1) < (d.card:ℝ) := by
    exact (lt_div_iff₀ (by positivity)).mp hn
  have hcard' : (d.card:ℝ) ≤ (good.card:ℝ)+hS.toFinset.card := by exact_mod_cast hcard
  have he' : (good.card:ℝ)+(bad.card:ℝ)=n+1 := by exact_mod_cast he
  have hlarge' : (4:ℝ)*hS.toFinset.card+1 ≤ n := by exact_mod_cast hlarge
  have hb : 2*bad.card < n+1 := by
    have H : (2:ℝ)*bad.card < n+1 := by linarith
    exact_mod_cast H
  have hF : excludedCount (Dᶜ ∪ S) n = bad.card := by
    unfold excludedCount
    congr 1
    ext x
    simp only [bad,R,Finset.mem_filter,Set.mem_union,Set.mem_compl_iff]
    tauto
  obtain ⟨a,b,ha,hb',hs⟩ := two_sum_of_small_exclusion (Dᶜ ∪ S) n (by rw [hF]; exact hb)
  have haD : a∈D := by by_contra H; exact ha (Or.inl H)
  have haS : a∉S := fun H=>ha (Or.inr H)
  have hbD : b∈D := by by_contra H; exact hb' (Or.inl H)
  have hbS : b∉S := fun H=>hb' (Or.inr H)
  exact ⟨a,b,haD,haS,hbD,hbS,hs⟩

#print axioms two_sum_of_small_exclusion
#print axioms two_sum_of_dense
end
end NathansonRMinimal
