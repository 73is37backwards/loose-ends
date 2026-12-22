module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace InteriorBlocks

/-- Integer-valued functions affine after finitely many initial arguments. -/
def EventAffine (f : ℕ → ℤ) : Prop :=
  ∃ a b : ℤ, ∃ K : ℕ, ∀ n ≥ K, f n = a * (n : ℤ) + b

theorem affine_base (a b : ℤ) : EventAffine (fun n => a*(n:ℤ)+b) := ⟨a,b,0,by simp⟩

theorem affine_const (b : ℤ) : EventAffine (fun _ => b) := by simpa using affine_base 0 b

theorem affine_add {f g : ℕ → ℤ} (hf : EventAffine f) (hg : EventAffine g) :
    EventAffine (fun n => f n+g n) := by
  obtain ⟨a,b,K,hf⟩ := hf
  obtain ⟨c,d,L,hg⟩ := hg
  refine ⟨a+c,b+d,max K L,?_⟩
  intro n hn
  dsimp
  rw [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn)]
  ring

theorem affine_scale {f : ℕ → ℤ} (hf : EventAffine f) (c : ℤ) :
    EventAffine (fun n => c*f n) := by
  obtain ⟨a,b,K,hf⟩ := hf
  refine ⟨c*a,c*b,K,?_⟩
  intro n hn; dsimp; rw [hf n hn]; ring

theorem affine_sub {f g : ℕ → ℤ} (hf : EventAffine f) (hg : EventAffine g) :
    EventAffine (fun n => f n-g n) := by
  simpa [sub_eq_add_neg] using affine_add hf (affine_scale hg (-1))

theorem affine_eventual_compare {f g : ℕ → ℤ} (hf : EventAffine f) (hg : EventAffine g) :
    (∃ K, ∀ n ≥ K, f n ≤ g n) ∨ (∃ K, ∀ n ≥ K, g n ≤ f n) := by
  obtain ⟨a,b,K,hf⟩ := hf
  obtain ⟨c,d,L,hg⟩ := hg
  let M := max (max K L) (Int.natAbs (b-d)+1)
  have get (n : ℕ) (hn : M≤n) :
      f n = a*(n:ℤ)+b ∧ g n=c*(n:ℤ)+d ∧ (b-d : ℤ)≤n ∧ (d-b : ℤ)≤n := by
    have hK : K≤n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hL : L≤n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hN : Int.natAbs (b-d)+1≤n := le_trans (le_max_right _ _) hn
    have hN' : ((Int.natAbs (b-d)):ℤ) ≤ n := by exact_mod_cast (show Int.natAbs (b-d)≤n by omega)
    have hb : b-d ≤ ↑(Int.natAbs (b-d)) := Int.le_natAbs
    have hd : -(b-d) ≤ ↑(Int.natAbs (b-d)) := by
      have hd0 : -(b-d) ≤ ↑(Int.natAbs (-(b-d))) := Int.le_natAbs
      rw [Int.natAbs_neg] at hd0
      exact hd0
    refine ⟨hf _ hK,hg _ hL,by omega,by omega⟩
  rcases lt_trichotomy a c with h|h|h
  · left; refine ⟨M,?_⟩; intro n hn
    obtain ⟨hf',hg',hb,hd⟩ := get n hn
    rw [hf',hg']
    have h1 : 1≤c-a := by omega
    have hn0 : 0≤(n:ℤ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hn0]
  · subst c
    by_cases hbd : b≤d
    · left; refine ⟨M,?_⟩; intro n hn
      obtain ⟨hf',hg',_,_⟩ := get n hn
      rw [hf',hg']; omega
    · right; refine ⟨M,?_⟩; intro n hn
      obtain ⟨hf',hg',_,_⟩ := get n hn
      rw [hf',hg']; omega
  · right; refine ⟨M,?_⟩; intro n hn
    obtain ⟨hf',hg',hb,hd⟩ := get n hn
    rw [hf',hg']
    have h1 : 1≤a-c := by omega
    have hn0 : 0≤(n:ℤ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hn0]

theorem affine_congr {f g : ℕ → ℤ} (h : ∃ K, ∀ n ≥ K, f n=g n) (hg : EventAffine g) : EventAffine f := by
  obtain ⟨K,h⟩ := h
  obtain ⟨a,b,L,hg⟩ := hg
  exact ⟨a,b,max K L,fun n hn=>(h n (le_trans (le_max_left _ _) hn)).trans (hg n (le_trans (le_max_right _ _) hn))⟩

theorem affine_min {f g : ℕ → ℤ} (hf : EventAffine f) (hg : EventAffine g) :
    EventAffine (fun n => min (f n) (g n)) := by
  rcases affine_eventual_compare hf hg with ⟨K,h⟩|⟨K,h⟩
  · exact affine_congr ⟨K,fun n hn=>min_eq_left (h n hn)⟩ hf
  · exact affine_congr ⟨K,fun n hn=>min_eq_right (h n hn)⟩ hg

theorem affine_max {f g : ℕ → ℤ} (hf : EventAffine f) (hg : EventAffine g) :
    EventAffine (fun n => max (f n) (g n)) := by
  rcases affine_eventual_compare hf hg with ⟨K,h⟩|⟨K,h⟩
  · exact affine_congr ⟨K,fun n hn=>max_eq_right (h n hn)⟩ hg
  · exact affine_congr ⟨K,fun n hn=>max_eq_left (h n hn)⟩ hf

theorem affine_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℤ)
    (hf : ∀ i ∈ s, EventAffine (f i)) : EventAffine (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affine_const 0
  | @insert i s hi ih =>
    have h1 := hf i (mem_insert_self _ _)
    have h2 := ih (fun j hj => hf j (mem_insert_of_mem hj))
    simpa [sum_insert hi] using affine_add h1 h2

theorem affine_sup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ → ℤ)
    (hf : ∀ i ∈ s, EventAffine (f i)) : EventAffine (fun n => s.sup' hs (fun i => f i n)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (mem_singleton_self _)
  | @cons i s hi hs ih =>
    have h1 := hf i (mem_cons_self _ _)
    have h2 := ih (fun j hj => hf j (mem_cons_of_mem hj))
    simpa only [Finset.cons_eq_insert, Finset.sup'_insert hs] using affine_max h1 h2

theorem affine_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ → ℤ)
    (hf : ∀ i ∈ s, EventAffine (f i)) : EventAffine (fun n => s.inf' hs (fun i => f i n)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (mem_singleton_self _)
  | @cons i s hi hs ih =>
    have h1 := hf i (mem_cons_self _ _)
    have h2 := ih (fun j hj => hf j (mem_cons_of_mem hj))
    simpa only [Finset.cons_eq_insert, Finset.inf'_insert hs] using affine_min h1 h2

theorem intersection_eq_interval {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (l u : ι → ℤ) :
    s.inf' hs (fun i => Icc (l i) (u i)) = Icc (s.sup' hs l) (s.inf' hs u) := by
  ext x
  simp only [mem_inf', mem_Icc, sup'_le_iff, le_inf'_iff]
  constructor
  · intro h; exact ⟨fun i hi=>(h i hi).1,fun i hi=>(h i hi).2⟩
  · intro h i hi; exact ⟨h.1 i hi,h.2 i hi⟩

theorem affine_interval_card {l u : ℕ → ℤ} (hl : EventAffine l) (hu : EventAffine u) :
    EventAffine (fun n => ((Icc (l n) (u n)).card : ℤ)) := by
  have h := affine_max (affine_const 0) (affine_sub (affine_add hu (affine_const 1)) hl)
  apply affine_congr _ h
  refine ⟨0,fun n _=>?_⟩
  rw [Int.card_Icc]
  omega

theorem affine_intersection_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (l u : ι → ℕ → ℤ) (hl : ∀ i ∈ s, EventAffine (l i)) (hu : ∀ i ∈ s, EventAffine (u i)) :
    EventAffine (fun n => ((s.inf' hs (fun i => Icc (l i n) (u i n))).card:ℤ)) := by
  apply affine_congr _ (affine_interval_card (affine_sup s hs l hl) (affine_inf s hs u hu))
  exact ⟨0,fun n _=>by rw [intersection_eq_interval]⟩

/-- A finite union of integer intervals with eventually affine endpoints has eventually affine cardinality. -/
theorem affine_union_card {ι : Type*} (s : Finset ι) (l u : ι → ℕ → ℤ)
    (hl : ∀ i ∈ s, EventAffine (l i)) (hu : ∀ i ∈ s, EventAffine (u i)) :
    EventAffine (fun n => ((s.biUnion (fun i => Icc (l i n) (u i n))).card:ℤ)) := by
  classical
  let P := s.powerset.filter (·.Nonempty)
  let F : {t // t ∈ P} → ℕ → ℤ := fun t n =>
    (-1:ℤ)^(t.val.card+1)*((t.val.inf' (mem_filter.mp t.property).2 (fun i=>Icc (l i n) (u i n))).card:ℤ)
  have hF : ∀ t : {t // t ∈ P}, EventAffine (F t) := by
    intro t
    have hsub := mem_powerset.mp (mem_filter.mp t.property).1
    exact affine_scale (affine_intersection_card t.val (mem_filter.mp t.property).2 l u
      (fun i hi=>hl i (hsub hi)) (fun i hi=>hu i (hsub hi))) _
  apply affine_congr _ (affine_sum Finset.univ F (fun t _=>hF t))
  refine ⟨0,fun n _=>?_⟩
  exact inclusion_exclusion_card_biUnion s (fun i => Icc (l i n) (u i n))

end InteriorBlocks
