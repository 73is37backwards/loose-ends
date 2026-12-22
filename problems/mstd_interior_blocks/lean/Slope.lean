module

public import problems.mstd_interior_blocks.lean.AffineIntervals

@[expose] public section

namespace InteriorBlocks
open Finset

def HasSlope (a : ℤ) (f : ℕ → ℤ) : Prop :=
  ∃ b : ℤ, ∃ K : ℕ, ∀ n ≥ K, f n = a*(n:ℤ)+b

theorem slope_congr {a : ℤ} {f g : ℕ → ℤ} (h : ∃ K, ∀ n≥K, f n=g n)
    (hg : HasSlope a g) : HasSlope a f := by
  obtain ⟨K,h⟩ := h
  obtain ⟨b,L,hg⟩ := hg
  exact ⟨b,max K L,fun n hn=>(h n (le_trans (le_max_left _ _) hn)).trans (hg n (le_trans (le_max_right _ _) hn))⟩

theorem slope_base (a b : ℤ) : HasSlope a (fun n => a*(n:ℤ)+b) := ⟨b,0,by simp⟩

theorem slope_add {a c : ℤ} {f g : ℕ → ℤ} (hf : HasSlope a f) (hg : HasSlope c g) :
    HasSlope (a+c) (fun n => f n+g n) := by
  obtain ⟨b,K,hf⟩ := hf
  obtain ⟨d,L,hg⟩ := hg
  refine ⟨b+d,max K L,?_⟩
  intro n hn
  dsimp
  rw [hf n (le_trans (le_max_left _ _) hn),hg n (le_trans (le_max_right _ _) hn)]
  ring

theorem slope_scale {a : ℤ} {f : ℕ → ℤ} (hf : HasSlope a f) (c : ℤ) :
    HasSlope (c*a) (fun n => c*f n) := by
  obtain ⟨b,K,hf⟩ := hf
  refine ⟨c*b,K,?_⟩
  intro n hn; dsimp; rw [hf n hn]; ring

theorem slope_sub {a c : ℤ} {f g : ℕ → ℤ} (hf : HasSlope a f) (hg : HasSlope c g) :
    HasSlope (a-c) (fun n => f n-g n) := by
  simpa [sub_eq_add_neg] using slope_add hf (slope_scale hg (-1))

theorem slope_le {a c : ℤ} {f g : ℕ → ℤ} (hf : HasSlope a f) (hg : HasSlope c g)
    (hac : a<c) : ∃ K, ∀ n≥K, f n≤g n := by
  obtain ⟨b,K,hf⟩ := hf
  obtain ⟨d,L,hg⟩ := hg
  let M := max (max K L) (Int.natAbs (b-d)+1)
  refine ⟨M,?_⟩
  intro n hn
  have hK : K≤n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hL : L≤n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hN : Int.natAbs (b-d)+1≤n := le_trans (le_max_right _ _) hn
  have hN' : ((Int.natAbs (b-d)):ℤ) ≤ n := by exact_mod_cast (show Int.natAbs (b-d)≤n by omega)
  have hb : b-d ≤ ↑(Int.natAbs (b-d)) := Int.le_natAbs
  rw [hf n hK,hg n hL]
  have h1 : 1≤c-a := by omega
  have hn0 : 0≤(n:ℤ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hn0]

theorem slope_min {a c : ℤ} {f g : ℕ → ℤ} (hf : HasSlope a f) (hg : HasSlope c g) :
    HasSlope (min a c) (fun n => min (f n) (g n)) := by
  rcases lt_trichotomy a c with h|h|h
  · rw [min_eq_left h.le]
    obtain ⟨K,hK⟩ := slope_le hf hg h
    exact slope_congr ⟨K,fun n hn=>min_eq_left (hK n hn)⟩ hf
  · subst c
    rw [min_self]
    rcases affine_eventual_compare (show EventAffine f from ⟨a,hf⟩)
      (show EventAffine g from ⟨a,hg⟩) with ⟨K,hK⟩|⟨K,hK⟩
    · exact slope_congr ⟨K,fun n hn=>min_eq_left (hK n hn)⟩ hf
    · exact slope_congr ⟨K,fun n hn=>min_eq_right (hK n hn)⟩ hg
  · rw [min_eq_right h.le]
    obtain ⟨K,hK⟩ := slope_le hg hf h
    exact slope_congr ⟨K,fun n hn=>min_eq_right (hK n hn)⟩ hg

theorem slope_max {a c : ℤ} {f g : ℕ → ℤ} (hf : HasSlope a f) (hg : HasSlope c g) :
    HasSlope (max a c) (fun n => max (f n) (g n)) := by
  rcases lt_trichotomy a c with h|h|h
  · rw [max_eq_right h.le]
    obtain ⟨K,hK⟩ := slope_le hf hg h
    exact slope_congr ⟨K,fun n hn=>max_eq_right (hK n hn)⟩ hg
  · subst c
    rw [max_self]
    rcases affine_eventual_compare (show EventAffine f from ⟨a,hf⟩)
      (show EventAffine g from ⟨a,hg⟩) with ⟨K,hK⟩|⟨K,hK⟩
    · exact slope_congr ⟨K,fun n hn=>max_eq_right (hK n hn)⟩ hg
    · exact slope_congr ⟨K,fun n hn=>max_eq_left (hK n hn)⟩ hf
  · rw [max_eq_left h.le]
    obtain ⟨K,hK⟩ := slope_le hg hf h
    exact slope_congr ⟨K,fun n hn=>max_eq_left (hK n hn)⟩ hf

theorem slope_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ) (f : ι → ℕ → ℤ)
    (hf : ∀ i ∈ s, HasSlope (a i) (f i)) :
    HasSlope (∑ i ∈ s, a i) (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using slope_base 0 0
  | @insert i s hi ih =>
    have h1 := hf i (mem_insert_self _ _)
    have h2 := ih (fun j hj => hf j (mem_insert_of_mem hj))
    simpa [sum_insert hi] using slope_add h1 h2

theorem slope_sup {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℤ) (f : ι → ℕ → ℤ) (hf : ∀ i ∈ s, HasSlope (a i) (f i)) :
    HasSlope (s.sup' hs a) (fun n => s.sup' hs (fun i => f i n)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (mem_singleton_self _)
  | @cons i s hi hs ih =>
    have h1 := hf i (mem_cons_self _ _)
    have h2 := ih (fun j hj => hf j (mem_cons_of_mem hj))
    simpa only [Finset.cons_eq_insert, Finset.sup'_insert hs] using slope_max h1 h2

theorem slope_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℤ) (f : ι → ℕ → ℤ) (hf : ∀ i ∈ s, HasSlope (a i) (f i)) :
    HasSlope (s.inf' hs a) (fun n => s.inf' hs (fun i => f i n)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (mem_singleton_self _)
  | @cons i s hi hs ih =>
    have h1 := hf i (mem_cons_self _ _)
    have h2 := ih (fun j hj => hf j (mem_cons_of_mem hj))
    simpa only [Finset.cons_eq_insert, Finset.inf'_insert hs] using slope_min h1 h2

theorem slope_interval_card {a c : ℤ} {l u : ℕ → ℤ} (hl : HasSlope a l) (hu : HasSlope c u) :
    HasSlope ((Icc a (c-1)).card : ℤ) (fun n => ((Icc (l n) (u n)).card : ℤ)) := by
  have h : HasSlope (max 0 (c-a)) (fun n => max 0 (u n+1-l n)) := by
    simpa using slope_max (slope_base 0 0) (slope_sub (slope_add hu (slope_base 0 1)) hl)
  have heq : ((Icc a (c-1)).card : ℤ)=max 0 (c-a) := by
    rw [Int.card_Icc]; omega
  rw [heq]
  apply slope_congr _ h
  refine ⟨0,fun n _=>?_⟩
  rw [Int.card_Icc]; omega

theorem slope_intersection_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a c : ι → ℤ) (l u : ι → ℕ → ℤ)
    (hl : ∀ i ∈ s, HasSlope (a i) (l i)) (hu : ∀ i ∈ s, HasSlope (c i) (u i)) :
    HasSlope ((s.inf' hs (fun i => Icc (a i) (c i-1))).card : ℤ)
        (fun n => ((s.inf' hs (fun i=>Icc (l i n) (u i n))).card:ℤ)) := by
  have e : s.inf' hs (fun i=>c i-1) = s.inf' hs c - 1 := by
    apply le_antisymm
    · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hs c
      rw [he]
      exact inf'_le _ hi
    · rw [le_inf'_iff]
      intro i hi
      have hh := inf'_le c hi
      omega
  rw [intersection_eq_interval, e]
  apply slope_congr _ (slope_interval_card (slope_sup s hs a l hl) (slope_inf s hs c u hu))
  exact ⟨0,fun n _=>by rw [intersection_eq_interval]⟩

/-- The eventual slope equals the number of unit cells covered by the intervals
with endpoint slopes, treating their upper endpoints as excluded. -/
theorem slope_union_card {ι : Type*} (s : Finset ι) (a c : ι → ℤ)
    (l u : ι → ℕ → ℤ) (hl : ∀ i ∈ s, HasSlope (a i) (l i))
    (hu : ∀ i ∈ s, HasSlope (c i) (u i)) :
    HasSlope ((s.biUnion (fun i=>Icc (a i) (c i-1))).card : ℤ)
      (fun n=>((s.biUnion (fun i=>Icc (l i n) (u i n))).card:ℤ)) := by
  classical
  let P := s.powerset.filter (·.Nonempty)
  let A : {t // t ∈ P} → ℤ := fun t =>
    (-1:ℤ)^(t.val.card+1)*((t.val.inf' (mem_filter.mp t.property).2 (fun i=>Icc (a i) (c i-1))).card:ℤ)
  let F : {t // t ∈ P} → ℕ → ℤ := fun t n =>
    (-1:ℤ)^(t.val.card+1)*((t.val.inf' (mem_filter.mp t.property).2 (fun i=>Icc (l i n) (u i n))).card:ℤ)
  have hF : ∀ t : {t // t ∈ P}, HasSlope (A t) (F t) := by
    intro t
    have hsub := mem_powerset.mp (mem_filter.mp t.property).1
    exact slope_scale (slope_intersection_card t.val (mem_filter.mp t.property).2 a c l u
      (fun i hi=>hl i (hsub hi)) (fun i hi=>hu i (hsub hi))) _
  have hA : ((s.biUnion (fun i=>Icc (a i) (c i-1))).card : ℤ) = ∑ t : {t // t ∈ P}, A t := by
    exact inclusion_exclusion_card_biUnion s (fun i=>Icc (a i) (c i-1))
  rw [hA]
  apply slope_congr _ (slope_sum Finset.univ A F (fun t _=>hF t))
  refine ⟨0,fun n _=>?_⟩
  exact inclusion_exclusion_card_biUnion s (fun i=>Icc (l i n) (u i n))

end InteriorBlocks
