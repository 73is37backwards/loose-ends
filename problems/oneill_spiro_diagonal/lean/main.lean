module

public import problems.oneill_spiro_diagonal.lean.d1_finite_gap
public import problems.oneill_spiro_diagonal.lean.d2_count

/-!
Neither convex-geometric diagonal pattern in Question 1 of O'Neill and Spiro
has saturation number asymptotic to n²/6. The D₁ bound holds for every sufficiently
large host; the D₂ construction gives a counterexample to the proposed asymptotic
along the multiples of 30.
-/

@[expose] public section

namespace ConvexDiagonal

open Finset
open scoped Classical

/-- Strict asymptotic gap for the opposite-side shared-diagonal saturation question. Every
inclusion-maximal D₁-free family on n cyclically ordered vertices obeys the bound, with no
auxiliary hypotheses or asymptotic assumptions. -/
theorem oneill_spiro_D1_gap {n : ℕ} (hn : 10^12≤n)
    (H : Finset (Finset (Fin n))) (hs : D1Saturated H) :
    (1/6+1/1000000000000 : ℝ)*n^2 < H.card := by
  classical
  apply finite_gap_from_mixing hn H hs
  have law (a b : Fin n) (ne : a≠b) :
      decide (Active H {a,b})=true ↔ used H a b=1 := by
    simpa using active_iff_used hs ne
  simpa only [Bad,Host,card_univ,Fintype.card_fin] using
    mixed_count (univ : Finset (Fin n)) H (fun p => decide (Active H p)) law

/-- There is a D₁-saturated family on every finite cyclic host. -/
theorem d1_sat_exists (n : ℕ) : ∃ H : Finset (Finset (Fin n)), D1Saturated H := by
  classical
  let G := ((univ : Finset (Finset (Fin n))).powerset).filter
    (fun H => (∀ T ∈ H, T.card = 3) ∧ ¬ OppConflict H)
  have he : ∅ ∈ G := mem_filter.mpr ⟨empty_mem_powerset _, by simp [OppConflict,HasTri]⟩
  obtain ⟨H,hH,hMax⟩ := exists_max_image G Finset.card ⟨∅,he⟩
  have ⟨hc,hfree⟩ := (mem_filter.mp hH).2
  refine ⟨H,hc,hfree,?_⟩
  intro a b c cyc miss
  by_contra nf
  have distinct : a≠b ∧ a≠c ∧ b≠c := by
    unfold CCW at cyc
    grind
  have hcard : ({a,b,c}:Finset (Fin n)).card = 3 := by
    obtain ⟨ab,ac,bc⟩ := distinct
    simp [ab,ac,bc]
  have next : insert {a,b,c} H ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,nf⟩
    intro T hT
    rcases mem_insert.mp hT with rfl | inH
    · exact hcard
    · exact hc T inH
  have contradiction := hMax _ next
  rw [card_insert_of_notMem miss] at contradiction
  omega

/-- The minimum possible number of triangles in a D₁-saturated family. -/
noncomputable def d1SatNum (n : ℕ) : ℕ :=
  sInf {k | ∃ H : Finset (Finset (Fin n)), D1Saturated H ∧ H.card = k}

/-- Negation of convergence to 1/6 for D₁, in elementary epsilon–N form. -/
theorem oneill_spiro_D1_not_asymptotic :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(d1SatNum n : ℝ) / (n : ℝ)^2 - (1/6 : ℝ)| < ε) := by
  intro conv
  obtain ⟨N,hN⟩ := conv (1/1000000000000) (by norm_num)
  let n := max N (10^12)
  have hn : 10^12 ≤ n := le_max_right _ _
  have hnN : N ≤ n := le_max_left _ _
  have hnpos : 0 < n := by omega
  have hr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  obtain ⟨H₀,h₀⟩ := d1_sat_exists n
  have nonempty : {k | ∃ H : Finset (Finset (Fin n)), D1Saturated H ∧ H.card = k}.Nonempty :=
    ⟨H₀.card,H₀,h₀,rfl⟩
  obtain ⟨H,hs,hcard⟩ := Nat.sInf_mem nonempty
  have hg := oneill_spiro_D1_gap hn H hs
  have hdiv : (1/6+1/1000000000000 : ℝ) < (d1SatNum n : ℝ)/(n : ℝ)^2 := by
    apply (lt_div_iff₀ (pow_pos hr 2)).mpr
    change H.card = d1SatNum n at hcard
    simpa [←hcard] using hg
  have hup := (abs_lt.mp (hN n hnN)).2
  linarith only [hdiv,hup]

/-- There is a D₂-saturated family on every finite cyclic host. -/
theorem d2_sat_exists (n : ℕ) : ∃ H : Finset (Finset (Fin n)), D2Saturated H := by
  classical
  let G := ((univ : Finset (Finset (Fin n))).powerset).filter
    (fun H => (∀ T ∈ H, T.card = 3) ∧ ¬ SameConflict H)
  have he : ∅ ∈ G := mem_filter.mpr ⟨empty_mem_powerset _, by simp [SameConflict,HasTri]⟩
  obtain ⟨H,hH,hMax⟩ := exists_max_image G Finset.card ⟨∅,he⟩
  have ⟨hc,hfree⟩ := (mem_filter.mp hH).2
  refine ⟨H,hc,hfree,?_⟩
  intro a b c cyc miss
  by_contra nf
  have distinct : a≠b ∧ a≠c ∧ b≠c := by
    unfold CCW at cyc
    grind
  have hcard : ({a,b,c}:Finset (Fin n)).card = 3 := by
    obtain ⟨ab,ac,bc⟩ := distinct
    simp [ab,ac,bc]
  have next : insert {a,b,c} H ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,nf⟩
    intro T hT
    rcases mem_insert.mp hT with rfl | inH
    · exact hcard
    · exact hc T inH
  have contradiction := hMax _ next
  rw [card_insert_of_notMem miss] at contradiction
  omega

/-- The minimum possible number of triangles in a D₂-saturated family. -/
noncomputable def d2SatNum (n : ℕ) : ℕ :=
  sInf {k | ∃ H : Finset (Finset (Fin n)), D2Saturated H ∧ H.card = k}

/-- Negation of convergence to 1/6, written in the elementary epsilon–N form. -/
theorem oneill_spiro_D2_not_asymptotic :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(d2SatNum n : ℝ) / (n : ℝ)^2 - (1/6 : ℝ)| < ε) := by
  intro conv
  obtain ⟨N,hN⟩ := conv (1/360) (by norm_num)
  obtain ⟨n,hn,H,hs,hb⟩ := oneill_spiro_D2_arbitrarily_large (max N 1)
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hm : d2SatNum n ≤ H.card := by
    exact Nat.sInf_le (show H.card ∈ {k | ∃ J : Finset (Finset (Fin n)),
        D2Saturated J ∧ J.card = k} from ⟨H,hs,rfl⟩)
  have hb' : (180 : ℝ) * (H.card : ℝ) ≤ 29*(n : ℝ)^2 := by exact_mod_cast hb
  have hm' : (d2SatNum n : ℝ) ≤ H.card := by exact_mod_cast hm
  have hi : (d2SatNum n : ℝ)/(n : ℝ)^2 ≤ 29/180 := by
    apply (div_le_iff₀ (pow_pos hr 2)).mpr
    nlinarith only [hb',hm']
  have hl := (abs_lt.mp (hN n hnN)).1
  linarith only [hi,hl]

/-- Convergence of the normalised saturation function to the coefficient in Question 1. -/
def HasQuadraticSixth (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |(f n : ℝ) / (n : ℝ)^2 - (1/6 : ℝ)| < ε

/-- The answer to Question 1 is no for both diagonal patterns. -/
theorem oneill_spiro_question_1 :
    (¬ HasQuadraticSixth d1SatNum) ∧ (¬ HasQuadraticSixth d2SatNum) :=
  ⟨oneill_spiro_D1_not_asymptotic,oneill_spiro_D2_not_asymptotic⟩

end ConvexDiagonal
