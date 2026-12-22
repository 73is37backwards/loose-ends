module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Clipping
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

/-- Uniform reciprocal-prime PNT estimate, specialized to a fixed-width
interval at logarithmic height between 2W and 4W. -/
theorem reciprocal_interval_lower (W η U V m : ℝ)
    (hW:0<W) (hη:0<η) (hU:2*W≤U) (hV:V≤4*W)
    (hwidth:V-U=2*η)
    (hpnt: |m-(Real.log V-Real.log U)|≤η/(4*W)) :
    η/(4*W) ≤ m := by
  have hU0 : 0<U := by linarith
  have hV0 : 0<V := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hU0 hV0)
  rw [Real.log_div hU0.ne' hV0.ne'] at hlog
  have hfrac : η/(2*W) ≤ (V-U)/V := by
    rw [hwidth]
    apply (div_le_div_iff₀ (by positivity : 0<2*W) hV0).2
    nlinarith
  have hlog' : (V-U)/V≤Real.log V-Real.log U := by
    rw [sub_div,div_self hV0.ne']
    linarith
  have hpm := (abs_le.mp hpnt).1
  have hh : η/(2*W)=2*(η/(4*W)) := by ring
  linarith [hfrac.trans hlog']

def candidateAt {ι : Type*} [DecidableEq ι] (R : Finset ι) (ℓ : ι→ℝ)
    (z a c η : ℝ) : Finset ι :=
  R.filter (fun q=>z+a+c-η<ℓ q ∧ ℓ q≤z+a+c+η)

def candidateSet {ι : Type*} [DecidableEq ι] (R : Finset ι) (ℓ : ι→ℝ)
    (z c η : ℝ) (S : Finset ℝ) : Finset ι :=
  S.biUnion (fun a=>candidateAt R ℓ z a c η)

theorem candidate_mem {ι : Type*} [DecidableEq ι] {R : Finset ι} {ℓ:ι→ℝ}
    {z c η : ℝ} {S:Finset ℝ} {q:ι} :
    q∈candidateSet R ℓ z c η S ↔
      q∈R ∧ ∃ a∈S, z+a+c-η<ℓ q ∧ ℓ q≤z+a+c+η := by
  simp only [candidateSet,Finset.mem_biUnion,candidateAt,Finset.mem_filter]
  constructor
  · rintro ⟨a,ha,hq,h₁,h₂⟩
    exact ⟨hq,a,ha,h₁,h₂⟩
  · rintro ⟨hq,a,ha,h₁,h₂⟩
    exact ⟨a,ha,hq,h₁,h₂⟩

theorem candidate_sum_lower {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (ℓ weight : ι→ℝ) (z c η W : ℝ) (S : Finset ℝ)
    (hW:0<W) (hη:0<η) (hc:η<c) (hz₁:2*W≤z) (hz₂:z≤3*W)
    (hsep:separatedCenters η S) (hbound:∀ a∈S,0≤a ∧ a+c+η≤W)
    (hpnt : ∀ U V : ℝ, 2*W≤U → V≤4*W → V-U=2*η →
      |(∑ q∈R.filter (fun q=>U<ℓ q ∧ ℓ q≤V),weight q)-
          (Real.log V-Real.log U)|≤η/(4*W)) :
    (S.card:ℝ)*(η/(4*W)) ≤ ∑ q∈candidateSet R ℓ z c η S, weight q := by
  classical
  have hd : (↑S:Set ℝ).PairwiseDisjoint (fun a=>candidateAt R ℓ z a c η) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    exact (not_lt_of_ge (hsep a ha b hb hab)) (abs_lt.mpr (by
      have ha':=(Finset.mem_filter.mp hqa).2
      have hb':=(Finset.mem_filter.mp hqb).2
      constructor <;> linarith))
  unfold candidateSet
  rw [Finset.sum_biUnion hd]
  have hi : ∀ a∈S, η/(4*W)≤∑ q∈candidateAt R ℓ z a c η, weight q := by
    intro a ha
    obtain ⟨ha',ha''⟩ := hbound a ha
    apply reciprocal_interval_lower W η (z+a+c-η) (z+a+c+η) _ hW hη
    · linarith
    · linarith
    · ring
    · exact hpnt _ _ (by linarith) (by linarith) (by ring)
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hi

theorem recurrence_geometric (a : ℕ→ℝ) (ε γ : ℝ)
    (_hγ : 0≤γ) (hγ1 : γ≤1) (hrec : ∀ j,a (j+1)≤(1-γ)*a j+γ*ε) :
    ∀ j,a j≤ε+(1-γ)^j*(a 0-ε) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have H := hrec j
    have H' := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hγ1)
    rw [pow_succ]
    nlinarith

theorem recurrence_vanish (a : ℕ→ℝ) (ε γ m : ℝ)
    (hγ : 0<γ) (hγ1 : γ≤1)
    (hrec : ∀ j,a (j+1)≤(1-γ)*a j+γ*ε) (hm : ∀ j,m≤a j) :
    m≤ε := by
  have H := recurrence_geometric a ε γ hγ.le hγ1 hrec
  have hpow : Filter.Tendsto (fun j:ℕ=>(1-γ)^j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have ht : Filter.Tendsto (fun j:ℕ=>ε+(1-γ)^j*(a 0-ε)) Filter.atTop (nhds ε) := by
    simpa using (tendsto_const_nhds.add (hpow.mul tendsto_const_nhds))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun j=>(hm j).trans (H j))

/-- The uniform interval error follows by subtracting two cumulative
reciprocal-prime estimates. The constant may depend on the block cutoff. -/
theorem reciprocal_interval_error {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (ℓ weight : ι→ℝ) (U V D ε : ℝ) (hUV:U≤V)
    (hU : |(∑ q∈R.filter (fun q=>ℓ q≤U),weight q)-(Real.log U+D)|≤ε)
    (hV : |(∑ q∈R.filter (fun q=>ℓ q≤V),weight q)-(Real.log V+D)|≤ε) :
    |(∑ q∈R.filter (fun q=>U<ℓ q ∧ ℓ q≤V),weight q)-(Real.log V-Real.log U)|≤2*ε := by
  classical
  have H : R.filter (fun q=>ℓ q≤V) =
      R.filter (fun q=>ℓ q≤U) ∪ R.filter (fun q=>U<ℓ q ∧ ℓ q≤V) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hq,hV⟩
      rcases le_or_gt (ℓ q) U with h|h
      · exact Or.inl ⟨hq,h⟩
      · exact Or.inr ⟨hq,h,hV⟩
    · rintro (⟨hq,h⟩|⟨hq,_,h⟩)
      · exact ⟨hq,h.trans hUV⟩
      · exact ⟨hq,h⟩
  have hd : Disjoint (R.filter (fun q=>ℓ q≤U))
      (R.filter (fun q=>U<ℓ q ∧ ℓ q≤V)) := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact (not_lt_of_ge (Finset.mem_filter.mp hq).2) (Finset.mem_filter.mp hq').2.1
  rw [H,Finset.sum_union hd] at hV
  have H1:=abs_le.mp hU
  have H2:=abs_le.mp hV
  exact abs_le.mpr ⟨by linarith [H1.2,H2.1],by linarith [H1.1,H2.2]⟩

#print axioms reciprocal_interval_error
#print axioms reciprocal_interval_lower
#print axioms candidate_sum_lower
#print axioms recurrence_vanish
end
end Occupancy

