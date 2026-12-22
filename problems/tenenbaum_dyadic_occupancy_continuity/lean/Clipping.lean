module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Geometry
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def separatedCenters (η : ℝ) (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*η ≤ |x-y|

theorem maximal_separated (η : ℝ) (hη : 0<η) (T : Finset ℝ) :
    ∃ S : Finset ℝ, S⊆T ∧ separatedCenters η S ∧
      ∀ x∈T, ∃ a∈S, |x-a|<2*η := by
  classical
  let F:=T.powerset.filter (separatedCenters η)
  have hF : F.Nonempty := ⟨∅,by simp [F,separatedCenters]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hs : S⊆T ∧ separatedCenters η S := by simpa [F] using hS
  refine ⟨S,hs.1,hs.2,?_⟩
  intro x hx
  by_contra hn
  push Not at hn
  have hxs : x∉S := by intro H; specialize hn x H; simp at hn; linarith
  have hi : insert x S ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx,hs.1⟩),?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hax|ha'
    · subst a
      rcases Finset.mem_insert.mp hb with hbx|hb'
      · exact (hab hbx.symm).elim
      · exact hn b hb'
    · rcases Finset.mem_insert.mp hb with hbx|hb'
      · subst b
        rw [abs_sub_comm]
        exact hn a ha'
      · exact hs.2 a ha' b hb' hab
  have h := hmax (insert x S) hi
  rw [Finset.card_insert_of_notMem hxs] at h
  omega

def ratioCover (η : ℝ) (T : Finset ℝ) : Set ℝ :=
  ⋃ a∈T, Ico (a-η) (a+η)

theorem ratioCover_mem {η x : ℝ} {T : Finset ℝ} :
    x∈ratioCover η T ↔ ∃ a∈T,a-η≤x ∧ x<a+η := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hat,hxa⟩:=Set.mem_iUnion.mp ha
    exact ⟨a,hat,hxa.1,hxa.2⟩
  · rintro ⟨a,ha,h₁,h₂⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,h₁,h₂⟩⟩

theorem ratioCover_finite (η : ℝ) (T : Finset ℝ) :
    volume (ratioCover η T) ≠ ⊤ := by
  have he : ratioCover η T = cover (2*η) (T.image (fun a=>a-η)) := by
    ext x; simp only [ratioCover_mem,cover_mem,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,h₁,h₂⟩
      exact ⟨a-η,⟨a,ha,rfl⟩,h₁,by linarith⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,h₁,h₂⟩
      exact ⟨a,ha,h₁,by linarith⟩
  rw [he]; exact cover_finite _ _

/-- Select wide disjoint positive intervals after shifting a symmetric
finite ratio family. Boundary loss and expansion factors are explicit. -/
theorem clipped_centers
    (η c W : ℝ) (hη:0<η) (hc:η<c) (hW:c+η≤W)
    (T : Finset ℝ) (hsym : ∀ a∈T,-a∈T) (hbound : ∀ a∈T,|a|≤W) :
    ∃ S : Finset ℝ, S⊆T ∧ separatedCenters η S ∧
      (∀ a∈S, 0≤a ∧ a+c+η≤W) ∧
      volume.real (ratioCover η T) ≤ 12*η*(S.card:ℝ)+2*(c+3*η) := by
  classical
  let U:=T.filter (fun a=>0≤a ∧ a+c+η≤W)
  obtain ⟨S,hS,hsep,hnear⟩:=maximal_separated η hη U
  have hsub : S⊆T := hS.trans (Finset.filter_subset _ _)
  have hsb : ∀ a∈S,0≤a ∧ a+c+η≤W := by
    intro a ha
    exact (Finset.mem_filter.mp (hS ha)).2
  refine ⟨S,hsub,hsep,hsb,?_⟩
  let E : ℝ → Set ℝ := fun a=>Icc (a-3*η) (a+3*η) ∪ Icc (-a-3*η) (-a+3*η)
  let J : Set ℝ := Icc (W-c-2*η) (W+η) ∪ Icc (-W-η) (-W+c+2*η)
  have hcov : ratioCover η T ⊆ (⋃ a∈S,E a) ∪ J := by
    intro x hx
    obtain ⟨b,hb,hx₁,hx₂⟩ := ratioCover_mem.mp hx
    have hab : |b|∈T := by
      rcases le_total 0 b with h|h
      · simpa [abs_of_nonneg h] using hb
      · simpa [abs_of_nonpos h] using hsym b hb
    by_cases h : |b|+c+η≤W
    · obtain ⟨a,ha,hd⟩:=hnear |b| (Finset.mem_filter.mpr ⟨hab,abs_nonneg _,h⟩)
      have hd' := abs_lt.mp hd
      apply Or.inl
      refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,?_⟩⟩
      change x∈Icc (a-3*η) (a+3*η) ∪ Icc (-a-3*η) (-a+3*η)
      rcases le_total 0 b with hb'|hb'
      · rw [abs_of_nonneg hb'] at hd'
        exact Or.inl ⟨by linarith,by linarith⟩
      · rw [abs_of_nonpos hb'] at hd'
        exact Or.inr ⟨by linarith,by linarith⟩
    · have hbb:=abs_le.mp (hbound b hb)
      apply Or.inr
      change x∈Icc (W-c-2*η) (W+η) ∪ Icc (-W-η) (-W+c+2*η)
      rcases le_total 0 b with hb'|hb'
      · rw [abs_of_nonneg hb'] at h
        exact Or.inl ⟨by linarith,by linarith⟩
      · rw [abs_of_nonpos hb'] at h
        exact Or.inr ⟨by linarith,by linarith⟩
  have hfin : volume ((⋃ a∈S,E a) ∪ J)≠⊤ := by
    apply measure_ne_top_of_subset (s:=Icc (-W-3*η-c) (W+3*η+c))
    · intro x hx
      rcases hx with hx|hx
      · obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hx
        obtain ⟨ha',hx⟩:=Set.mem_iUnion.mp ha
        have hbb:=abs_le.mp (hbound a (hsub ha'))
        change x∈Icc (a-3*η) (a+3*η) ∪ Icc (-a-3*η) (-a+3*η) at hx
        rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
      · change x∈Icc (W-c-2*η) (W+η) ∪ Icc (-W-η) (-W+c+2*η) at hx
        rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
    · simp [Real.volume_Icc]
  have hE : ∀ a:ℝ,volume.real (E a)≤12*η := by
    intro a
    have H:=measureReal_union_le (μ:=volume) (Icc (a-3*η) (a+3*η)) (Icc (-a-3*η) (-a+3*η))
    rw [Real.volume_real_Icc_of_le (by linarith : a-3*η≤a+3*η),Real.volume_real_Icc_of_le (by linarith : -a-3*η≤ -a+3*η)] at H
    exact H.trans (by linarith)
  have hJ : volume.real J≤2*(c+3*η) := by
    have H:=measureReal_union_le (μ:=volume) (Icc (W-c-2*η) (W+η)) (Icc (-W-η) (-W+c+2*η))
    rw [Real.volume_real_Icc_of_le (by linarith : W-c-2*η≤W+η),Real.volume_real_Icc_of_le (by linarith : -W-η≤ -W+c+2*η)] at H
    exact H.trans (by linarith)
  calc
    _ ≤ volume.real ((⋃ a∈S,E a) ∪ J) := measureReal_mono hcov hfin
    _ ≤ volume.real (⋃ a∈S,E a)+volume.real J := measureReal_union_le _ _
    _ ≤ (∑ a∈S, volume.real (E a))+2*(c+3*η) :=
      add_le_add (measureReal_biUnion_finset_le S E) hJ
    _ ≤ (∑ _a∈S,12*η)+2*(c+3*η) := add_le_add_left (Finset.sum_le_sum fun a _=>hE a) _
    _ = _ := by simp; ring

#print axioms maximal_separated
#print axioms clipped_centers
end
end Occupancy

