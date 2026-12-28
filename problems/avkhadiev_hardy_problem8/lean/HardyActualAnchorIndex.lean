module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceConclusion
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetLift
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingBounds
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift
public import Mathlib.Basic.Denumerable
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory Filter Function
open scoped ENNReal NNReal Topology
namespace HardyActualAnchorIndex
noncomputable section
open Classical
open HardyAnchorGeometry HardyAnchorNetGeometry HardyAnchorNetLift HardyPeriodicAttractor
open HardyObstacleDetour HardyRetainedPrisms HardyIFSAttractor
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
open HardyGlobalPathLift
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev AIndex := Z × List J

local instance : Finite J := sites_finite
local instance : Fintype J := HardyBranchingCertificate.instFintypeSite
local instance : Nonempty J := HardyBranchingCertificate.literal_retained_nonempty

/-- Countable enumeration of all periods and all finite words, without
discarding any copy or word. -/
def enum : ℕ ≃ AIndex := Classical.choice (inferInstance : Nonempty (ℕ ≃ AIndex))

def anchorN (i : ℕ) : E := anchor (enum i).1 (enum i).2
def depth (i : ℕ) : ℕ := (enum i).2.length
def scale (i : ℕ) : ℝ := a^depth i

def child : ℕ×J ↪ ℕ where
  toFun k := enum.symm ((enum k.1).1,(enum k.1).2++[k.2])
  inj' := by
    intro x y h
    have hh := enum.symm.injective h
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    have hl := congrArg List.length h2
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hl
    have hlen : (enum x.1).2.length=(enum y.1).2.length := Nat.add_right_cancel hl
    have he := List.append_inj h2 hlen
    have hxy : enum x.1 = enum y.1 := Prod.ext h1 he.1
    exact Prod.ext (enum.injective hxy) (List.cons.inj he.2).1

theorem child_enum (i : ℕ) (j : J) :
    enum (child (i,j)) = ((enum i).1,(enum i).2++[j]) := by
  change enum (enum.symm _) = _
  exact enum.apply_symm_apply _

theorem scale_pos (i : ℕ) : 0 < scale i := pow_pos a_pos _
theorem scale_le_one (i : ℕ) : scale i ≤ 1 := pow_le_one₀ a_pos.le a_le_one

theorem child_scale (i : ℕ) (j : J) : scale (child (i,j))=a*scale i := by
  unfold scale depth
  rw [child_enum,List.length_append,List.length_singleton,pow_succ,mul_comm]

theorem anchor_clearance (i : ℕ) :
    H*scale i ≤ infDist (anchorN i) globalF ∧
      infDist (anchorN i) globalF ≤ (H+3)*scale i := by
  exact actual_anchor_clearance HardyBranchingCertificate.literal_retained_nonempty (enum i).1 (enum i).2

theorem anchor_positive (i : ℕ) : 0 < infDist (anchorN i) globalF :=
  (mul_pos H_pos (scale_pos i)).trans_le (anchor_clearance i).1

theorem anchor_compl (i : ℕ) : anchorN i ∈ globalFᶜ :=
  (globalF_closed.notMem_iff_infDist_pos globalF_ne).2 (anchor_positive i)

theorem a_lt_one : a < 1 := by unfold a; norm_num

/-- Finite words with bounded length form a finite set. -/
theorem finite_words_le (n : ℕ) : {w : List J | w.length≤n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List J)).subset
    intro w hw
    simpa using hw
  | succ n ih =>
    let S : Set (J×List J) := Set.univ ×ˢ {w | w.length≤n}
    have hS : S.Finite := Set.finite_univ.prod ih
    apply ((hS.image (fun z : J×List J => z.1::z.2)).union (Set.finite_singleton [])).subset
    intro w hw
    cases w with
    | nil => exact Or.inr rfl
    | cons j w =>
      exact Or.inl ⟨(j,w),⟨Set.mem_univ _,Nat.le_of_succ_le_succ hw⟩,rfl⟩

/-- A word-anchor stays within H+3 of its period center. -/
theorem anchor_period_dist (z : Z) (w : List J) :
    dist (anchor z w) (WithLp.toLp 2 (HardyPeriodicAttractor.center T z) : E) ≤ H+3 := by
  unfold anchor
  rw [← euclideanDist_eq_PiL2,G_apply]
  have he := euclidean_translate (HardyPeriodicAttractor.center T z) (W w o) 0
  rw [add_zero] at he
  rw [he]
  have hW := W_similarity w o 0
  rw [o_norm] at hW
  have hW0 := W_into w 0 zero_mem_P
  have hh := root_euclidean_radius (W w 0) hW0
  have htri := euclidean_triangle (W w o) (W w 0) 0
  have hpow : a^w.length ≤ 1 := pow_le_one₀ a_pos.le a_le_one
  nlinarith [mul_le_mul_of_nonneg_right hpow H_pos.le]

/-- Every compact subset of Ω contains only finitely many actual word
anchors. Depth is bounded by the positive minimum clearance and the
period index by bounded Euclidean position. -/
theorem anchor_locallyFinite (K : Set E) (hK : IsCompact K) (hsub : K ⊆ globalFᶜ) :
    {i : ℕ | anchorN i∈K}.Finite := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne (continuous_infDist_pt globalF).continuousOn
    let m := infDist x globalF
    have hm : 0 < m := (globalF_closed.notMem_iff_infDist_pos globalF_ne).mp (hsub hx)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one a_pos.le a_lt_one
    have hev : ∀ᶠ n : ℕ in atTop, a^n < m/(H+3) :=
      hpow.eventually (gt_mem_nhds (div_pos hm (by linarith [H_pos])))
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun x : E => x) K)
    let S : Set AIndex := {z | ‖HardyPeriodicAttractor.center T z‖≤R+H+3} ×ˢ {w | w.length≤N}
    have hS : S.Finite := (bounded_centers_finite T_pos (R+H+3)).prod (finite_words_le N)
    apply (hS.preimage enum.injective.injOn).subset
    intro i hi
    have hm' : m ≤ infDist (anchorN i) globalF := hmin hi
    have hdepth : depth i≤N := by
      by_contra! h
      have hh := hN (depth i) h.le
      have hh' := (lt_div_iff₀ (by linarith [H_pos] : 0<H+3)).mp hh
      have ha := (anchor_clearance i).2
      unfold scale at ha
      nlinarith
    have hpos := anchor_period_dist (enum i).1 (enum i).2
    have hanchor : ‖anchorN i‖ ≤ R := hR (anchorN i) hi
    change dist (anchorN i) _ ≤ H+3 at hpos
    have hdist : ‖(WithLp.toLp 2 (HardyPeriodicAttractor.center T (enum i).1) : E)‖ ≤ R+H+3 := by
      have hh := dist_triangle (WithLp.toLp 2 (HardyPeriodicAttractor.center T (enum i).1) : E) (anchorN i) 0
      rw [dist_zero_right,dist_zero_right,dist_comm _ (anchorN i)] at hh
      linarith
    have hcoord : ‖HardyPeriodicAttractor.center T (enum i).1‖ ≤
        ‖(WithLp.toLp 2 (HardyPeriodicAttractor.center T (enum i).1) : E)‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro j
      exact PiLp.norm_apply_le (WithLp.toLp 2 (HardyPeriodicAttractor.center T (enum i).1)) j
    exact ⟨hcoord.trans hdist,hdepth⟩
  · have hK0 : K = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [hK0]

#print axioms child_scale
#print axioms anchor_clearance
#print axioms anchor_compl
#print axioms anchor_period_dist
#print axioms anchor_locallyFinite
end
end HardyActualAnchorIndex

end AvkhadievHardyProblem8
