module
public import problems.hollom_portier_souza_near_critical.lean.PairingFromAngles
public import problems.hollom_portier_souza_near_critical.lean.LiAnglePairing
public import problems.hollom_portier_souza_near_critical.lean.LiDisplacement
public import problems.hollom_portier_souza_near_critical.lean.LiChordMass
@[expose] public section

namespace RLONearCritical
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Every member of a subfamily completed by s contributes its entire
length to the clamped prefix sum. -/
theorem completed_arc_lengths_le_prefix {m:ℕ}(lo hi:Fin m→ℝ)(s:ℝ)
    (J:Finset (Fin m))(hOrder:∀ i,lo i≤hi i)(hEnd:∀ i∈J,hi i≤s):
    (∑ i∈J,(hi i-lo i))≤prefixLength m lo hi s := by
  calc
    _ = ∑ i∈J,max 0 (min s (hi i)-lo i) := by
      apply sum_congr rfl
      intro i hiJ
      rw [min_eq_right (hEnd i hiJ),max_eq_right (sub_nonneg.mpr (hOrder i))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _=>le_max_left 0 _)

/-- Turning the clamped prefix bounds into the discrete endpoint bounds
used by the weighted geometry requires only monotonicity of the endpoints. -/
theorem discrete_prefix_suffix {m:ℕ}(lo hi:Fin m→ℝ)
    (hrange:∀ j,0≤lo j ∧ lo j≤hi j ∧ hi j≤Real.pi)
    (hseq:∀ i j,i<j→hi i≤lo j)
    (hp:∀ s:ℝ,0≤s→2*prefixLength m lo hi s≤s)
    (hs:∀ s:ℝ,0≤s→2*prefixLength m (fun j=>Real.pi-hi j) (fun j=>Real.pi-lo j) s≤s):
    (∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi i-lo i))≤hi j) ∧
    (∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>j ≤ i),(hi i-lo i))≤Real.pi-lo j) ∧
    (∑ i:Fin m,(hi i-lo i))≤Real.pi/2 := by
  refine ⟨?_,?_,?_⟩
  · intro j
    have H:=completed_arc_lengths_le_prefix lo hi (hi j) (univ.filter (fun i:Fin m=>i≤j))
      (fun i=>(hrange i).2.1) (by
        intro i hiJ
        have hij: i≤j := (mem_filter.mp hiJ).2
        rcases lt_or_eq_of_le hij with h|h
        · exact (hseq i j h).trans (hrange j).2.1
        · subst i; rfl)
    linarith [hp (hi j) ((hrange j).1.trans (hrange j).2.1)]
  · intro j
    let lo':Fin m→ℝ:=fun i=>Real.pi-hi i
    let hi':Fin m→ℝ:=fun i=>Real.pi-lo i
    let J:Finset (Fin m):=univ.filter (fun i:Fin m=>j ≤ i)
    have he:∀i∈J,hi' i≤Real.pi-lo j := by
      intro i hiJ
      have hij:j ≤ i := (mem_filter.mp hiJ).2
      change Real.pi-lo i≤Real.pi-lo j
      rcases lt_or_eq_of_le hij with h|h
      · have H:lo j≤lo i := (hrange j).2.1.trans (hseq j i h)
        linarith
      · subst i; rfl
    have H:=completed_arc_lengths_le_prefix lo' hi' (Real.pi-lo j) J
      (fun i=>sub_le_sub_left (hrange i).2.1 _) he
    have hL:(∑ i∈J,(hi' i-lo' i))=∑ i∈J,(hi i-lo i) := by
      apply sum_congr rfl
      intro i _
      dsimp [hi',lo']
      ring
    rw [hL] at H
    have K:=hs (Real.pi-lo j) (sub_nonneg.mpr ((hrange j).2.1.trans (hrange j).2.2))
    change 2*prefixLength m lo' hi' (Real.pi-lo j)≤Real.pi-lo j at K
    change 2*(∑ i∈J,(hi i-lo i))≤Real.pi-lo j
    linarith
  · have H:=completed_arc_lengths_le_prefix lo hi Real.pi univ (fun i=>(hrange i).2.1)
      (fun i _=>(hrange i).2.2)
    linarith [hp Real.pi Real.pi_pos.le]

/-- Completely discharge the angle interface using the finite minimizing
anchor construction, the discrete displacement proof, and the elementary
stadium consequence. No source premise remains. -/
theorem liAngles : LiAnglePremise := by
  intro m θ hθ
  obtain ⟨e,β,g,hz,hπ,hmono,hβ,hend,hseq,hp,hs⟩:=optimal_projective_pairing m θ hθ
  refine ⟨β,e,g,hz,hβ,hend,?_⟩
  let lo:Fin m→ℝ:=angleLo β
  let hi:Fin m→ℝ:=angleHi β
  have hrange:∀ j,0≤lo j ∧ lo j≤hi j ∧ hi j≤Real.pi := by
    intro j
    have H:=hend j
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  obtain ⟨hprefix,hsuffix,hLength⟩ := discrete_prefix_suffix lo hi hrange hseq hp hs
  have hDis:LiDisplacement (chordA lo hi) (chordB lo hi) :=
    prefix_suffix_displacement lo hi hrange hprefix hsuffix
  exact li_conditions_from_arc_length lo hi hrange hLength hDis

theorem liPairing : LiPairingPremise := liPairing_of_angle_premise liAngles

#print axioms completed_arc_lengths_le_prefix
#print axioms discrete_prefix_suffix
#print axioms liAngles
#print axioms liPairing
end
end RLONearCritical
