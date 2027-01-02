module
public import problems.erdos_renyi_sos_diameter_four.lean.CoreSize
public import problems.erdos_renyi_sos_diameter_four.lean.CoreRank
public import problems.erdos_renyi_sos_diameter_four.lean.FarHub
@[expose] public section

namespace ERSDiameterFour
open SimpleGraph Finset
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

theorem core_far_hub {k:ℕ} (hG:Admissible k G) (hk:60≤k) (h:coreVertices G) :
    ((coreGraph G).neighborFinset h ∩ leafParents G).card≤excess G+1 := by
  let S := (coreGraph G).neighborFinset h ∩ leafParents G
  let emb : coreVertices G ↪ V := Function.Embedding.subtype (·∈coreVertices G)
  obtain ⟨z,hz⟩:=distant_vertex G hG hk h
  have hh:=far_hub_surplus G hG hz (S.map emb) (by
    intro s hs
    obtain ⟨t,ht,he⟩:=mem_map.mp hs
    change (t:V)=s at he
    subst s
    obtain ⟨ha,hp⟩:=mem_inter.mp ht
    exact ⟨((coreGraph G).mem_neighborFinset _ _).mp ha,(mem_leafParents G).mp hp⟩)
  simpa only [card_map] using hh

theorem core_data {k:ℕ} (hG:Admissible k G) (hk:60≤k) (he:ecard G≤k^2+k+3) :
    (∀ v,2≤(coreGraph G).degree v) ∧
    (ecard (coreGraph G)+1=Fintype.card (coreVertices G)+excess G) ∧
    ecard (coreGraph G)≤31*k ∧
    k≤(leafParents G).card+30 ∧
    (∀ s∈leafParents G,∀t∈leafParents G,s≠t→
      (coreGraph G).Adj s t ∨ ∃w,(coreGraph G).Adj s w ∧ (coreGraph G).Adj t w) ∧
    (∀ h,((coreGraph G).neighborFinset h ∩ leafParents G).card≤excess G+1) := by
  have hdim := core_card_bound G hG hk
  have hm : 10≤Fintype.card (coreVertices G) := by
    by_contra hn
    have hh : Fintype.card (coreVertices G)≤9 := by omega
    have hh' := Nat.mul_le_mul_right (k-1) hh
    rw [hG.1,pow_two] at hdim
    have hk' : k-1≤k:=Nat.sub_le _ _
    have hh'' := Nat.mul_le_mul_left 9 hk'
    have hkk : 60*k≤k*k:=Nat.mul_le_mul_right k hk
    omega
  have hmin:=core_min_degree G hG hk
  have hr:=core_rank G hG hk
  have hmc:=degree_two_core_bound (coreGraph G) hm hmin hr (core_diameter G hG)
  have hrbound : excess G≤k+2 := by unfold excess; rw [hG.1]; omega
  have hmbound : Fintype.card (coreVertices G)≤30*k := by omega
  have hE : ecard (coreGraph G)≤31*k := by omega
  have hP:=leaf_parent_bound G hG hk
  have hq : k≤(leafParents G).card+30 := by
    by_contra hh
    have hh' : (leafParents G).card+30≤k := by omega
    have hm' := Nat.mul_le_mul_left k hh'
    rw [hG.1,pow_two] at hP
    rw [Nat.mul_add] at hm'
    omega
  exact ⟨hmin,hr,hE,hq,fun s hs t ht hn=>parent_close G hG s t hs ht hn,
    core_far_hub G hG hk⟩

end
end ERSDiameterFour
