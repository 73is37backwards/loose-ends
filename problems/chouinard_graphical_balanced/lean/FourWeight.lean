module
public import problems.chouinard_graphical_balanced.lean.DesignWeight
public import problems.chouinard_graphical_balanced.lean.MatchingIso
@[expose] public section
namespace Chouinard
open Finset

def asEdge {n : ℕ} (u v : Fin n) (h:u≠v) : Edge n := ⟨{u,v},by simp [h]⟩

private theorem edge_with_vertex {n : ℕ} (e : Edge n) {v : Fin n} (hv : v∈e.val) :
    ∃ (u : Fin n) (h : v≠u), e=asEdge v u h := by
  have hn : (e.val.erase v).Nonempty := by rw [←card_pos,card_erase_of_mem hv,e.property]; decide
  obtain ⟨u,hu⟩ := hn
  obtain ⟨hne,hum⟩ := mem_erase.mp hu
  refine ⟨u,Ne.symm hne,Subtype.ext ?_⟩
  change e.val = ({v,u} : Finset (Fin n))
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hv
    · rw [mem_singleton.mp hx]; exact hum
  · rw [e.property]
    simp [Ne.symm hne]

/-- A nonmatching with two edges is a path on three distinct vertices. -/
theorem adjacent_pair_form {n : ℕ} (F : Graph n) (hF:F.card=2) (hm:¬IsMatching F) :
    ∃ (v u w : Fin n) (hvu:v≠u) (hvw:v≠w), u≠w ∧ F={asEdge v u hvu,asEdge v w hvw} := by
  unfold IsMatching at hm
  push Not at hm
  obtain ⟨e,he,f,hf,hn,hdis⟩ := hm
  obtain ⟨v,hve,hvf⟩ := Finset.not_disjoint_iff.mp hdis
  obtain ⟨u,hvu,heu⟩ := edge_with_vertex e hve
  obtain ⟨w,hvw,hfw⟩ := edge_with_vertex f hvf
  have hne : u≠w := by
    intro eq
    subst w
    apply hn
    rw [heu,hfw]
  refine ⟨v,u,w,hvu,hvw,hne,?_⟩
  rw [←heu,←hfw]
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact he
    · rw [mem_singleton.mp hx]; exact hf
  · simp [hF,hn]

private theorem map_asEdge {n : ℕ} (p : Equiv.Perm (Fin n)) (v u : Fin n) (h:v≠u) :
    edgePerm p (asEdge v u h)=asEdge (p v) (p u) (fun he=>h (p.injective he)) := by
  apply Subtype.ext
  change ({v,u} : Finset (Fin n)).map p.toEmbedding={p v,p u}
  simp

private theorem triple_inj {n : ℕ} (v u w : Fin n) (hvu:v≠u) (hvw:v≠w) (huw:u≠w) :
    Function.Injective (fun i : Fin 3 => (![v,u,w] : Fin 3→Fin n) i) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hvu,Ne.symm hvw,Ne.symm huw]

theorem adjacent_pair_iso {n : ℕ} {F G : Graph n} (hF:F.card=2) (hG:G.card=2)
    (hm:¬IsMatching F) (hn:¬IsMatching G) : ∃ p : Equiv.Perm (Fin n), relabel p F=G := by
  obtain ⟨v,u,w,hvu,hvw,huw,rfl⟩ := adjacent_pair_form F hF hm
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := adjacent_pair_form G hG hn
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (![v,u,w]) (![a,b,c])
    (triple_inj _ _ _ hvu hvw huw) (triple_inj _ _ _ hab hac hbc)
  have hv : p v=a := hp (0:Fin 3)
  have hu : p u=b := hp (1:Fin 3)
  have hw : p w=c := hp (2:Fin 3)
  refine ⟨p,?_⟩
  rw [relabel_eq_map,map_insert,map_singleton]
  simp [map_asEdge,hv,hu,hw]

/-- Every two-edge subset of a three-vertex clique is a nonmatching. -/
private theorem triangle_two_subset {n : ℕ} (U : Finset (Fin n)) (hU:U.card=3)
    {G : Graph n} (hG:G.card=2) (hs:G⊆cliqueEdges U) : ¬IsMatching G := by
  intro hm
  obtain ⟨e,f,hne,heq⟩ := card_eq_two.mp hG
  have he : e∈G := by simp [heq]
  have hf : f∈G := by simp [heq]
  have hd := hm e he f hf hne
  have hu : e.val ∪ f.val ⊆ U := union_subset (mem_cliqueEdges.mp (hs he)) (mem_cliqueEdges.mp (hs hf))
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd,e.property,f.property,hU] at hc
  omega

private theorem all_two_weights_zero_impossible {n t : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t 6 D) (hq:t+4=n.choose 2) (hu:6<n.choose 2)
    (H : Graph n) (hh:H.card=3) (hz:∀ G∈H.powersetCard 2, designWeight D G=0) : False := by
  have hc : Chouinard.Sharp.lower 4 H=H.powersetCard 2 := by
    ext G
    simp only [Chouinard.Sharp.lower,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨hs,hlo,hhi⟩; exact ⟨hs,by omega⟩
    · rintro ⟨hs,hc⟩; exact ⟨hs,by omega,by omega⟩
  have hw : Chouinard.Sharp.lowerWeight 4 (designWeight D) H=0 := by
    unfold Chouinard.Sharp.lowerWeight
    rw [hc]
    apply sum_eq_zero
    intro G hG
    rw [hz G hG,zero_div]
  have he := Chouinard.Sharp.weighted_determination 4 (by decide) (univ : Graph n)
    (by simpa [card_edge] using hu) (designWeight D) 6
    (fun R _ hR=>weight_row des hq (by decide) R hR) H (subset_univ _) hh
  rw [hw,sub_zero] at he
  rcases weight_binary D H with h|h <;> rw [h] at he <;> norm_num at he

/-- The exceptional λ=6, q=4 row cannot occur: on a matching of three edges
and on a triangle, the binary condition forces every two-edge graph to be selected. -/
theorem four_six_all_two {n t : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t 6 D) (hq:t+4=n.choose 2) (hn:6≤n)
    (F : Graph n) (hF:F.card=2) : designWeight D F=1 := by
  have hu : 6<n.choose 2 := (show 6<Nat.choose 6 2 by decide).trans_le (Nat.choose_le_choose 2 hn)
  rcases weight_binary D F with hz|ho
  · exfalso
    by_cases hm:IsMatching F
    · let H := canonicalMatching (show 2*3≤n from hn)
      apply all_two_weights_zero_impossible des hq hu H (canonicalMatching_card _)
      intro G hG
      obtain ⟨hsub,hGc⟩ := mem_powersetCard.mp hG
      have hg : IsMatching G := fun a ha b hb hn => canonicalMatching_isMatching _ a (hsub ha) b (hsub hb) hn
      rw [matching_value_invariant hg hm (hGc.trans hF.symm) _ (weight_invariant des),hz]
    · obtain ⟨v,u,w,hvu,hvw,huw,hform⟩ := adjacent_pair_form F hF hm
      let U : Finset (Fin n) := {v,u,w}
      have hU : U.card=3 := by simp [U,hvu,hvw,huw]
      let H := cliqueEdges U
      have hH : H.card=3 := by rw [card_cliqueEdges,hU]; decide
      apply all_two_weights_zero_impossible des hq hu H hH
      intro G hG
      obtain ⟨hsub,hGc⟩ := mem_powersetCard.mp hG
      have hgm := triangle_two_subset U hU hGc hsub
      obtain ⟨p,hp⟩ := adjacent_pair_iso hGc hF hgm hm
      rwa [←hp,weight_invariant des] at hz
  · exact ho

end Chouinard
