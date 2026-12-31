module
public import problems.erdos_0983.lean.growth.GraphParent
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators
variable {α β:Type*} [DecidableEq α] [DecidableEq β]

/-- A bounded-depth rooted forest, represented by distinct labeled parent
edges. This interface avoids any choice of unlabeled parallel edge. -/
structure RootForest (C:Finset α) (V:Finset β) (g h:α→β) (L:ℕ) where
  roots : Finset β
  root : β→β
  par : β→β
  dep : β→ℕ
  edge : β→α
  roots_sub : roots⊆V
  root_mem : ∀ v∈V,root v∈roots
  par_mem : ∀ v∈V,par v∈V
  root_fixed : ∀ v∈roots,root v=v ∧ par v=v ∧ dep v=0
  root_parent : ∀ v∈V,root (par v)=root v
  depth_le : ∀ v∈V,dep v≤L
  parent_spec : ∀ v∈V, v∉roots →
    edge v∈C ∧ dep (par v)<dep v ∧
    ((g (edge v)=v ∧ h (edge v)=par v) ∨ (h (edge v)=v ∧ g (edge v)=par v))

namespace RootForest
variable {C:Finset α} {V:Finset β} {g h:α→β} {L:ℕ} (F:RootForest C V g h L)

def forestEdges : Finset α := (V\F.roots).image F.edge

theorem forestEdges_subset : F.forestEdges⊆C := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  exact (F.parent_spec v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).1

omit [DecidableEq α] in
theorem edge_inj : Set.InjOn F.edge ↑(V\F.roots) := by
  intro x hx y hy he
  have hx' : x∈V\F.roots := hx
  have hy' : y∈V\F.roots := hy
  obtain ⟨_,hdx,hxg⟩ := F.parent_spec x (mem_sdiff.mp hx').1 (mem_sdiff.mp hx').2
  obtain ⟨_,hdy,hyg⟩ := F.parent_spec y (mem_sdiff.mp hy').1 (mem_sdiff.mp hy').2
  rw [←he] at hyg
  rcases hxg with ⟨hxg,hxh⟩|⟨hxh,hxg⟩ <;>
    rcases hyg with ⟨hyg,hyh⟩|⟨hyh,hyg⟩
  · exact hxg.symm.trans hyg
  · have Hx : F.par x=y := hxh.symm.trans hyh
    have Hy : F.par y=x := hyg.symm.trans hxg
    rw [Hx] at hdx
    rw [Hy] at hdy
    omega
  · have Hx : F.par x=y := hxg.symm.trans hyg
    have Hy : F.par y=x := hyh.symm.trans hxh
    rw [Hx] at hdx
    rw [Hy] at hdy
    omega
  · exact hxh.symm.trans hyh

theorem forestEdges_card : F.forestEdges.card=V.card-F.roots.card := by
  unfold forestEdges
  rw [card_image_of_injOn F.edge_inj,card_sdiff_of_subset F.roots_sub]

omit [DecidableEq α] in
/-- Parent chain contains exactly the root assigned to its starting vertex
among all roots, and is closed under the parent map. -/
theorem rooted_chain (i:ℕ) (v:β) (hv:v∈V) (hi : F.dep v ≤ i) :
    F.root v∈chain F.par v i ∧ chain F.par v i⊆V ∧
    (∀ w∈chain F.par v i,F.par w∈chain F.par v i) ∧
    (∀ w∈chain F.par v i,F.root w=F.root v) := by
  induction i generalizing v with
  | zero =>
    have hvR : v∈F.roots := by
      by_contra hn
      have := (F.parent_spec v hv hn).2.1
      omega
    obtain ⟨h1,h2,_⟩ := F.root_fixed v hvR
    simp [chain,h1,h2,hv]
  | succ i ih =>
    have hpar := F.par_mem v hv
    have hdep : F.dep (F.par v)≤ i := by
      by_cases H:v∈F.roots
      · obtain ⟨_,hp,hd⟩ := F.root_fixed v H
        rw [hp,hd]
        omega
      · have := (F.parent_spec v hv H).2.1
        omega
    obtain ⟨hr,hs,hc,he⟩ := ih (F.par v) hpar hdep
    have hroot := F.root_parent v hv
    refine ⟨mem_insert_of_mem (by simpa only [hroot] using hr),insert_subset_iff.mpr ⟨hv,hs⟩,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with H|H
      · rw [H]
        exact mem_insert_of_mem (chain_self F.par (F.par v) i)
      · exact mem_insert_of_mem (hc w H)
    · intro w hw
      rcases mem_insert.mp hw with H|H
      · rw [H]
      · exact (he w H).trans hroot

def liftVertices (B:Finset β) : Finset β := B.biUnion (fun v=>chain F.par v L)

omit [DecidableEq α] in
theorem liftVertices_sub {B:Finset β} (hB:B⊆V) : F.liftVertices B⊆V := by
  intro v hv
  obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp hv
  exact (F.rooted_chain L u (hB hu) (F.depth_le u (hB hu))).2.1 hv'

omit [DecidableEq α] in
theorem liftVertices_parent {B:Finset β} (hB:B⊆V) :
    ∀ v∈F.liftVertices B,F.par v∈F.liftVertices B := by
  intro v hv
  obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨u,hu,(F.rooted_chain L u (hB hu) (F.depth_le u (hB hu))).2.2.1 v hv'⟩

omit [DecidableEq α] in
theorem liftVertices_roots {B:Finset β} (hB:B⊆V) :
    F.liftVertices B∩F.roots=B.image F.root := by
  ext v
  constructor
  · intro hv
    obtain ⟨hU,hR⟩ := mem_inter.mp hv
    obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp hU
    have H := (F.rooted_chain L u (hB hu) (F.depth_le u (hB hu))).2.2.2 v hv'
    rw [(F.root_fixed v hR).1] at H
    exact mem_image.mpr ⟨u,hu,H.symm⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨u,hu,(F.rooted_chain L u (hB hu) (F.depth_le u (hB hu))).1⟩,F.root_mem u (hB hu)⟩

omit [DecidableEq α] in
theorem liftVertices_contains (B:Finset β) : B⊆F.liftVertices B := by
  intro v hv
  exact mem_biUnion.mpr ⟨v,hv,chain_self _ _ _⟩

omit [DecidableEq α] in
theorem liftVertices_card (B:Finset β) : (F.liftVertices B).card≤B.card*(L+1) := by
  calc
    _ ≤ ∑ v∈B,(chain F.par v L).card := card_biUnion_le
    _ ≤ ∑ _v∈B,(L+1) := sum_le_sum (fun v _=>chain_card F.par v L)
    _ = _ := by simp

/-- Add just the parent paths of the endpoints of selected nonforest
originals. The exact count preserves surplus upon lifting. -/
theorem lift_count {A:Finset α}
    (hA:Disjoint A F.forestEdges) (hV:edgeVertices A g h⊆V) :
    ∃ B:Finset α,∃ U:Finset β,
      A⊆B ∧ B⊆A∪F.forestEdges ∧ U⊆V ∧
      edgeVertices B g h⊆U ∧
      B.card+( (edgeVertices A g h).image F.root).card=A.card+U.card ∧
      B.card≤(2*(L+1)+1)*A.card := by
  classical
  let E:=edgeVertices A g h
  let U:=F.liftVertices E
  let T:=(U\F.roots).image F.edge
  let B:=A∪T
  have hUV := F.liftVertices_sub hV
  have hsub : U\F.roots⊆V\F.roots := fun v hv=>mem_sdiff.mpr ⟨hUV (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have hT : T⊆F.forestEdges := image_subset_image hsub
  have hTd : Disjoint A T := hA.mono_right hT
  have hTcard : T.card=(U\F.roots).card :=
    card_image_of_injOn (F.edge_inj.mono hsub)
  have hUR := F.liftVertices_roots hV
  have hUcard : (U\F.roots).card+(E.image F.root).card=U.card := by
    rw [←hUR,card_sdiff_add_card_inter]
  have hTU : edgeVertices T g h⊆U := by
    intro w hw
    rcases mem_union.mp hw with H|H <;>
      obtain ⟨e,he,rfl⟩ := mem_image.mp H <;>
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    · have hpar := F.liftVertices_parent hV v (mem_sdiff.mp hv).1
      have hp := (F.parent_spec v (hUV (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2).2.2
      rcases hp with ⟨H,_⟩|⟨_,H⟩ <;> rw [H]
      · exact (mem_sdiff.mp hv).1
      · exact hpar
    · have hpar := F.liftVertices_parent hV v (mem_sdiff.mp hv).1
      have hp := (F.parent_spec v (hUV (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2).2.2
      rcases hp with ⟨_,H⟩|⟨H,_⟩ <;> rw [H]
      · exact hpar
      · exact (mem_sdiff.mp hv).1
  have hBU : edgeVertices B g h⊆U := by
    dsimp [B]
    rw [edgeVertices_union]
    exact union_subset (F.liftVertices_contains E) hTU
  refine ⟨B,U,subset_union_left,union_subset_union_right hT,hUV,hBU,?_,?_⟩
  · rw [show B=A∪T from rfl,card_union_of_disjoint hTd,hTcard]
    change _+(E.image F.root).card=_
    omega
  · have hEcard : E.card≤2*A.card := by
      unfold E edgeVertices
      exact (card_union_le _ _).trans (by have H:=card_image_le (s:=A) (f:=g); have J:=card_image_le (s:=A) (f:=h); omega)
    have hUc := F.liftVertices_card E
    rw [show B=A∪T from rfl,card_union_of_disjoint hTd,hTcard]
    have h1 : (U\F.roots).card≤U.card := card_le_card sdiff_subset
    have h2 := Nat.mul_le_mul_right (L+1) hEcard
    nlinarith only [h1,h2,hUc]

end RootForest
#print axioms RootForest.lift_count
end Erdos983Intermediate.Growth
