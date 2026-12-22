module

public import problems.nathanson_linear_forms_comparison.lean.PatternCount
public import problems.nathanson_linear_forms_comparison.lean.Deletion

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
local instance overlapPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Ordered pairs of h-edges with s<h common vertices have independent
row equations on their union. Counting incidence patterns gives the bound. -/
theorem overlap_support_bound {h s : ℕ} (u : Fin h → K) (hu : ∀ i,u i≠0)
    (y : K) (B : Finset K) (hs : s<h) :
    (((edges u y B) ×ˢ (edges u y B)).filter (fun ST => (ST.1∩ST.2).card=s)).card ≤
      (2*h)^(2*h) * (Fintype.card K)^(2*h-s-2) := by
  classical
  let v := 2*h-s
  let P := (univ : Finset ((Fin h → Fin v) × (Fin h → Fin v))).filter
    (fun p => Injective p.1 ∧ Injective p.2 ∧ (univ.image p.1 : Finset (Fin v)) ≠ univ.image p.2)
  let F : ((Fin h → Fin v) × (Fin h → Fin v)) → Finset (Fin v→K) := fun p =>
    affineSolutions (![tupleRow u p.1,tupleRow u p.2] : Fin 2 → Fin v → K) (fun _ => y)
  let G : ((Fin h → Fin v) × (Fin h → Fin v)) → Finset (Finset K × Finset K) := fun p =>
    (F p).image (fun x => (univ.image (x ∘ p.1),univ.image (x ∘ p.2)))
  have hP : P.card ≤ (2*h)^(2*h) := by
    have H := card_filter_le (univ : Finset ((Fin h → Fin v) × (Fin h → Fin v)))
      (fun p => Injective p.1 ∧ Injective p.2 ∧ (univ.image p.1 : Finset (Fin v)) ≠ univ.image p.2)
    have hQ : P.card ≤ v^h * v^h := by simpa [P,Fintype.card_prod,Fintype.card_fun] using H
    rw [←pow_add] at hQ
    exact hQ.trans (by rw [←two_mul]; exact Nat.pow_le_pow_left (by dsimp [v]; omega) _)
  have hG : ∀ p∈P,(G p).card ≤ Fintype.card K ^ (v-2) := by
    intro p hp
    obtain ⟨_,ha,hb,hneq⟩ := mem_filter.mp hp
    have ha' : (univ.image p.1 : Finset (Fin v)).card=h := by rw [card_image_of_injective _ ha,card_univ,Fintype.card_fin]
    have hb' : (univ.image p.2 : Finset (Fin v)).card=h := by rw [card_image_of_injective _ hb,card_univ,Fintype.card_fin]
    have hex : ∃ i : Fin h, p.1 i∉Set.range p.2 := by
      by_contra! hno
      apply hneq
      refine eq_of_subset_of_card_le ?_ (by omega)
      intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      obtain ⟨j,hj⟩ := hno i
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    obtain ⟨i,hi⟩ := hex
    let j : Fin h := ⟨0,by omega⟩
    have hfi : tupleRow u p.1 (p.1 i)≠0 := by rw [tupleRow_on u p.1 ha]; exact hu i
    have hgi : tupleRow u p.2 (p.1 i)=0 := tupleRow_off u p.2 _ hi
    have hgj : tupleRow u p.2 (p.2 j)≠0 := by rw [tupleRow_on u p.2 hb]; exact hu j
    have hc := pair_count_fresh (tupleRow u p.1) (tupleRow u p.2) (p.1 i) (p.2 j) (fun _ => y) hfi hgi hgj
    rw [Fintype.card_fin] at hc
    exact (card_image_le : (G p).card ≤ (F p).card).trans hc
  have hcover : ((edges u y B) ×ˢ (edges u y B)).filter (fun ST => (ST.1∩ST.2).card=s) ⊆ P.biUnion G := by
    intro ST hST
    obtain ⟨S,T⟩ := ST
    obtain ⟨hm,hinter⟩ := mem_filter.mp hST
    obtain ⟨hS,hT⟩ := mem_product.mp hm
    have hS' := edge_card hS
    have hT' := edge_card hT
    change S.card=h at hS'
    change T.card=h at hT'
    have hc : (S∪T).card=v := by
      have H := card_union_add_card_inter S T
      change (S∩T).card=s at hinter
      dsimp [v]
      omega
    obtain ⟨a,ha,_,hay,haS⟩ := (mem_edges u y B S).mp hS
    obtain ⟨b,hb,_,hby,hbT⟩ := (mem_edges u y B T).mp hT
    let E := (Fintype.equivFin ↥(S∪T)).trans (finCongr ((Fintype.card_coe (S∪T)).trans hc))
    let x : Fin v→K := fun i => (E.symm i).val
    have haU : ∀ i,a i∈S∪T := by
      intro i; apply mem_union_left; rw [←haS]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have hbU : ∀ i,b i∈S∪T := by
      intro i; apply mem_union_right; rw [←hbT]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    let ap : Fin h→Fin v := fun i => E ⟨a i,haU i⟩
    let bp : Fin h→Fin v := fun i => E ⟨b i,hbU i⟩
    have hap : ∀ i,x (ap i)=a i := by intro i; simp [x,ap]
    have hbp : ∀ i,x (bp i)=b i := by intro i; simp [x,bp]
    have hap' : Injective ap := by intro i j eq; apply ha; rw [←hap i,←hap j,eq]
    have hbp' : Injective bp := by intro i j eq; apply hb; rw [←hbp i,←hbp j,eq]
    have hab : (univ.image ap : Finset (Fin v))≠univ.image bp := by
      intro eq
      have hae : S=T := by
        rw [←haS,←hbT]
        calc
          univ.image a = (univ.image ap).image x := by rw [image_image,show x ∘ ap = a from funext hap]
          _ = (univ.image bp).image x := congrArg (fun S : Finset (Fin v) => S.image x) eq
          _ = univ.image b := by rw [image_image,show x ∘ bp = b from funext hbp]
      have H : (S∩T).card=h := by rw [←hae,inter_self,hS']
      change (S∩T).card=s at hinter
      omega
    apply mem_biUnion.mpr
    refine ⟨(ap,bp),mem_filter.mpr ⟨mem_univ _,hap',hbp',hab⟩,?_⟩
    apply mem_image.mpr
    refine ⟨x,?_ ,?_⟩
    · rw [show F (ap,bp)=affineSolutions (![tupleRow u ap,tupleRow u bp] : Fin 2→Fin v→K) (fun _=>y) from rfl,mem_affineSolutions]
      intro r
      fin_cases r
      · change (∑ z,tupleRow u ap z*x z)=y
        rw [tupleRow_eval]; simpa [hap,eval] using hay
      · change (∑ z,tupleRow u bp z*x z)=y
        rw [tupleRow_eval]; simpa [hbp,eval] using hby
    · have hax : x ∘ ap = a := funext hap
      have hbx : x ∘ bp = b := funext hbp
      simp [hax,hbx,haS,hbT]
  have HC := (card_le_card hcover).trans (card_biUnion_le_card_mul P G _ hG)
  exact HC.trans (Nat.mul_le_mul_right _ hP)

#print axioms overlap_support_bound
end
end NathansonComparison
