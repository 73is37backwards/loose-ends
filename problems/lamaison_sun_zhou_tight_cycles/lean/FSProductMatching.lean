module
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECPairProjection
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCProduct
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
open Finset
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

def fsEndpoints (p : Fin k × Fin k) : Finset (Fin k) := {p.1,p.2}

def fsMatching (M : Finset (Fin k × Fin k)) : Prop :=
  (∀ p∈M,p.1≠p.2) ∧
  ∀ p∈M,∀ q∈M,p≠q → Disjoint (fsEndpoints p) (fsEndpoints q)

def fsSlot (M : Finset (Fin k × Fin k)) (z : M × Bool) : Fin k :=
  if z.2 then z.1.val.2 else z.1.val.1

theorem fsSlot_inj {M : Finset (Fin k × Fin k)} (hM : fsMatching M) :
    Function.Injective (fsSlot M) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ he
  have hp : fsSlot M (p,b)∈fsEndpoints p.val := by cases b <;> simp [fsSlot,fsEndpoints]
  have hq : fsSlot M (q,c)∈fsEndpoints q.val := by cases c <;> simp [fsSlot,fsEndpoints]
  have hpq : p=q := by
    by_contra hn
    have H := hM.2 p.val p.property q.val q.property (fun e=>hn (Subtype.ext e))
    exact (Finset.disjoint_left.mp H hp (he.symm ▸ hq))
  subst q
  have hbc : b=c := by
    cases b <;> cases c <;> simp [fsSlot] at he ⊢
    all_goals exact (hM.1 p.val p.property (by first | exact he | exact he.symm)).elim
  subst c
  rfl

omit [Fintype C] [DecidableEq C] in
def fsSlotValue (M : Finset (Fin k × Fin k)) (f : M → C×C) (z : M×Bool) : C :=
  if z.2 then (f z.1).2 else (f z.1).1

omit [Fintype C] in
noncomputable def fsMatchingBox (M : Finset (Fin k × Fin k)) (f : M→C×C)
    : Fin k→Finset C := fun i =>
  if h : ∃ z : M×Bool, fsSlot M z=i then {fsSlotValue M f (Classical.choose h)}
  else univ

omit [DecidableEq C] in
theorem fsMatchingBox_at {M : Finset (Fin k × Fin k)} (hM : fsMatching M)
    (f : M→C×C) (z : M×Bool) :
    fsMatchingBox M f (fsSlot M z)={fsSlotValue M f z} := by
  classical
  unfold fsMatchingBox
  rw [dite_eq_left ⟨z,rfl⟩]
  congr 2
  exact fsSlot_inj hM (Classical.choose_spec (show ∃ a : M×Bool, fsSlot M a=fsSlot M z from ⟨z,rfl⟩))

omit [DecidableEq C] in
theorem fsMatchingBox_out {M : Finset (Fin k × Fin k)} (f : M→C×C) {i : Fin k}
    (hi : i∉(univ : Finset (M×Bool)).image (fsSlot M)) :
    fsMatchingBox M f i=univ := by
  classical
  unfold fsMatchingBox
  apply dite_eq_right
  rintro ⟨z,hz⟩
  exact hi (mem_image.mpr ⟨z,mem_univ _,hz⟩)

theorem fsMass_biUnion_le {ι : Type*} [DecidableEq ι] {w : C→ℝ} (hw : weightOK w)
    (A : Finset ι) (f : ι→Finset (Tuple k C)) :
    mass w (A.biUnion f)≤∑ i∈A,mass w (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [mass_empty]
  | insert a A ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (mass_union_le hw (f a) (A.biUnion f)).trans (add_le_add_right ih _)

omit [DecidableEq C] in
theorem fsMass_matchingBox {w : C→ℝ} (hw : weightOK w)
    {M : Finset (Fin k × Fin k)} (hM : fsMatching M) (f : M→C×C) :
    mass w (box (fsMatchingBox M f)) = ∏ p : M, w (f p).1*w (f p).2 := by
  classical
  rw [mass_box]
  let U := (univ : Finset (M×Bool)).image (fsSlot M)
  have he : ∏ i : Fin k,colorMass w (fsMatchingBox M f i) =
      ∏ i∈U,colorMass w (fsMatchingBox M f i) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [fsMatchingBox_out f hi]
    exact hw.2
  rw [he]
  unfold U
  rw [Finset.prod_image (fun _ _ _ _ e=>fsSlot_inj hM e)]
  simp only [fsMatchingBox_at hM,colorMass,Finset.sum_singleton]
  rw [Fintype.prod_prod_type]
  simp [fsSlotValue,mul_comm]

theorem fsMass_le_matching_prod {w : C→ℝ} (hw : weightOK w)
    (K : Finset (Tuple k C)) {M : Finset (Fin k × Fin k)} (hM : fsMatching M) :
    mass w K ≤ ∏ p : M,pairMass w (pairProjection K p.val.1 p.val.2) := by
  classical
  let allowed : Finset (M→C×C) :=
    Fintype.piFinset (fun p : M=>pairProjection K p.val.1 p.val.2)
  have hsub : K⊆allowed.biUnion (fun f=>box (fsMatchingBox M f)) := by
    intro t ht
    let f : M→C×C := fun p=>(t p.val.1,t p.val.2)
    have hf : f∈allowed := Fintype.mem_piFinset.mpr (fun p=>pairProjection_mem ht _ _)
    refine Finset.mem_biUnion.mpr ⟨f,hf,mem_box.mpr ?_⟩
    intro i
    by_cases hi : ∃ z : M×Bool,fsSlot M z=i
    · obtain ⟨z,rfl⟩ := hi
      rw [fsMatchingBox_at hM]
      rw [Finset.mem_singleton]
      rcases z with ⟨p,b⟩
      cases b <;> rfl
    · rw [fsMatchingBox_out f]
      · exact mem_univ _
      · intro H
        obtain ⟨z,_,hz⟩ := mem_image.mp H
        exact hi ⟨z,hz⟩
  calc
    _ ≤ mass w (allowed.biUnion (fun f=>box (fsMatchingBox M f))) := mass_mono hw hsub
    _ ≤ ∑ f∈allowed,mass w (box (fsMatchingBox M f)) := fsMass_biUnion_le hw _ _
    _ = ∑ f∈allowed,∏ p : M,w (f p).1*w (f p).2 := by
      exact Finset.sum_congr rfl (fun f _=>fsMass_matchingBox hw hM f)
    _ = _ := by
      unfold allowed pairMass
      exact (Finset.prod_univ_sum (fun p : M=>pairProjection K p.val.1 p.val.2)
        (fun _ x=>w x.1*w x.2)).symm

end LSZTightCycles.ShortCycle
