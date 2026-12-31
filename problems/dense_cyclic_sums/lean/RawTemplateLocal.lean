module
public import problems.dense_cyclic_sums.lean.RawCoreAssembly
public import problems.dense_cyclic_sums.lean.ActualCandidateAdapter
public import problems.dense_cyclic_sums.lean.NearFullBudget

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [DecidableEq C]

omit [Fintype G] in
theorem actual_empty_perfect (I : DenseInstance G C) :
    ∃ M, PerfectOn I AbsPiece.empty M := by
  refine ⟨∅,Finset.empty_subset _,?_,?_⟩
  · constructor <;> simp
  · simp [edgePiece,AbsPiece.empty]

omit [Fintype G] [AddCommGroup G] [DecidableEq G] [DecidableEq C] in
theorem actual_empty_disj (P : AbsPiece G C) : (AbsPiece.empty : AbsPiece G C).disj P := by
  simp [AbsPiece.disj,AbsPiece.empty]

/-- Every actual balanced, zero-charge 2-by-2-by-2 piece has a small raw
absorber avoiding any given admissible physical ban. This supplies every
local absorber required by the prebuilt template, with no marking premise. -/
theorem raw_template_local_absorber (I : DenseInstance G C)
    (f : G→C) (hf : ∀ a∈I.support,f a∈I.X ∧ I.label (f a)=a)
    (S ban : AbsPiece G C) (hS : S.sub (instancePiece I))
    (hX : S.x.card=2) (hY : S.y.card=2) (hZ : S.z.card=2)
    (hcharge : pieceCharge I S=0) {ε : ℝ} (hε : 0<ε) (hεsmall : ε≤1/100)
    (hn : 100≤ε*(Fintype.card G:ℝ))
    (hcore : NearfullCoreCards ε I.support I.Y (I.Z.image Neg.neg))
    (r : ℕ) [NeZero r]
    (hroom : (18:ℝ)*r+16≤ε*(Fintype.card G:ℝ)/100)
    (hcount : 6+10*128+templateVertexCount ban<r) :
    ∃ R : AbsPiece G C, R.disj ban ∧ AbsorbsPiece I R S ∧ templateVertexCount R≤10*128 := by
  classical
  let X := I.support
  let Y := I.Y
  let Z := I.Z.image Neg.neg
  let x := enumFinset S.x hX
  let y := enumFinset S.y hY
  let z := enumFinset S.z hZ
  let a := fun i=>I.label (x i)
  let b := y
  let c := fun i=>-z i
  let t := formalPotential (fun i=>a i+b i+c i)
  have hxSub (i : Fin 2) : x i∈I.X := hS.1 (enumFinset_mem _ _ i)
  have hySub (i : Fin 2) : y i∈I.Y := hS.2.1 (enumFinset_mem _ _ i)
  have hzSub (i : Fin 2) : z i∈I.Z := hS.2.2 (enumFinset_mem _ _ i)
  have ha (i : Fin 2) : a i∈X := Finset.mem_image_of_mem _ (hxSub i)
  have hb (i : Fin 2) : b i∈Y := hySub i
  have hc (i : Fin 2) : c i∈Z := Finset.mem_image_of_mem _ (hzSub i)
  have hC : ∑ i,(a i+b i+c i)=0 := by
    simp only [Finset.sum_add_distrib,a,b,c,x,y,z,Finset.sum_neg_distrib]
    rw [sum_enumFinset]
    have h1 := sum_enumFinset S.y hY (id:G→G)
    have h2 := sum_enumFinset S.z hZ (id:G→G)
    simp only [id_eq] at h1 h2
    rw [h1,h2]
    change (∑ a∈S.x,I.label a)+(∑ b∈S.y,b)-(∑ c∈S.z,c)=0 at hcharge
    simpa [sub_eq_add_neg] using hcharge
  have hUnion : pieceUnion univ (externalPhysical x y z)=S := by
    rw [externalPhysical_union]
    apply absPiece_ext <;> dsimp only [x,y,z] <;> ext v
    · constructor
      · intro hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact enumFinset_mem _ _ i
      · intro hv
        obtain ⟨i,rfl⟩ := enumFinset_surjective S.x hX v hv
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · constructor
      · intro hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact enumFinset_mem _ _ i
      · intro hv
        obtain ⟨i,rfl⟩ := enumFinset_surjective S.y hY v hv
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · constructor
      · intro hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact enumFinset_mem _ _ i
      · intro hv
        obtain ⟨i,rfl⟩ := enumFinset_surjective S.z hZ v hv
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSize : templateVertexCount (pieceUnion univ (externalPhysical x y z))=6 := by
    rw [hUnion]
    simp [templateVertexCount,hX,hY,hZ]
  have hYY : Y⊆I.Y := Finset.Subset.rfl
  have hZZ : Z.image Neg.neg⊆I.Z := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    simpa using hv
  obtain ⟨R,hR,hAbs,hRsize⟩ :=
    raw_local_from_core_families I X Y Z f x y z a b c t hC rfl ha hb hc hf
      (enumFinset_injective _ _) (enumFinset_injective _ _) (enumFinset_injective _ _)
      ban hε hεsmall hn hcore r hroom (by rw [hSize]; exact hcount)
      (by
        intro i W
        have hx : activeMode i=1 →
            x (activeExternalIndex i)∈I.X ∧
              I.label (x (activeExternalIndex i))=formalLabelX a b t (formalActiveX 2 i) := by
          intro hi
          refine ⟨hxSub _,?_⟩
          rcases i with i|i
          · simp [activeMode] at hi
          · rcases i with i|i
            · rfl
            · simp [activeMode] at hi
        have H := actual_activated_candidate I a b c t X Y Z hC rfl ha hb hc i ∅ W f
          (x (activeExternalIndex i)) hf hx hYY hZZ AbsPiece.empty (actual_empty_perfect I)
          (actual_empty_disj _) (actual_empty_disj _) (tagPiece (liftSignedPiece f W.occupied))
          (by simp [AbsPiece.cup,AbsPiece.empty])
        rw [externalPhysical_eq x y z a b c t i (fun _=>rfl) (fun _=>rfl)] at H
        have hE : (liftSignedPiece f W.occupied).cup AbsPiece.empty=liftSignedPiece f W.occupied := by
          cases liftSignedPiece f W.occupied; simp [AbsPiece.cup,AbsPiece.empty]
        rw [hE] at H
        exact H)
      (by
        intro p hp hd i W
        have H := actual_base_candidate I a b c t X Y Z f p hp hd i ∅ W hf hYY hZZ
          AbsPiece.empty (actual_empty_perfect I) (actual_empty_disj _) (actual_empty_disj _)
          (tagPiece (liftSignedPiece f W.helper)) (by simp [AbsPiece.cup,AbsPiece.empty])
        have hE : (liftSignedPiece f W.helper).cup AbsPiece.empty=liftSignedPiece f W.helper := by
          cases liftSignedPiece f W.helper; simp [AbsPiece.cup,AbsPiece.empty]
        rw [hE] at H
        exact H)
  exact ⟨R,hR,by simpa only [hUnion] using hAbs,hRsize⟩

theorem raw_template_local_absorber_budget {ε α : ℝ} {ellMin mMin : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T (Fintype.card G) mMin)
    (hlarge : 1000000*(nearfullLocalSize:ℝ)≤ε*(Fintype.card G:ℝ))
    (I : DenseInstance G C) (f : G→C) (hf : ∀ a∈I.support,f a∈I.X ∧ I.label (f a)=a)
    (S ban : AbsPiece G C) (hS : S.sub (instancePiece I))
    (hX : S.x.card=2) (hY : S.y.card=2) (hZ : S.z.card=2)
    (hcharge : pieceCharge I S=0) (hε : 0<ε) (hεsmall : ε≤1/100)
    (hcore : NearfullCoreCards ε I.support I.Y (I.Z.image Neg.neg))
    (hban : templateVertexCount ban≤U.D) :
    ∃ R : AbsPiece G C, R.disj ban ∧ AbsorbsPiece I R S ∧ templateVertexCount R≤10*nearfullLocalSize := by
  have : NeZero (U.D+2000) := ⟨by omega⟩
  exact raw_template_local_absorber I f hf S ban hS hX hY hZ hcharge hε hεsmall U.εn
    hcore (U.D+2000) (U.raw_prebuild_room hlarge) (U.raw_prebuild_count hban)

end DenseCyclicSums
