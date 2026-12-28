module
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECPairPath
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
@[expose] public section

namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset
variable {k : ℕ} {hk : 3≤k} {rev : Bool}
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {w : C→ℝ} {T S Y Z : Finset (Tuple k C)}

/-- Dense pair projections preserve a reachable color set of mass >4/5. -/
theorem fs_propagate_dense (hw : weightOK w) (S : Finset (Tuple k C))
    (i j : Fin k) (A : Finset C)
    (hA : (4/5:ℝ)<colorMass w A)
    (hlarge : (9/10:ℝ)<pairMass w (pairProjection S i j)) :
    (4/5:ℝ)<colorMass w (propagate S i j A) := by
  classical
  let B := propagate S i j A
  have hs : pairProjection S i j ⊆
      ((univ\A).product (univ : Finset C)) ∪ (A.product B) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    by_cases h : t i∈A
    · exact mem_union_right _ (mem_product.mpr ⟨h,mem_propagate.mpr ⟨t,ht,h,rfl⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,mem_univ _⟩)
  have H := (pairMass_mono hw hs).trans (pairMass_union_le hw _ _)
  rw [pairMass_product,pairMass_product,colorMass_compl hw] at H
  have hU : colorMass w univ=1 := hw.2
  rw [hU,mul_one] at H
  change pairMass w (pairProjection S i j)≤1-colorMass w A+colorMass w A*colorMass w B at H
  by_contra! hbad
  have hbad' : colorMass w B≤4/5 := hbad
  have H' := mul_le_mul_of_nonneg_left hbad' (colorMass_nonneg hw A)
  linarith

/-- Incoming rank after a list of arrows, starting at rank a. -/
def fsEnd (a : ℕ) (W : List (ℕ×ℕ)) : ℕ := W.foldl (fun _ q=>q.2) a

omit [Fintype C] in
/-- Pair-density hypotheses along successive arrows of a list. -/
def fsPairChain (w : C→ℝ) (S : Finset (Tuple k C)) (hk : 3≤k) (rev : Bool)
    (a : ℕ) (W : List (ℕ×ℕ)) : Prop :=
  List.rec (motive := fun _ => ℕ→Prop) (fun _=>True)
    (fun p _ ih b=> (9/10:ℝ)<pairMass w (pairProjection S (ocoord k hk rev b) (ocoord k hk rev p.1)) ∧ ih p.2)
    W a

omit [Fintype C] in
theorem fsPairChain_cons (a : ℕ) (p : ℕ×ℕ) (W : List (ℕ×ℕ)) :
    fsPairChain w S hk rev a (p::W) ↔
      (9/10:ℝ)<pairMass w (pairProjection S (ocoord k hk rev a) (ocoord k hk rev p.1)) ∧
      fsPairChain w S hk rev p.2 W := Iff.rfl

omit [Fintype C] in
/-- Adjacent-arrow pair constraints expressed by indices imply the recursive chain. -/
theorem fsPairChain_of_getElem (p : ℕ×ℕ) (W : List (ℕ×ℕ))
    (H : ∀ i (hi : i+1<(p::W).length),
      (9/10:ℝ)<pairMass w (pairProjection S
        (ocoord k hk rev ((p::W)[i]'(by omega)).2)
        (ocoord k hk rev ((p::W)[i+1]'hi).1))) :
    fsPairChain w S hk rev p.2 W := by
  induction W generalizing p with
  | nil => trivial
  | cons q W ih =>
    apply (fsPairChain_cons (w:=w) (S:=S) (hk:=hk) (rev:=rev) p.2 q W).mpr
    refine ⟨H 0 (by simp),?_⟩
    apply ih
    intro i hi
    exact H (i+1) (by simp at hi ⊢; omega)

omit [Fintype C] in
theorem fsEnd_cons (a : ℕ) (p : ℕ×ℕ) (W : List (ℕ×ℕ)) :
    fsEnd a (p::W)=fsEnd p.2 W := rfl

/-- Starting with a reachable incoming color set, realize the remaining arrows,
using S internally and Z at the end. -/
theorem fs_open_aux (hw : weightOK w) (hST : S⊆T) (hZT : Z⊆T)
    (a : ℕ) (W : List (ℕ×ℕ)) (A : Finset C)
    (hA : (4/5:ℝ)<colorMass w A)
    (hchain : fsPairChain w S hk rev a W)
    (hfinish : (4/5:ℝ)<colorMass w (projection Z (ocoord k hk rev (fsEnd a W)))) :
    ∃ x ∈ (if W=[] then Z else S), x (ocoord k hk rev a)∈A ∧
      ∃ y∈Z, MixedReach k hk rev T W x y := by
  induction W generalizing a A with
  | nil =>
    have H : (4/5:ℝ)<colorMass w (projection Z (ocoord k hk rev a)) := hfinish
    obtain ⟨c,hc,hcz⟩ := colorMass_inter_exists hw A (projection Z (ocoord k hk rev a)) (by linarith)
    obtain ⟨x,hx,hxc⟩ := mem_image.mp hcz
    exact ⟨x,hx,by rwa [hxc],x,hx,rfl⟩
  | cons p W ih =>
    obtain ⟨hP,hrest⟩ := fsPairChain_cons a p W |>.mp hchain
    let B := propagate S (ocoord k hk rev a) (ocoord k hk rev p.1) A
    have hB : (4/5:ℝ)<colorMass w B := fs_propagate_dense hw S _ _ A hA hP
    obtain ⟨z,hz,hzB,y,hy,hr⟩ := ih p.2 B hB hrest (by simpa only [fsEnd_cons] using hfinish)
    obtain ⟨x,hx,hxA,hxz⟩ := mem_propagate.mp hzB
    have hzT : z∈T := by
      split_ifs at hz with h
      · exact hZT hz
      · exact hST hz
    refine ⟨x,?_ ,hxA,y,hy,?_⟩
    · simpa only [List.cons_ne_nil,ite_false] using hx
    · exact ⟨z,hzT,hxz,hr⟩

/-- Arbitrarily many arrows, starting in Y and ending in Z, with S internally.
The pair density condition applies only between successive arrows. -/
theorem fs_open_path (hw : weightOK w) (hST : S⊆T) (hZT : Z⊆T)
    (p : ℕ×ℕ) (W : List (ℕ×ℕ))
    (hstart : (4/5:ℝ)<colorMass w (projection Y (ocoord k hk rev p.1)))
    (hchain : fsPairChain w S hk rev p.2 W)
    (hfinish : (4/5:ℝ)<colorMass w (projection Z (ocoord k hk rev (fsEnd p.2 W)))) :
    ∃ x∈Y, ∃ y∈Z, MixedReach k hk rev T (p::W) x y := by
  obtain ⟨z,hz,hzA,y,hy,hr⟩ := fs_open_aux hw hST hZT p.2 W
    (projection Y (ocoord k hk rev p.1)) hstart hchain hfinish
  obtain ⟨x,hx,hxz⟩ := mem_image.mp hzA
  have hzT : z∈T := by
    split_ifs at hz with h
    · exact hZT hz
    · exact hST hz
  exact ⟨x,hx,y,hy,⟨z,hzT,hxz,hr⟩⟩


end LSZTightCycles.GeneralCycle
