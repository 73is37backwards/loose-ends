module
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECPairProjection
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
def propagate (S : Finset (Tuple k C)) (i j : Fin k) (A : Finset C) : Finset C :=
  (S.filter (fun t => t i∈A)).image (fun t => t j)

omit [Fintype C] in
theorem mem_propagate {S : Finset (Tuple k C)} {i j : Fin k} {A : Finset C} {x : C} :
    x∈propagate S i j A ↔ ∃ t∈S, t i∈A ∧ t j=x := by
  simp only [propagate, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t,⟨ht,hA⟩,he⟩
    exact ⟨t,ht,hA,he⟩
  · rintro ⟨t,ht,hA,he⟩
    exact ⟨t,⟨ht,hA⟩,he⟩

omit [Fintype C] in
def pairSupportLarge (w : C→ℝ) (S : Finset (Tuple k C)) (i j : Fin k) : Prop :=
  if i=j then (3/4:ℝ)<colorMass w (projection S i)
  else (3/4:ℝ)<pairMass w (pairProjection S i j)

theorem colorMass_union_le {w : C→ℝ} (hw : weightOK w) (A B : Finset C) :
    colorMass w (A∪B) ≤ colorMass w A+colorMass w B := by
  unfold colorMass
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (colorMass_nonneg hw (A∩B))

omit [DecidableEq C] in
theorem pairMass_mono {w : C→ℝ} (hw : weightOK w) {P Q : Finset (C×C)}
    (h : P⊆Q) : pairMass w P≤pairMass w Q := by
  unfold pairMass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => mul_nonneg (hw.1 _) (hw.1 _))

theorem pairMass_union_le {w : C→ℝ} (hw : weightOK w) (P Q : Finset (C×C)) :
    pairMass w (P∪Q) ≤ pairMass w P+pairMass w Q := by
  unfold pairMass
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (pairMass_nonneg hw (P∩Q))

omit [Fintype C] [DecidableEq C] in
theorem pairMass_product (w : C→ℝ) (A B : Finset C) :
    pairMass w (A.product B) = colorMass w A * colorMass w B := by
  unfold pairMass colorMass
  calc
    _ = ∑ x∈A,∑ y∈B,w x*w y := Finset.sum_product A B (fun x => w x.1*w x.2)
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

theorem propagate_gain {w : C→ℝ} (hw : weightOK w) (S : Finset (Tuple k C))
    (i j : Fin k) (A : Finset C) (hlarge : pairSupportLarge w S i j) :
    colorMass w A - (1/4:ℝ)<colorMass w (propagate S i j A) := by
  classical
  by_cases he : i=j
  · subst j
    have hP : (3/4:ℝ)<colorMass w (projection S i) := by
      simpa [pairSupportLarge] using hlarge
    have hs : projection S i⊆(Finset.univ\A)∪propagate S i i A := by
      intro c hc
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hc
      by_cases h : c∈A
      · exact Finset.mem_union.mpr (Or.inr (mem_propagate.mpr ⟨t,ht,he ▸ h,he⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
    have H := (colorMass_mono hw hs).trans (colorMass_union_le hw _ _)
    rw [colorMass_compl hw] at H
    linarith
  · have hP : (3/4:ℝ)<pairMass w (pairProjection S i j) := by
      simpa [pairSupportLarge,he] using hlarge
    let B := propagate S i j A
    have hs : pairProjection S i j ⊆
        ((Finset.univ\A).product (Finset.univ : Finset C)) ∪
          ((Finset.univ : Finset C).product B) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      by_cases h : t i∈A
      · apply Finset.mem_union.mpr
        exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_propagate.mpr ⟨t,ht,h,rfl⟩⟩)
      · apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩)
    have H := (pairMass_mono hw hs).trans (pairMass_union_le hw _ _)
    rw [pairMass_product,pairMass_product,colorMass_compl hw] at H
    have huniv : colorMass w Finset.univ=1 := hw.2
    rw [huniv,mul_one,one_mul] at H
    change pairMass w (pairProjection S i j)≤1-colorMass w A+colorMass w B at H
    linarith

theorem colorMass_inter_exists {w : C→ℝ} (hw : weightOK w)
    (A B : Finset C) (h : 1<colorMass w A+colorMass w B) :
    ∃ c ∈ A, c∈B := by
  by_contra! hbad
  have hd : Disjoint A B := Finset.disjoint_left.mpr hbad
  linarith [projection_sum_le_one_of_disjoint hw hd]

theorem ec_glue_one {w : C→ℝ} (hw : weightOK w)
    (S0 S1 : Finset (Tuple k C)) (a0 b0 : Fin k)
    (h0 : (3/4:ℝ)<colorMass w (projection S0 a0))
    (h1 : (3/4:ℝ)<colorMass w (projection S1 b0)) :
    ∃ t0∈S0, ∃ t1∈S1, t0 a0=t1 b0 := by
  obtain ⟨c,hc0,hc1⟩ := colorMass_inter_exists hw (projection S0 a0) (projection S1 b0) (by linarith)
  obtain ⟨t0,ht0,he0⟩ := Finset.mem_image.mp hc0
  obtain ⟨t1,ht1,he1⟩ := Finset.mem_image.mp hc1
  exact ⟨t0,ht0,t1,ht1,he0.trans he1.symm⟩

theorem ec_glue_two {w : C→ℝ} (hw : weightOK w)
    (S0 S1 S2 : Finset (Tuple k C)) (a0 b0 a1 b1 : Fin k)
    (h0 : (3/4:ℝ)<colorMass w (projection S0 a0))
    (h1 : pairSupportLarge w S1 b0 a1)
    (h2 : (3/4:ℝ)<colorMass w (projection S2 b1)) :
    ∃ t0∈S0, ∃ t1∈S1, ∃ t2∈S2, t0 a0=t1 b0 ∧ t1 a1=t2 b1 := by
  let R0 := projection S0 a0
  let R1 := propagate S1 b0 a1 R0
  have H := propagate_gain hw S1 b0 a1 R0 h1
  change colorMass w R0-1/4<colorMass w R1 at H
  have hR0 : (3/4:ℝ)<colorMass w R0 := h0
  obtain ⟨c,hc1,hc2⟩ := colorMass_inter_exists hw R1 (projection S2 b1) (by linarith)
  obtain ⟨t1,ht1,ht10,he1⟩ := mem_propagate.mp hc1
  obtain ⟨t2,ht2,he2⟩ := Finset.mem_image.mp hc2
  obtain ⟨t0,ht0,he0⟩ := Finset.mem_image.mp ht10
  exact ⟨t0,ht0,t1,ht1,t2,ht2,he0,he1.trans he2.symm⟩

theorem ec_glue_three {w : C→ℝ} (hw : weightOK w)
    (S0 S1 S2 S3 : Finset (Tuple k C)) (a0 b0 a1 b1 a2 b2 : Fin k)
    (h0 : (3/4:ℝ)<colorMass w (projection S0 a0))
    (h1 : pairSupportLarge w S1 b0 a1)
    (h2 : pairSupportLarge w S2 b1 a2)
    (h3 : (3/4:ℝ)<colorMass w (projection S3 b2)) :
    ∃ t0∈S0, ∃ t1∈S1, ∃ t2∈S2, ∃ t3∈S3,
      t0 a0=t1 b0 ∧ t1 a1=t2 b1 ∧ t2 a2=t3 b2 := by
  let R0 := projection S0 a0
  let R1 := propagate S1 b0 a1 R0
  let R2 := propagate S2 b1 a2 R1
  have H1 := propagate_gain hw S1 b0 a1 R0 h1
  have H2 := propagate_gain hw S2 b1 a2 R1 h2
  change colorMass w R0-1/4<colorMass w R1 at H1
  change colorMass w R1-1/4<colorMass w R2 at H2
  have hR0 : (3/4:ℝ)<colorMass w R0 := h0
  obtain ⟨c,hc2,hc3⟩ := colorMass_inter_exists hw R2 (projection S3 b2) (by linarith)
  obtain ⟨t2,ht2,ht21,he2⟩ := mem_propagate.mp hc2
  obtain ⟨t3,ht3,he3⟩ := Finset.mem_image.mp hc3
  obtain ⟨t1,ht1,ht10,he1⟩ := mem_propagate.mp ht21
  obtain ⟨t0,ht0,he0⟩ := Finset.mem_image.mp ht10
  exact ⟨t0,ht0,t1,ht1,t2,ht2,t3,ht3,he0,he1,he2.trans he3.symm⟩

end LSZTightCycles.ShortCycle
