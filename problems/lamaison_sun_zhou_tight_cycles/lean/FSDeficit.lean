module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCDeficit
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCExtreme
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECPairProjection
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def fsProductFiber {k : ℕ} (w : C→ℝ) (A : Finset C) : ℝ :=
  colorMass w A*(1-colorMass w A)^(k-2)
-- k must be explicit since the exponent depends on the uniformity.
noncomputable def fsFirstBad (w : C→ℝ) (K : Finset (Tuple k C)) (first : Fin k)
    (A : Finset C) : Finset C :=
  (Finset.univ\A).filter (fun x=>fiberMass w first x K < (19/20:ℝ)*fsProductFiber (k:=k) w A)

theorem fsFirstBad_mem (w : C→ℝ) (K : Finset (Tuple k C)) (first : Fin k)
    (A : Finset C) (x : C) :
    x∈fsFirstBad w K first A ↔ x∉A ∧
      fiberMass w first x K < (19/20:ℝ)*fsProductFiber (k:=k) w A := by
  simp [fsFirstBad]

/-- A first-fixed fiber of at least 95% of the full product has every
other nonfinal single-coordinate projection of mass at least 95% of B. -/
theorem fs_first_fiber_projection {w : C→ℝ} (hw : weightOK w) (hk : 3 ≤ k)
    (K : Finset (Tuple k C)) (first last i : Fin k) (hfl : first ≠ last)
    (hif : i ≠ first) (hil : i ≠ last) (A : Finset C)
    (hK : ∀ t∈K, t last∈A ∧ ∀ j, j ≠ last→t j∉A)
    (x : C) (hgood : (19/20:ℝ)*fsProductFiber (k:=k) w A ≤ fiberMass w first x K)
    (hP : 0 < fsProductFiber (k:=k) w A) :
    (19/20:ℝ)*(1-colorMass w A) ≤
      colorMass w (projection (K.filter (fun t=>t first=x)) i) := by
  classical
  let L := K.filter (fun t=>t first=x)
  let a := colorMass w A
  let b := 1-a
  let F : Fin k→Finset C := fun j=>if j=last then A else if j=i then projection L i else Finset.univ\A
  let Q : Finset (Fin k) := Finset.univ.erase first
  have ha0 : 0 ≤ a := colorMass_nonneg hw A
  have hb0 : 0 ≤ b := by dsimp [b,a];linarith [colorMass_le_one hw A]
  have hQ : ∀ t∈L,∀ j∈Q,t j∈F j := by
    intro t ht j _
    have htK := (Finset.mem_filter.mp ht).1
    by_cases hj : j=last
    · simpa [F,hj] using (hK t htK).1
    by_cases hj' : j=i
    · subst j
      simpa [F,hil] using projection_mem ht i
    · simp [F,hj,hj',(hK t htK).2 j hj]
  have hfirst : first∉Q := by simp [Q]
  have H := fiberMass_le_restricted_prod hw L Q F first x hfirst hQ
  rw [fiber_proj_slice w K first x] at H
  have hlast : last∈Q := Finset.mem_erase.mpr ⟨hfl.symm,Finset.mem_univ _⟩
  have hiQ : i∈Q.erase last := Finset.mem_erase.mpr ⟨hil,Finset.mem_erase.mpr ⟨hif,Finset.mem_univ _⟩⟩
  have hprod : ∏ j∈Q,colorMass w (F j)=a*colorMass w (projection L i)*b^(k-3) := by
    rw [←Finset.mul_prod_erase Q _ hlast,←Finset.mul_prod_erase (Q.erase last) _ hiQ]
    have H' : (∏ j∈(Q.erase last).erase i,colorMass w (F j))=b^(k-3) := by
      calc
        _ = ∏ j∈(Q.erase last).erase i,b := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [F,Finset.ne_of_mem_erase hj,Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj),
            b,a,colorMass_compl hw]
        _ = _ := by
          rw [Finset.prod_const,Finset.card_erase_of_mem hiQ,Finset.card_erase_of_mem hlast]
          simp [Q]
          congr 1
    rw [H']
    simp [F,hil,a,mul_assoc]
  rw [hprod] at H
  have he : fsProductFiber (k:=k) w A=(a*b^(k-3))*b := by
    unfold fsProductFiber
    change a*b^(k-2)=_
    rw [show k-2=k-3+1 by omega,pow_succ]
    ring
  have hpos : 0 < a*b^(k-3) := by
    rw [he] at hP
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hb0)) hP
  rw [he] at hgood
  apply (le_of_mul_le_mul_left ?_ hpos)
  change _  ≤  (a*b^(k-3))*colorMass w (projection L i)
  linarith

theorem fs_first_projection_large {w : C→ℝ} (hw : weightOK w) (hk : 3 ≤ k)
    (K : Finset (Tuple k C)) (first last i : Fin k) (hfl : first ≠ last)
    (hif : i ≠ first) (hil : i ≠ last) (A : Finset C)
    (hK : ∀ t∈K, t last∈A ∧ ∀ j, j ≠ last→t j∉A)
    (x : C) (hx : x∉A) (hxD : x∉fsFirstBad w K first A)
    (hP : 0 < fsProductFiber (k:=k) w A) (hA : colorMass w A < 1/20) :
    (9/10:ℝ) < colorMass w (projection (K.filter (fun t=>t first=x)) i) := by
  have H : (19/20:ℝ)*fsProductFiber (k:=k) w A ≤ fiberMass w first x K := by
    by_contra! h
    exact hxD ((fsFirstBad_mem w K first A x).2 ⟨hx,h⟩)
  have L := fs_first_fiber_projection hw hk K first last i hfl hif hil A hK x H hP
  linarith

/-- Fiber charge for a set supported on D; only colors in D require a bound. -/
theorem fs_mass_le_fiber_charge {w : C → ℝ} (hw : weightOK w)
    (S R : Finset (Tuple k C)) (i : Fin k) (D : Finset C) (ε : ℝ)
    (hSR : S⊆R) (hD : ∀ t∈S,t i∈D) (hε : ∀ c∈D,fiberMass w i c R ≤ ε) :
    mass w S ≤ colorMass w D*ε := by
  classical
  rw [mass_eq_sum_fiber w S i]
  have hzero (c : C) (hc : c∉D) : fiberMass w i c S=0 := by
    apply fiberMass_eq_zero_of_notMem_projection
    intro hp
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hp
    exact hc (he ▸ hD t ht)
  calc
    _ = ∑ c∈D,w c*fiberMass w i c S := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      simp [hzero c hc]
    _  ≤  ∑ c∈D,w c*ε := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_left ((fiberMass_mono hw hSR i c).trans (hε c hc)) (hw.1 c)
    _ = colorMass w D*ε := by rw [colorMass,Finset.sum_mul]

/-- Exact payment with D defined by a positive first-fiber deficit, not
necessarily absent from K. -/
theorem fs_deficit_payment {w : C→ℝ} (hw : weightOK w)
    (T K : Finset (Tuple k C)) (first last : Fin k) (hne : first ≠ last)
    (A : Finset C) (ε : ℝ) (hKT : K⊆T)
    (hK : ∀ t∈K,t last∈A)
    (hε : ∀ i c,fiberMass w i c (T\K) ≤ ε)
    (hGood : ∀ t∈T,t last∈A→∀ i,i ≠ last→t i∉A)
    (hBad : ∀ t∈T,t last∉A→t first∈fsFirstBad w K first A ∨ t last∈fsFirstBad w K first A) :
    mass w T  ≤  colorMass w A*(1-colorMass w A)^(k-1) -
      colorMass w (fsFirstBad w K first A)*((1/20:ℝ)*fsProductFiber (k:=k) w A-3*ε) := by
  classical
  let D := fsFirstBad w K first A
  let P := fsProductFiber (k:=k) w A
  let G := T.filter (fun t=>t last∈A)
  let E := T.filter (fun t=>t last∉A)
  let B := mainBox last A
  let M := deficitBox first last A D
  have hDA : Disjoint D A := by
    apply Finset.disjoint_left.mpr
    intro c hc ha
    exact ((fsFirstBad_mem w K first A c).mp hc).1 ha
  have hGB : G⊆B := by
    intro t ht
    obtain ⟨ht,hl⟩ := Finset.mem_filter.mp ht
    change t∈mainBox last A
    rw [mainBox,mem_box]
    intro i
    by_cases hi : i=last
    · simpa [hi] using hl
    · simp [hi,hGood t ht hl i hi]
  have hMB : M⊆B := deficitBox_subset first last A D hDA
  have hMi : ∀ t∈M,t first∈D := by
    intro t ht
    change t∈deficitBox first last A D at ht
    rw [deficitBox,mem_box] at ht
    simpa [hne] using ht first
  have hTbound : ∀ c∈D,fiberMass w first c T ≤ (19/20:ℝ)*P+ε := by
    intro c hc
    have H := ((fsFirstBad_mem w K first A c).mp hc).2
    have H' := hε first c
    rw [fiberMass_sdiff w first c hKT] at H'
    exact (by change fiberMass w first c T ≤ (19/20:ℝ)*fsProductFiber (k:=k) w A+ε;linarith)
  have hcharge : mass w (M∩G) ≤ colorMass w D*((19/20:ℝ)*P+ε) :=
    fs_mass_le_fiber_charge hw _ T first D _
      (fun t ht=>(Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).1)
      (fun t ht=>hMi t (Finset.mem_inter.mp ht).1) hTbound
  have hmiss : mass w M-colorMass w D*((19/20:ℝ)*P+ε) ≤ mass w B-mass w G := by
    have hsub : M\(M∩G)⊆B\G := by
      intro t ht
      obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
      exact Finset.mem_sdiff.mpr ⟨hMB ht,fun hg=>hn (Finset.mem_inter.mpr ⟨ht,hg⟩)⟩
    have H := mass_mono hw hsub
    rw [mass_sdiff w (Finset.inter_subset_left : M∩G⊆M),mass_sdiff w hGB] at H
    linarith
  have hMmass : mass w M=colorMass w D*P := mass_deficitBox hw first last hne A D
  have hE : E⊆T\K := by
    intro t ht
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_sdiff.mpr ⟨ht,fun hkt=>hn (hK t hkt)⟩
  let E₁ := E.filter (fun t=>t first∈D)
  let E₂ := E.filter (fun t=>t last∈D)
  have hCover : E⊆E₁∪E₂ := by
    intro t ht
    obtain ⟨htT,hn⟩ := Finset.mem_filter.mp ht
    rcases hBad t htT hn with hf|hl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht,hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht,hl⟩))
  have hE1 : mass w E₁ ≤ colorMass w D*ε :=
    mass_le_fiber_charge hw _ _ first D ε (fun t ht=>hE (Finset.mem_filter.mp ht).1)
      (fun t ht=>(Finset.mem_filter.mp ht).2) (hε first)
  have hE2 : mass w E₂ ≤ colorMass w D*ε :=
    mass_le_fiber_charge hw _ _ last D ε (fun t ht=>hE (Finset.mem_filter.mp ht).1)
      (fun t ht=>(Finset.mem_filter.mp ht).2) (hε last)
  have hExtra := (mass_mono hw hCover).trans (mass_union_le hw E₁ E₂)
  have hpart : mass w T=mass w G+mass w E := mass_partition w T _
  have hB : mass w B=colorMass w A*(1-colorMass w A)^(k-1) := mass_mainBox hw last A
  change _ ≤ colorMass w A*(1-colorMass w A)^(k-1)-colorMass w D*((1/20:ℝ)*P-3*ε)
  linarith

theorem fs_deficit_delta_upper {w : C→ℝ} (hw : weightOK w) (hk : 2 ≤ k)
    (T K : Finset (Tuple k C)) (first last : Fin k) (hne : first ≠ last)
    (A : Finset C) (ε : ℝ) (hKT : K⊆T)
    (hK : ∀ t∈K,t last∈A)
    (hε : ∀ i c,fiberMass w i c (T\K) ≤ ε)
    (hGood : ∀ t∈T,t last∈A→∀ i,i ≠ last→t i∉A)
    (hBad : ∀ t∈T,t last∉A→t first∈fsFirstBad w K first A ∨ t last∈fsFirstBad w K first A)
    (hmargin : 3*ε ≤ (1/20:ℝ)*fsProductFiber (k:=k) w A) :
    mass w T ≤ tcDelta k := by
  have H := fs_deficit_payment hw T K first last hne A ε hKT hK hε hGood hBad
  have hpen : 0 ≤ colorMass w (fsFirstBad w K first A)*((1/20:ℝ)*fsProductFiber (k:=k) w A-3*ε) :=
    mul_nonneg (colorMass_nonneg hw _) (by linarith)
  exact (H.trans (sub_le_self _ hpen)).trans (tc_delta_upper k hk _ (colorMass_nonneg hw _) (colorMass_le_one hw _))

end LSZTightCycles.ShortCycle
