module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCMass
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCProduct
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArithmetic
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

theorem colorMass_le_compl {w : C → ℝ} (hw : weightOK w) {A B : Finset C}
    (h : Disjoint A B) : colorMass w B ≤ 1 - colorMass w A := by
  rw [← colorMass_compl hw A]
  apply colorMass_mono hw
  intro c hc
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ha => (Finset.disjoint_left.mp h ha hc)⟩

theorem projection_sum_le_one_of_disjoint {w : C → ℝ} (hw : weightOK w)
    {A B : Finset C} (h : Disjoint A B) :
    colorMass w A + colorMass w B ≤ 1 := by
  linarith [colorMass_le_compl hw h]

theorem exists_color_of_large_projections {w : C → ℝ} (hw : weightOK w)
    {A B : Finset C} (hA : (1/2:ℝ) < colorMass w A) (hB : (1/2:ℝ) < colorMass w B) :
    ∃ c ∈ A, c ∈ B := by
  by_contra! h
  have hd : Disjoint A B := Finset.disjoint_left.mpr h
  linarith [projection_sum_le_one_of_disjoint hw hd]

theorem colorMass_le_one_sub_of_disjoint {w : C → ℝ} (hw : weightOK w)
    {K : Finset (Tuple k C)} {j : Fin k} {A : Finset C}
    (h : Disjoint (projection K j) A) :
    colorMass w (projection K j) ≤ 1 - colorMass w A :=
  colorMass_le_compl hw h.symm

theorem core_separation
    {w : C → ℝ} (hw : weightOK w) (hk : 601 ≤ k)
    (K : Finset (Tuple k C)) (first last : Fin k) (I : Finset (Fin k))
    (hne : first ≠ last) (hfirst : first ∉ I) (hlast : last ∉ I)
    (hcard : I.card = tcL k)
    (hAX : Disjoint (projection K last) (projection K first))
    (ha_le_x : colorMass w (projection K last) ≤ colorMass w (projection K first))
    (hlocal : ∀ j ∈ I, Disjoint (projection K j) (projection K first) ∨
      Disjoint (projection K j) (projection K last))
    (hq : (73/200:ℝ) < (k:ℝ)*mass w K) :
    (∀ j ∈ I, Disjoint (projection K j) (projection K last)) ∧
      mass w K ≤ colorMass w (projection K last) *
        (1 - colorMass w (projection K last))^(tcL k+1) := by
  classical
  let a := colorMass w (projection K last)
  let x := colorMass w (projection K first)
  let b := 1-a
  let f : Fin k → ℝ := fun i => colorMass w (projection K i)
  have ha0 : 0 ≤ a := colorMass_nonneg hw _
  have hx0 : 0 ≤ x := colorMass_nonneg hw _
  have ha1 : a ≤ 1 := colorMass_le_one hw _
  have hx1 : x ≤ 1 := colorMass_le_one hw _
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hx_le_b : x ≤ b := colorMass_le_compl hw hAX
  have hI : ∀ j ∈ I, f j ≤ b := by
    intro j hj
    rcases hlocal j hj with h | h
    · have hJ := colorMass_le_one_sub_of_disjoint hw h
      dsimp [f,b,a,x] at *
      linarith
    · exact colorMass_le_one_sub_of_disjoint hw h
  have hf0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ f i :=
    fun i _ => colorMass_nonneg hw _
  have hf1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), f i ≤ 1 :=
    fun i _ => colorMass_le_one hw _
  have hqprod : mass w K ≤ ∏ i : Fin k, f i := mass_le_projection_prod hw K
  have Lpos : 1 ≤ tcL k := by
    have H := (tc_params k hk).2.2.2.2.1
    omega
  have mainsep : ∀ j ∈ I, Disjoint (projection K j) (projection K last) := by
    intro j hj
    rcases hlocal j hj with hbad | hgood
    · have jf : j ≠ first := fun he => hfirst (he ▸ hj)
      have jl : j ≠ last := fun he => hlast (he ▸ hj)
      let D : Finset (Fin k) := {first,last,j}
      let J : Finset (Fin k) := I.erase j
      have hJD : J ⊆ Finset.univ \ D := by
        intro z hz
        have hzj := Finset.mem_erase.mp hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton]
        rintro (he|he|he)
        · exact hfirst (he ▸ hzj.2)
        · exact hlast (he ▸ hzj.2)
        · exact hzj.1 he
      have hprod := prod_fixed_bound Finset.univ D J f b (Finset.subset_univ _) hJD
        hf0 hf1 hb0 (fun z hz => hI z (Finset.mem_of_mem_erase hz))
      have hDj : (∏ i ∈ D, f i) = x*a*f j := by
        simp [D, Finset.prod_insert, hne, jf.symm, jl.symm, f, x, a, mul_assoc]
      have hJc : J.card = tcL k-1 := by
        dsimp [J]
        rw [Finset.card_erase_of_mem hj, hcard]
      rw [hDj, hJc] at hprod
      have hjb : f j ≤ 1-x := colorMass_le_one_sub_of_disjoint hw hbad
      have hcap : x*(1-x) ≤ (1/4:ℝ) := by nlinarith [sq_nonneg (x-1/2)]
      have hh : mass w K ≤ (1/4:ℝ)*a*b^(tcL k-1) := by
        calc
          _ ≤ x*a*f j*b^(tcL k-1) := hqprod.trans hprod
          _ ≤ x*a*(1-x)*b^(tcL k-1) := by gcongr
          _ = x*(1-x)*a*b^(tcL k-1) := by ring
          _ ≤ (1/4:ℝ)*a*b^(tcL k-1) := by gcongr
      have H1 := tc_one_special (tcL k) Lpos a ha0 ha1
      have H2 := tc_fourL_contra k (tcL k) (by omega) (tc_params k hk).2.2.2.2.1
      have H3 : mass w K ≤ (1/4:ℝ)/(tcL k:ℝ) := by
        apply hh.trans
        dsimp [b]
        calc
          (1/4:ℝ)*a*(1-a)^(tcL k-1) = (1/4:ℝ)*(a*(1-a)^(tcL k-1)) := by ring
          _ ≤ (1/4:ℝ)*(1/(tcL k:ℝ)) := by gcongr
          _ = _ := by ring
      have Hk : (0:ℝ)<k := by positivity
      have HH := mul_le_mul_of_nonneg_left H3 Hk.le
      have H2' : (1/4:ℝ)/(tcL k:ℝ) < (73/200:ℝ)/(k:ℝ) := by
        convert H2 using 1; ring
      have H4 := mul_lt_mul_of_pos_left H2' Hk
      have hEq : (k:ℝ)*((73/200:ℝ)/(k:ℝ))=73/200 := by field_simp
      rw [hEq] at H4
      linarith
    · exact hgood
  refine ⟨mainsep, ?_⟩
  let D : Finset (Fin k) := {first,last}
  have hID : I ⊆ Finset.univ \ D := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [D, Finset.mem_insert, Finset.mem_singleton]
    rintro (he|he)
    · exact hfirst (he ▸ hj)
    · exact hlast (he ▸ hj)
  have hprod := prod_fixed_bound Finset.univ D I f b (Finset.subset_univ _) hID
    hf0 hf1 hb0 (fun j hj => hI j hj)
  have hD : (∏ i ∈ D, f i) = x*a := by simp [D, Finset.prod_insert, hne, f,x,a]
  rw [hD, hcard] at hprod
  calc
    mass w K ≤ x*a*b^tcL k := hqprod.trans hprod
    _ ≤ b*a*b^tcL k := by gcongr
    _ = a*b^(tcL k+1) := by rw [pow_succ]; ring

end LSZTightCycles.ShortCycle
