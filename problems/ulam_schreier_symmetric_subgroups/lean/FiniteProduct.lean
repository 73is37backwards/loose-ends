module
public import problems.ulam_schreier_symmetric_subgroups.lean.Defs
@[expose] public section

namespace UlamSchreier
open Set MeasurableSpace Cardinal

/-- On an indexed product, use full power-set σ-algebras on the individual factors. -/
@[instance_reducible]
def tupleSigma (ι α : Type*) : MeasurableSpace (ι → α) :=
  @MeasurableSpace.pi ι (fun _ => α) (fun _ => ⊤)

theorem kunen_mixed {α β : Type*} (h : Kunen α) (e : β ≃ α)
    (S : Set (α × β)) : @MeasurableSet _ ((⊤ : MeasurableSpace α).prod ⊤) S := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have hm : @Measurable (α × β) (α × α)
      ((⊤ : MeasurableSpace α).prod ⊤) (rectSigma α)
      (fun p => (p.1, e p.2)) := by
    exact measurable_fst.prodMk (measurable_from_top.comp measurable_snd)
  have hs := hm (h ((fun p : α × α => (p.1, e.symm p.2)) ⁻¹' S))
  convert hs using 1
  ext p
  simp

theorem tupleSigma_fin_eq_top {α : Type} [Infinite α] (h : Kunen α) :
    ∀ n : ℕ, tupleSigma (Fin n) α = ⊤ := by
  intro n
  induction n with
  | zero =>
      apply le_antisymm le_top
      intro S _
      exact @Subsingleton.measurableSet (Fin 0 → α) (tupleSigma (Fin 0) α) _ S
  | succ n ih =>
      let : MeasurableSpace α := ⊤
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
      apply le_antisymm le_top
      intro S _
      have hp : @MeasurableSet (α × (Fin n → α))
          ((⊤ : MeasurableSpace α).prod (tupleSigma (Fin n) α)) (e.symm ⁻¹' S) := by
        rw [ih]
        by_cases hn : n = 0
        · subst n
          let d : Fin 0 → α := Fin.elim0
          have hs : @MeasurableSet α ⊤ ((fun a => (a,d)) ⁻¹' (e.symm ⁻¹' S)) :=
            measurableSet_top
          have hf : @Measurable (α × (Fin 0 → α)) α
              ((⊤ : MeasurableSpace α).prod ⊤) ⊤ Prod.fst := measurable_fst
          have hEq : Prod.fst ⁻¹' ((fun a => (a,d)) ⁻¹' (e.symm ⁻¹' S)) = e.symm ⁻¹' S := by
            ext p
            have hd : (p.1, d) = p := Prod.ext rfl (Subsingleton.elim _ _)
            change (p.1, d) ∈ e.symm ⁻¹' S ↔ p ∈ e.symm ⁻¹' S
            rw [hd]
          exact hEq ▸ hf hs
        · have hc : #(Fin n → α) = #α := by
            rw [← Cardinal.power_def, Cardinal.mk_fin]
            exact Cardinal.pow_eq (Cardinal.aleph0_le_mk α) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
              Cardinal.natCast_lt_aleph0
          exact kunen_mixed h (Cardinal.eq.mp hc).some _
      have hs := e.measurable_toFun hp
      have heq : e ⁻¹' (e.symm ⁻¹' S) = S := by
        ext x
        change e.symm (e x) ∈ S ↔ x ∈ S
        rw [e.symm_apply_apply]
      exact heq ▸ hs

theorem tupleSigma_eq_top {ι α : Type} [Finite ι] [Infinite α] (h : Kunen α) :
    tupleSigma ι α = ⊤ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : MeasurableSpace α := ⊤
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => α) (Fintype.equivFin ι)
  apply le_antisymm le_top
  intro S _
  have hs : @MeasurableSet (Fin (Fintype.card ι) → α)
      (tupleSigma (Fin (Fintype.card ι)) α) (e.symm ⁻¹' S) := by
    rw [tupleSigma_fin_eq_top h]
    exact measurableSet_top
  have hm := e.measurable_toFun hs
  have heq : e ⁻¹' (e.symm ⁻¹' S) = S := by
    ext x
    change e.symm (e x) ∈ S ↔ x ∈ S
    rw [e.symm_apply_apply]
  exact heq ▸ hm

end UlamSchreier
