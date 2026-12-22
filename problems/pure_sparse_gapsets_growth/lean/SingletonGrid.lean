module

public import problems.pure_sparse_gapsets_growth.lean.Structural
public import problems.pure_sparse_gapsets_growth.lean.SingletonEncoding
public import problems.pure_sparse_gapsets_growth.lean.StatePolynomial

@[expose] public section

open Finset
open scoped PowerSeries
namespace GapsetGrowth

abbrev SingletonGrid (n : ℕ) :=
  Σ v : Fin (2*(n+1)), Σ d : Fin (n+1),
    {p : {p : Param // p.Positive (v.val+1) d.val ∧ p.C.card=1} // p.val.weight=n}

theorem singleton_weight_eq {p : Param} {v d : ℕ} (h : p.Positive v d)
    (hc : p.C.card=1) : p.weight=p.L.card+d := by
  unfold Param.weight Param.a
  rw [h.2.1,card_empty,hc,h.2.2.1,h.2.2.2.1]
  have he : (((v+d:ℕ):ℤ)-(v:ℤ)).toNat=d := by omega
  rw [he]
  omega

theorem singleton_grid_bounds {p : Param} {v d n : ℕ} (h : p.Positive v d)
    (hc : p.C.card=1) (hw : p.weight=n) : v+1≤2*(n-d) ∧ d≤n ∧ v+d≤2*n+2 := by
  have hb : v+1≤2*p.L.card := pair_cover_card h.2.2.2.2
    (h.1.2.2.1 (Param.pos_v_mem h)) (h.1.2.2.2.2 v (Param.pos_v_mem h))
  have hs := singleton_weight_eq h hc
  omega

theorem singleton_fibre_mem {p : Param} {v d n : ℕ} (h : p.Positive v d)
    (hc : p.C.card=1) (hw : p.weight=n) : p∈singletonParams n := by
  have hbound := singleton_grid_bounds h hc hw
  classical
  unfold singletonParams
  apply mem_filter.mpr
  refine ⟨params_mem_iff.mpr ⟨?_,?_,?_,h.1,hw⟩,h.2.1,hc⟩
  · intro x hx
    have hh := Param.pos_L_range h hx
    exact mem_Icc.mpr ⟨by omega,hh.2.trans hbound.2.2⟩
  · rw [h.2.1]
    exact empty_subset _
  · intro x hx
    have hh := Param.pos_L_range h (h.1.2.2.1 hx)
    exact mem_Icc.mpr ⟨by omega,hh.2.trans hbound.2.2⟩

noncomputable def singletonGrid_toParams (n : ℕ) (g : SingletonGrid n) : {p // p∈singletonParams n} :=
  ⟨g.2.2.val.val,singleton_fibre_mem g.2.2.val.property.1 g.2.2.val.property.2 g.2.2.property⟩

theorem singletonGrid_toParams_injective (n:ℕ) : Function.Injective (singletonGrid_toParams n) := by
  rintro ⟨v,d,p⟩ ⟨v',d',p'⟩ he
  have heq : p.val.val=p'.val.val := congrArg Subtype.val he
  have h := p.val.property.1
  have h' := p'.val.property.1
  have hv : v=v' := by
    apply Fin.ext
    have hh : p.val.val.v=p'.val.val.v := congrArg Param.v heq
    rw [h.2.2.1,h'.2.2.1] at hh
    omega
  subst v'
  have hd : d=d' := by
    apply Fin.ext
    have hh : p.val.val.u=p'.val.val.u := congrArg Param.u heq
    rw [h.2.2.2.1,h'.2.2.2.1] at hh
    omega
  subst d'
  have hp : p=p' := Subtype.ext (Subtype.ext heq)
  subst p'
  rfl

theorem singletonGrid_toParams_surjective (n:ℕ) : Function.Surjective (singletonGrid_toParams n) := by
  rintro ⟨p,hp⟩
  obtain ⟨hpar,hH,hC⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,hpv,hpw⟩ := params_mem_iff.mp hpar
  obtain ⟨v,d,hpos⟩ := Param.positive_of_H_empty hpv hH
  have hb := singleton_grid_bounds hpos hC hpw
  have hvl : v-1<2*(n+1) := by omega
  have hdl : d<n+1 := by omega
  have he : v-1+1=v := by have := hpos.2.2.2.2; omega
  let i : Fin (2*(n+1)) := ⟨v-1,hvl⟩
  let j : Fin (n+1) := ⟨d,hdl⟩
  have hh : p.Positive (i.val+1) j.val := by simpa [i,j,he] using hpos
  refine ⟨⟨i,j,⟨⟨p,hh,hC⟩,hpw⟩⟩,?_⟩
  rfl

noncomputable def singletonGridEquiv (n:ℕ) : SingletonGrid n ≃ {p // p∈singletonParams n} :=
  Equiv.ofBijective _ ⟨singletonGrid_toParams_injective n,singletonGrid_toParams_surjective n⟩

#print axioms singletonGridEquiv
end GapsetGrowth
