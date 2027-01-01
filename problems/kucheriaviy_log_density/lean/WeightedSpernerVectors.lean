module
public import problems.kucheriaviy_log_density.lean.WeightedSpernerLYM
public import problems.kucheriaviy_log_density.lean.RankDefinitions
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

namespace Normal
variable {α β : Type*} [DecidableEq α] [Preorder α] [DecidableEq β] [Preorder β]
variable (P : Normal α) (e : α ≃o β)

omit [DecidableEq β] in
theorem mem_transportLayer {x : β} {n : ℕ} :
    x∈(P.layer n).map e.toEquiv.toEmbedding ↔ e.symm x∈P.layer n := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    simpa using hy
  · intro hx
    exact mem_map.mpr ⟨e.symm x,hx,e.apply_symm_apply x⟩

omit [DecidableEq β] in
theorem sum_transport (n : ℕ) (f : α→ℝ) :
    ∑ x∈(P.layer n).map e.toEquiv.toEmbedding,f (e.symm x) =
      ∑ x∈P.layer n,f x := by
  rw [sum_map]
  apply sum_congr rfl
  intro x hx
  congr 1
  exact e.symm_apply_apply x

/-- Transport a normalized weighted structure along an order isomorphism. -/
def transport : Normal β where
  rank x := P.rank (e.symm x)
  weight x := P.weight (e.symm x)
  layer n := (P.layer n).map e.toEquiv.toEmbedding
  mem_layer x n := (P.mem_transportLayer e).trans (P.mem_layer _ _)
  weight_pos x := P.weight_pos _
  mass_pos n := by
    rw [P.sum_transport e]; exact P.mass_pos n
  mass_lc n := by
    simp only [P.sum_transport e]; exact P.mass_lc n
  flow n x y := P.flow n (e.symm x) (e.symm y)
  flow_nonneg n x y hx hy := P.flow_nonneg n _ _ ((P.mem_transportLayer e).1 hx) ((P.mem_transportLayer e).1 hy)
  flow_support n x y hx hy hxy :=
    P.flow_support n _ _ ((P.mem_transportLayer e).1 hx) ((P.mem_transportLayer e).1 hy)
      (fun h => hxy (e.symm.le_iff_le.mp h))
  flow_row n x hx := by
    simpa only [P.sum_transport e] using
      P.flow_row n (e.symm x) ((P.mem_transportLayer e).1 hx)
  flow_col n y hy := by
    rw [P.sum_transport e n (fun x=>P.flow n x (e.symm y)),P.sum_transport e (n+1) P.weight]
    exact P.flow_col n (e.symm y) ((P.mem_transportLayer e).1 hy)

def natNormal (q : ℝ) (hq : 0<q) : Normal ℕ where
  rank n := n
  weight n := q^n
  layer n := {n}
  mem_layer x n := by simp
  weight_pos n := pow_pos hq _
  mass_pos n := by simpa using pow_pos hq n
  mass_lc n := by simp [pow_add,pow_two]; ring_nf; exact le_rfl
  flow _ _ _ := 1
  flow_nonneg _ _ _ _ _ := by norm_num
  flow_support n x y hx hy hxy := by
    simp only [mem_singleton] at hx hy
    exfalso; exact hxy (by omega)
  flow_row n x hx := by
    simp only [mem_singleton] at hx
    simp [hx,(pow_pos hq n).ne']
  flow_col n y hy := by
    simp only [mem_singleton] at hy
    simp [hy,(pow_pos hq (n+1)).ne']

def oneIso : ℕ ≃o (Fin 1→ℕ) where
  toEquiv := {
    toFun := fun n _=>n
    invFun := fun e=>e 0
    left_inv := fun _=>rfl
    right_inv := fun e=>funext (fun i=>by rw [Subsingleton.elim i (0:Fin 1)]) }
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      exact h 0
    · intro h i
      exact h

def snocIso (d : ℕ) : ((Fin d→ℕ)×ℕ) ≃o (Fin (d+1)→ℕ) :=
  OrderIso.prodComm.trans (Fin.snocOrderIso (fun _=>ℕ))

theorem snocIso_symm_fst (d : ℕ) (x : Fin (d+1)→ℕ) (i : Fin d) :
    ((snocIso d).symm x).1 i=x i.castSucc := rfl

theorem snocIso_symm_snd (d : ℕ) (x : Fin (d+1)→ℕ) :
    ((snocIso d).symm x).2=x (Fin.last d) := rfl

end Normal

def vectorNormal : (d : ℕ) → (q : Fin (d+1)→ℝ) → (∀ i, 0<q i) →
    Normal (Fin (d+1)→ℕ)
  | 0,q,hq => (Normal.natNormal (q 0) (hq 0)).transport Normal.oneIso
  | d+1,q,hq =>
    let p : Normal (Fin (d+1)→ℕ) := vectorNormal d (fun i=>q i.castSucc) (fun i=>hq i.castSucc)
    (p.adjoin (q (Fin.last (d+1))) (hq _)).transport (Normal.snocIso (d+1))

theorem vectorNormal_rank (d : ℕ) (q : Fin (d+1)→ℝ) (hq : ∀ i,0<q i) (x : Fin (d+1)→ℕ) :
    (vectorNormal d q hq).rank x=∑ i,x i := by
  induction d with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    change (vectorNormal d (fun i=>q i.castSucc) (fun i=>hq i.castSucc)).rank
      ((Normal.snocIso (d+1)).symm x).1 + ((Normal.snocIso (d+1)).symm x).2=_
    rw [ih,Normal.snocIso_symm_snd]
    rfl

theorem vectorNormal_weight (d : ℕ) (q : Fin (d+1)→ℝ) (hq : ∀ i,0<q i) (x : Fin (d+1)→ℕ) :
    (vectorNormal d q hq).weight x=vectorWeight q x := by
  induction d with
  | zero => rw [vectorWeight,Fin.prod_univ_one]; rfl
  | succ d ih =>
    rw [vectorWeight,Fin.prod_univ_castSucc]
    change (vectorNormal d (fun i=>q i.castSucc) (fun i=>hq i.castSucc)).weight
      ((Normal.snocIso (d+1)).symm x).1 * q (Fin.last (d+1)) ^ ((Normal.snocIso (d+1)).symm x).2=_
    rw [ih,Normal.snocIso_symm_snd]
    rfl

theorem vectorNormal_layer (d : ℕ) (q : Fin (d+1)→ℝ) (hq : ∀ i,0<q i) (k : ℕ) :
    (vectorNormal d q hq).layer k=rankLayer (d+1) k := by
  ext x
  rw [(vectorNormal d q hq).mem_layer,mem_rankLayer,vectorNormal_rank]

theorem vectorNormal_mass (d : ℕ) (q : Fin (d+1)→ℝ) (hq : ∀ i,0<q i) (k : ℕ) :
    (vectorNormal d q hq).mass k=rankMass q k := by
  simp only [Normal.mass,rankMass,vectorNormal_layer,vectorNormal_weight]

/-- Every finite antichain has weight at most any common upper bound for geometric rank masses. -/
theorem exponent_antichain_bound {d : ℕ} (q : Fin (d+1)→ℝ) (hq : ∀ i,0<q i)
    (A : Finset (Fin (d+1)→ℕ)) (hA : ∀ e∈A,∀ f∈A,e≤f→e=f)
    (H : ℝ) (hH : ∀ k,rankMass q k≤H) :
    (∑ e∈A,vectorWeight q e)≤H := by
  have hh := (vectorNormal d q hq).antichain_mass_le A hA H
    (fun k=>by rw [vectorNormal_mass]; exact hH k)
  simpa only [vectorNormal_weight] using hh

end
end Kucheriaviy.WeightedSperner
