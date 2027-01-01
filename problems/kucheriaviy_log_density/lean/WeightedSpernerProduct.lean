module
public import problems.kucheriaviy_log_density.lean.WeightedSpernerFlow
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Hom.Basic

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

structure Normal (α : Type*) [DecidableEq α] [Preorder α] where
  rank : α → ℕ
  weight : α → ℝ
  layer : ℕ → Finset α
  mem_layer : ∀ x n, x ∈ layer n ↔ rank x=n
  weight_pos : ∀ x, 0<weight x
  mass_pos : ∀ n, 0<∑ x∈layer n,weight x
  mass_lc : ∀ n, (∑ x∈layer n,weight x)*(∑ x∈layer (n+2),weight x) ≤
    (∑ x∈layer (n+1),weight x)^2
  flow : ℕ → α → α → ℝ
  flow_nonneg : ∀ n x y, x∈layer n → y∈layer (n+1) → 0≤flow n x y
  flow_support : ∀ n x y, x∈layer n → y∈layer (n+1) → ¬x≤y → flow n x y=0
  flow_row : ∀ n x, x∈layer n → ∑ y∈layer (n+1),flow n x y=weight x/(∑ y∈layer n,weight y)
  flow_col : ∀ n y, y∈layer (n+1) → ∑ x∈layer n,flow n x y=weight y/(∑ x∈layer (n+1),weight x)

namespace Normal
variable {α : Type*} [DecidableEq α] [Preorder α]
variable (P : Normal α)

def mass (n : ℕ) : ℝ := ∑ x∈P.layer n,P.weight x

theorem mass_positive (n : ℕ) : 0<P.mass n := P.mass_pos n

def newLayer (n : ℕ) : Finset (α × ℕ) :=
  (range (n+1)).biUnion fun i => (P.layer i).image fun x => (x,n-i)

theorem mem_newLayer {n : ℕ} {x : α × ℕ} :
    x∈P.newLayer n ↔ P.rank x.1+x.2=n := by
  rcases x with ⟨x,j⟩
  simp only [newLayer, mem_biUnion, mem_image, mem_range, Prod.mk.injEq, P.mem_layer]
  constructor
  · rintro ⟨i,hi,y,hy,rfl,rfl⟩
    omega
  · intro h
    exact ⟨P.rank x,by omega,x,rfl,rfl,by omega⟩

theorem sum_newLayer (n : ℕ) (F : α × ℕ → ℝ) :
    ∑ y∈P.newLayer n,F y = ∑ i∈range (n+1),∑ x∈P.layer i,F (x,n-i) := by
  unfold newLayer
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i hi
    rw [sum_image]
    intro x hx y hy he
    exact Prod.mk.inj he |>.1
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,hae⟩ := mem_image.mp hx
    obtain ⟨b,hb,hbe⟩ := mem_image.mp hy
    have hh := congrArg Prod.snd (hae.trans hbe.symm)
    have hi' : i < n+1 := mem_range.mp hi
    have hj' : j < n+1 := mem_range.mp hj
    exact hij (by omega)

def rescale (q : ℝ) (i : ℕ) : ℝ := P.mass i / q^i

theorem rescale_pos {q : ℝ} (hq : 0<q) : ∀ i, 0<P.rescale q i :=
  fun i => div_pos (P.mass_positive i) (pow_pos hq _)

theorem rescale_lc {q : ℝ} (hq : 0<q) (i : ℕ) :
    P.rescale q i * P.rescale q (i+2) ≤ (P.rescale q (i+1))^2 := by
  unfold rescale
  rw [div_mul_div_comm,div_pow,show q^(i+2)=q^i*q^2 by rw [pow_add],
    show q^(i+1)=q^i*q by rw [pow_succ]]
  have he : q^i*(q^i*q^2) = (q^i*q)^2 := by ring
  rw [he]
  exact div_le_div_of_nonneg_right (P.mass_lc i) (by positivity)

def newWeight (q : ℝ) (x : α × ℕ) : ℝ := P.weight x.1*q^x.2

def newMass (q : ℝ) (n : ℕ) : ℝ := ∑ x∈P.newLayer n,P.newWeight q x

theorem newMass_eq {q : ℝ} (hq : 0<q) (n : ℕ) :
    P.newMass q n=q^n*pref (P.rescale q) n := by
  rw [newMass,sum_newLayer,pref,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  simp only [newWeight, ←sum_mul]
  change P.mass i*q^(n-i)=q^n*(P.mass i/q^i)
  have he : n=i+(n-i) := by omega
  conv_rhs => rw [he,pow_add]
  field_simp [show q^i≠0 by positivity]

theorem newMass_pos {q : ℝ} (hq : 0<q) (n : ℕ) :
    0<P.newMass q n := by
  rw [newMass_eq P hq]
  exact mul_pos (pow_pos hq _) (pref_pos (P.rescale_pos hq) _)

theorem newMass_lc {q : ℝ} (hq : 0<q) (n : ℕ) :
    P.newMass q n*P.newMass q (n+2)≤(P.newMass q (n+1))^2 := by
  simp only [newMass_eq P hq,pow_add,pow_one]
  rw [show (q^n*pref (P.rescale q) n)*(q^n*q^2*pref (P.rescale q) (n+2)) =
      (q^n*q)^2*(pref (P.rescale q) n*pref (P.rescale q) (n+2)) by ring,
      show (q^n*q*pref (P.rescale q) (n+1))^2 =
      (q^n*q)^2*(pref (P.rescale q) (n+1))^2 by ring]
  exact mul_le_mul_of_nonneg_left (pref_logconcave (P.rescale_pos hq) (P.rescale_lc hq) n) (sq_nonneg _)

-- Two transfer components: preserve the old vertex, or increment it and preserve the new coordinate.
def stayFlow (q : ℝ) (n : ℕ) (x y : α×ℕ) : ℝ :=
  if x.1=y.1 then stay (P.rescale q) n (P.rank x.1)*(P.weight x.1/P.mass (P.rank x.1)) else 0

def upFlow (q : ℝ) (n : ℕ) (x y : α×ℕ) : ℝ :=
  if x.2=y.2 then up (P.rescale q) n (P.rank x.1)*P.flow (P.rank x.1) x.1 y.1 else 0

def newFlow (q : ℝ) (n : ℕ) (x y : α×ℕ) : ℝ :=
  P.stayFlow q n x y + P.upFlow q n x y

theorem newFlow_nonneg {q : ℝ} (hq : 0<q) (n : ℕ) (x y : α×ℕ)
    (hx : x∈P.newLayer n) (hy : y∈P.newLayer (n+1)) :
    0≤P.newFlow q n x y := by
  have hx' := mem_newLayer P |>.1 hx
  have hy' := mem_newLayer P |>.1 hy
  unfold newFlow stayFlow upFlow
  apply add_nonneg
  · split
    · exact mul_nonneg (stay_nonneg (P.rescale_pos hq) (P.rescale_lc hq) (by omega))
        (div_pos (P.weight_pos _) (P.mass_positive _)).le
    · exact le_rfl
  · split
    next he =>
      have hr : P.rank y.1=P.rank x.1+1 := by omega
      exact mul_nonneg (up_nonneg (P.rescale_pos hq) _ _)
        (P.flow_nonneg _ _ _ ((P.mem_layer _ _).2 rfl) ((P.mem_layer _ _).2 hr))
    · exact le_rfl

theorem newFlow_support {q : ℝ} (n : ℕ) (x y : α×ℕ)
    (hx : x∈P.newLayer n) (hy : y∈P.newLayer (n+1)) (hxy : ¬x≤y) :
    P.newFlow q n x y=0 := by
  have hx' := mem_newLayer P |>.1 hx
  have hy' := mem_newLayer P |>.1 hy
  unfold newFlow stayFlow upFlow
  split
  next he =>
    exfalso
    apply hxy
    change x.1≤y.1 ∧ x.2≤y.2
    exact ⟨he.le, by rw [he] at hx'; omega⟩
  next he =>
    split
    next he' =>
      have hr : P.rank y.1=P.rank x.1+1 := by omega
      have hh : ¬x.1≤y.1 := by
        intro h
        exact hxy ⟨h,he'.le⟩
      rw [P.flow_support _ _ _ ((P.mem_layer _ _).2 rfl) ((P.mem_layer _ _).2 hr) hh]
      simp
    · simp

theorem stay_row (q : ℝ) (n : ℕ) (x : α×ℕ) (hx : x∈P.newLayer n) :
    ∑ y∈P.newLayer (n+1),P.stayFlow q n x y =
      stay (P.rescale q) n (P.rank x.1)*(P.weight x.1/P.mass (P.rank x.1)) := by
  let y : α×ℕ := (x.1,x.2+1)
  have hy : y∈P.newLayer (n+1) := by
    apply (P.mem_newLayer).2
    have hh := (P.mem_newLayer).1 hx
    dsimp [y]; omega
  rw [sum_eq_single y]
  · simp [stayFlow,y]
  · intro b hb hne
    unfold stayFlow
    split
    next he =>
      exfalso
      apply hne
      have hh := (P.mem_newLayer).1 hx
      have hh' := (P.mem_newLayer).1 hb
      rw [he] at hh
      exact Prod.ext he.symm (by dsimp [y]; omega)
    · rfl
  · intro hh; exact (False.elim (hh hy))

theorem up_row (q : ℝ) (n : ℕ) (x : α×ℕ) (hx : x∈P.newLayer n) :
    ∑ y∈P.newLayer (n+1),P.upFlow q n x y =
      up (P.rescale q) n (P.rank x.1)*(P.weight x.1/P.mass (P.rank x.1)) := by
  let B := (P.layer (P.rank x.1+1)).image (fun y => (y,x.2))
  have hs : B⊆P.newLayer (n+1) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hh := (P.mem_layer _ _).1 hy
    have hh' := (P.mem_newLayer).1 hx
    apply (P.mem_newLayer).2
    dsimp; omega
  have he : ∑ y∈B,P.upFlow q n x y = ∑ y∈P.newLayer (n+1),P.upFlow q n x y := by
    apply sum_subset hs
    intro y hy hyn
    unfold upFlow
    split
    next h =>
      exfalso; apply hyn
      apply mem_image.mpr
      refine ⟨y.1, (P.mem_layer _ _).2 ?_, Prod.ext rfl h⟩
      have hh := (P.mem_newLayer).1 hy
      have hh' := (P.mem_newLayer).1 hx
      omega
    · rfl
  rw [←he]
  unfold B
  rw [sum_image]
  · simp only [upFlow, ite_true, ←mul_sum]
    rw [P.flow_row _ _ ((P.mem_layer _ _).2 rfl)]
    rfl
  · intro a ha b hb he'
    exact congrArg Prod.fst he'

theorem stay_col (q : ℝ) (n : ℕ) (y : α×ℕ) (hy : y∈P.newLayer (n+1)) :
    ∑ x∈P.newLayer n,P.stayFlow q n x y =
      if y.2=0 then 0 else
        stay (P.rescale q) n (P.rank y.1)*(P.weight y.1/P.mass (P.rank y.1)) := by
  by_cases hj : y.2=0
  · rw [ite_eq_left hj]
    apply sum_eq_zero
    intro x hx
    unfold stayFlow
    split
    next he =>
      have hh := (P.mem_newLayer).1 hx
      have hh' := (P.mem_newLayer).1 hy
      rw [he] at hh
      omega
    · rfl
  · rw [ite_eq_right hj]
    let x : α×ℕ := (y.1,y.2-1)
    have hx : x∈P.newLayer n := by
      apply (P.mem_newLayer).2
      have hh := (P.mem_newLayer).1 hy
      dsimp [x]; omega
    rw [sum_eq_single x]
    · simp [stayFlow,x]
    · intro b hb hne
      unfold stayFlow
      split
      next he =>
        exfalso; apply hne
        have hh := (P.mem_newLayer).1 hb
        have hh' := (P.mem_newLayer).1 hy
        rw [he] at hh
        exact Prod.ext he (by dsimp [x]; omega)
      · rfl
    · intro hh; exact (False.elim (hh hx))

theorem up_col (q : ℝ) (n : ℕ) (y : α×ℕ) (hy : y∈P.newLayer (n+1)) :
    ∑ x∈P.newLayer n,P.upFlow q n x y =
      if P.rank y.1=0 then 0 else
        up (P.rescale q) n (P.rank y.1-1)*(P.weight y.1/P.mass (P.rank y.1)) := by
  by_cases hi : P.rank y.1=0
  · rw [ite_eq_left hi]
    apply sum_eq_zero
    intro x hx
    unfold upFlow
    split
    next he =>
      have hh := (P.mem_newLayer).1 hx
      have hh' := (P.mem_newLayer).1 hy
      omega
    · rfl
  · rw [ite_eq_right hi]
    let B := (P.layer (P.rank y.1-1)).image (fun x => (x,y.2))
    have hs : B⊆P.newLayer n := by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have hh := (P.mem_layer _ _).1 hx
      have hh' := (P.mem_newLayer).1 hy
      apply (P.mem_newLayer).2
      dsimp; omega
    have he : ∑ x∈B,P.upFlow q n x y = ∑ x∈P.newLayer n,P.upFlow q n x y := by
      apply sum_subset hs
      intro x hx hxn
      unfold upFlow
      split
      next h =>
        exfalso; apply hxn
        apply mem_image.mpr
        refine ⟨x.1, (P.mem_layer _ _).2 ?_, Prod.ext rfl h.symm⟩
        have hh := (P.mem_newLayer).1 hx
        have hh' := (P.mem_newLayer).1 hy
        omega
      · rfl
    rw [←he]
    unfold B
    rw [sum_image]
    · have hsum : ∑ x∈P.layer (P.rank y.1-1),P.upFlow q n (x,y.2) y =
          ∑ x∈P.layer (P.rank y.1-1),up (P.rescale q) n (P.rank y.1-1)*P.flow (P.rank y.1-1) x y.1 := by
        apply sum_congr rfl
        intro x hx
        simp only [upFlow,ite_true]
        rw [(P.mem_layer _ _).1 hx]
      rw [hsum,←mul_sum,P.flow_col]
      · rw [show P.rank y.1-1+1=P.rank y.1 by omega]
        rfl
      · exact (P.mem_layer _ _).2 (by omega)
    · intro a ha b hb he'
      exact congrArg Prod.fst he'

theorem normalized_eq {q : ℝ} (hq : 0<q) (n : ℕ) (x : α×ℕ)
    (hx : x∈P.newLayer n) :
    P.rescale q (P.rank x.1)/pref (P.rescale q) n *
      (P.weight x.1/P.mass (P.rank x.1)) =
      P.newWeight q x/P.newMass q n := by
  have h := (P.mem_newLayer).1 hx
  rw [rescale,newWeight,newMass_eq P hq]
  have hpow : q^n=q^P.rank x.1*q^x.2 := by rw [←h,pow_add]
  rw [hpow]
  field_simp [show q^P.rank x.1≠0 by positivity,
    (pref_pos (P.rescale_pos hq) n).ne', (P.mass_positive _).ne',
    show q^x.2≠0 by positivity]

theorem newFlow_row {q : ℝ} (hq : 0<q) (n : ℕ) (x : α×ℕ) (hx : x∈P.newLayer n) :
    ∑ y∈P.newLayer (n+1),P.newFlow q n x y=P.newWeight q x/P.newMass q n := by
  simp only [newFlow,sum_add_distrib,P.stay_row q n x hx,P.up_row q n x hx]
  rw [←add_mul,stay_up,P.normalized_eq hq n x hx]

theorem newFlow_col {q : ℝ} (hq : 0<q) (n : ℕ) (y : α×ℕ) (hy : y∈P.newLayer (n+1)) :
    ∑ x∈P.newLayer n,P.newFlow q n x y=P.newWeight q y/P.newMass q (n+1) := by
  simp only [newFlow,sum_add_distrib,P.stay_col q n y hy,P.up_col q n y hy]
  rw [←P.normalized_eq hq (n+1) y hy]
  have hh := (P.mem_newLayer).1 hy
  by_cases h0 : P.rank y.1=0
  · have hj : y.2≠0 := by omega
    rw [ite_eq_right hj,ite_eq_left h0,add_zero,h0,stay_zero]
  · rw [ite_eq_right h0]
    by_cases hj : y.2=0
    · rw [ite_eq_left hj,zero_add]
      have he : P.rank y.1=n+1 := by omega
      rw [show P.rank y.1-1=n by omega,up_last (P.rescale_pos hq),he]
    · rw [ite_eq_right hj,←add_mul]
      have hs : P.rank y.1 = (P.rank y.1-1)+1 := by omega
      have he := stay_succ_up_prev (P.rescale q) n (P.rank y.1-1)
      rw [←hs] at he
      rw [he]

/-- Add one geometric-weight chain to a normal weighted rank space. -/
def adjoin (q : ℝ) (hq : 0<q) : Normal (α×ℕ) where
  rank x := P.rank x.1+x.2
  weight := P.newWeight q
  layer := P.newLayer
  mem_layer _x _n := P.mem_newLayer
  weight_pos _x := mul_pos (P.weight_pos _) (pow_pos hq _)
  mass_pos := P.newMass_pos hq
  mass_lc := P.newMass_lc hq
  flow := P.newFlow q
  flow_nonneg := P.newFlow_nonneg hq
  flow_support := P.newFlow_support
  flow_row := P.newFlow_row hq
  flow_col := P.newFlow_col hq

end Normal
end
end Kucheriaviy.WeightedSperner
