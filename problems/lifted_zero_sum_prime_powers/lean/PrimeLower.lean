module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeLiftDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open scoped BigOperators
namespace PrimeLift

theorem bad_restrict {p m n r : Nat} {A : Fin n → Fin r → ℤ}
    (h : Bad (p:=p) A) (emb : Fin m ↪ Fin n) : Bad (p:=p) (fun i => A (emb i)) := by
  refine ⟨fun i => h.1 (emb i),?_⟩
  intro I hI j
  have hh : (∑ i ∈ I.map emb, res (p:=p) A i) = 0 := by
    rw [Finset.sum_map]
    exact hI
  have hd := h.2 _ hh j
  rw [Finset.sum_map] at hd
  exact hd

theorem lower_witness (p r : Nat) (hp : 1<p) :
    ∃ A : Fin (2*(p-1)*r) → Fin r → ℤ, Bad (p:=p) A := by
  classical
  have : NeZero p := ⟨by omega⟩
  have : Fact (1<p) := ⟨hp⟩
  have hp2 : 2≤p := by omega
  let e : Fin (2*(p-1)*r) ≃ Fin r × Fin (2*(p-1)) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let A : Fin (2*(p-1)*r) → Fin r → ℤ := fun i j =>
    if (e i).1 = j then if (e i).2.val<p-1 then 1 else -1 else 0
  refine ⟨A,?_⟩
  constructor
  · intro i hi
    have hh := congrFun hi (e i).1
    by_cases h : (e i).2.val<p-1
    · simp [res,A,h] at hh
    · simp [res,A,h] at hh
  · intro I hI j
    let P := I.filter (fun i => (e i).1=j ∧ (e i).2.val<p-1)
    let Q := I.filter (fun i => (e i).1=j ∧ p-1≤(e i).2.val)
    have hPc : P.card≤p-1 := by
      let f : {i : Fin (2*(p-1)*r) // i∈P} → Fin (p-1) := fun i =>
        ⟨(e i.val).2.val,(Finset.mem_filter.mp i.property).2.2⟩
      have hf : Function.Injective f := by
        intro x y he
        have hx := (Finset.mem_filter.mp x.property).2.1
        have hy := (Finset.mem_filter.mp y.property).2.1
        apply Subtype.ext
        apply e.injective
        apply Prod.ext (hx.trans hy.symm)
        have hv := congrArg (fun z : Fin (p-1) => z.val) he
        exact Fin.ext hv
      simpa using Fintype.card_le_of_injective f hf
    have hQc : Q.card≤p-1 := by
      let f : {i : Fin (2*(p-1)*r) // i∈Q} → Fin (p-1) := fun i =>
        ⟨(e i.val).2.val-(p-1),by have h := (e i.val).2.isLt; omega⟩
      have hf : Function.Injective f := by
        intro x y he
        have hx := (Finset.mem_filter.mp x.property).2
        have hy := (Finset.mem_filter.mp y.property).2
        apply Subtype.ext
        apply e.injective
        apply Prod.ext (hx.1.trans hy.1.symm)
        apply Fin.ext
        have hh := congrArg (fun z : Fin (p-1) => z.val) he
        change (e x.val).2.val-(p-1) = (e y.val).2.val-(p-1) at hh
        omega
      simpa using Fintype.card_le_of_injective f hf
    have he (i : Fin (2*(p-1)*r)) :
      A i j = (if (e i).1=j ∧ (e i).2.val<p-1 then (1:ℤ) else 0) -
        (if (e i).1=j ∧ p-1≤(e i).2.val then (1:ℤ) else 0) := by
      by_cases h : (e i).1=j
      · by_cases h' : (e i).2.val<p-1
        · simp [A,h,h',show ¬ p-1≤(e i).2.val by omega]
        · simp [A,h,h',show p-1≤(e i).2.val by omega]
      · simp [A,h]
    have hsum : (∑ i ∈ I,A i j) = (P.card : ℤ) - Q.card := by
      simp only [he,Finset.sum_sub_distrib]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      simp [P,Q]
    have hh : ((∑ i ∈ I,A i j : ℤ) : ZMod p) = 0 := by
      have hh := congrFun hI j
      simpa [res,Finset.sum_apply] using hh
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hh
    rw [hsum] at hd ⊢
    obtain ⟨k,hk⟩ := hd
    have hP' : (P.card:ℤ)<p := by omega
    have hQ' : (Q.card:ℤ)<p := by omega
    have hp' : (0:ℤ)<p := by omega
    have hk0 : k=0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hneg|hpos
      · have hk' : (p:ℤ)*k ≤ -p := by nlinarith
        omega
      · have hk' : (p:ℤ)*k ≥ p := by nlinarith
        omega
    simp [hk,hk0]

theorem exists_bad_below (p r m : Nat) (hp : 1<p) (hm : m≤2*(p-1)*r) :
    ∃ A : Fin m → Fin r → ℤ, Bad (p:=p) A := by
  obtain ⟨A,hA⟩ := lower_witness p r hp
  let emb : Fin m ↪ Fin (2*(p-1)*r) :=
    ⟨fun i => ⟨i.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (fun z : Fin (2*(p-1)*r) => z.val) h)⟩
  exact ⟨fun i => A (emb i),bad_restrict hA emb⟩

end PrimeLift
