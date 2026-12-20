module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic

/-! A factorial lower bound from reversed orders on common neighbors. -/

@[expose] public section


open Finset
open scoped BigOperators Nat

namespace EdgeOrderedDiamond

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev VertexOrder (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- The vertex order agrees with the prescribed incident-edge order on the selected neighbors. -/
def Agrees (S : Finset V) (l : V → ℚ) (p : VertexOrder V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, l x < l y → p x < p y

/-- At least the factorial fraction of all orders have any one prescribed restriction.
We prove the integer inequality by sorting and extending a permutation by the identity. -/
theorem order_count (S : Finset V) (l : V → ℚ) (hl : (S : Set V).InjOn l) :
    ∀ [DecidablePred (Agrees S l)],
    Fintype.card (VertexOrder V) ≤
      S.card ! * ((univ : Finset (VertexOrder V)).filter (Agrees S l)).card := by
  intro
  classical
  let extend (σ : Equiv.Perm S) : Equiv.Perm V :=
    σ.subtypeCongr (Equiv.refl {v : V // v ∉ S})
  let FS : Finset (VertexOrder V) := univ.filter (Agrees S l)
  let f : FS × Equiv.Perm S → VertexOrder V :=
    fun z => (extend z.2).trans z.1.val
  have hf : Function.Surjective f := by
    intro p
    let lorder : LinearOrder S :=
      LinearOrder.lift' (fun x : S => l x.val) (fun x y h =>
        Subtype.ext (hl x.property y.property h))
    let porder : LinearOrder S :=
      LinearOrder.lift' (fun x : S => p x.val) (fun x y h =>
        Subtype.ext (p.injective h))
    let e := @Fintype.orderIsoFinOfCardEq S lorder _ (Fintype.card S) rfl
    let g := @Fintype.orderIsoFinOfCardEq S porder _ (Fintype.card S) rfl
    let E := e.toEquiv
    let P := g.toEquiv
    let σ : Equiv.Perm S := E.symm.trans P
    let q := (extend σ).trans p
    have hq : Agrees S l q := by
      intro x hx y hy hxy
      let x' : S := ⟨x, hx⟩
      let y' : S := ⟨y, hy⟩
      have hfin : E.symm x' < E.symm y' := by
        let _ : LinearOrder S := lorder
        change e.symm x' < e.symm y'
        exact e.symm.strictMono hxy
      let _ : LinearOrder S := porder
      have hg := g.strictMono hfin
      change p (P (E.symm x')).val < p (P (E.symm y')).val at hg
      change p (extend σ x) < p (extend σ y)
      have hex : extend σ x = (σ x').val :=
        Equiv.Perm.subtypeCongr.left_apply σ (Equiv.refl {v : V // v ∉ S}) hx
      have hey : extend σ y = (σ y').val :=
        Equiv.Perm.subtypeCongr.left_apply σ (Equiv.refl {v : V // v ∉ S}) hy
      rw [hex, hey]
      exact hg
    refine ⟨(⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩⟩, σ.symm), ?_⟩
    change (extend σ.symm).trans ((extend σ).trans p) = p
    rw [← Equiv.trans_assoc]
    have he : (extend σ.symm).trans (extend σ) = Equiv.refl V := by
      simp only [extend, Equiv.Perm.subtypeCongr.trans, Equiv.symm_trans_self,
        Equiv.refl_trans, Equiv.Perm.subtypeCongr.refl]
    rw [he, Equiv.refl_trans]
  have hc := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe] at hc
  simpa only [FS, mul_comm] using hc

/-- Integer double counting of agreements, after bounding the number for each order. -/
theorem count_light_vertices (X : Finset V) (S : V → Finset V) (l : V → V → ℚ)
    (b D : ℕ) (hs : ∀ v ∈ X, (S v).card ≤ b)
    (hi : ∀ v ∈ X, ((S v : Finset V) : Set V).InjOn (l v)) :
    ∀ [DecidableRel (fun v (p : VertexOrder V) => Agrees (S v) (l v) p)],
      (∀ p : VertexOrder V, (X.filter (fun v => Agrees (S v) (l v) p)).card ≤ D) →
      X.card ≤ D * b ! := by
  intro _ hcap
  classical
  let O : Finset (VertexOrder V) := univ
  let good (v : V) (p : VertexOrder V) := Agrees (S v) (l v) p
  have hcard : ∀ v ∈ X, O.card ≤ b ! * (O.filter (good v)).card := by
    intro v hv
    have h := order_count (S v) (l v) (hi v hv)
    simp only [O, card_univ]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.factorial_le (hs v hv)))
  have hswitch : (∑ v ∈ X, (O.filter (good v)).card) =
      ∑ p ∈ O, (X.filter (fun v => good v p)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hle : X.card * O.card ≤ b ! * (O.card * D) := calc
    X.card * O.card = ∑ _v ∈ X, O.card := by simp
    _ ≤ ∑ v ∈ X, b ! * (O.filter (good v)).card := Finset.sum_le_sum hcard
    _ = b ! * (∑ v ∈ X, (O.filter (good v)).card) := by rw [Finset.mul_sum]
    _ = b ! * (∑ p ∈ O, (X.filter (fun v => good v p)).card) := by rw [hswitch]
    _ ≤ b ! * (∑ _p ∈ O, D) := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => hcap p)
    _ = _ := by simp
  have hp : 0 < O.card := by
    exact Finset.card_pos.mpr ⟨Fintype.equivFin V, mem_univ _⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  convert hle using 1
  ring

/-- The arithmetic needed to discard the small high-neighbor degrees. -/
theorem factorial_cut {k : ℕ} (hk : 16 ≤ k) :
    (k ^ 4 + 1) * (k - 8)! * k ≤ (k - 1)! := by
  have hp : 128 * k ^ 5 * 2 ≤ k ^ 7 := by
    have hsq : 256 ≤ k ^ 2 := by
      calc 256 = 16 ^ 2 := by decide
      _ ≤ _ := Nat.pow_le_pow_left hk _
    calc
      128 * k ^ 5 * 2 = 256 * k ^ 5 := by ring
      _ ≤ k ^ 2 * k ^ 5 := Nat.mul_le_mul_right _ hsq
      _ = k ^ 7 := by ring
  have hsmall : (k ^ 4 + 1) * k ≤ 2 * k ^ 5 := by
    have hpow : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
    rw [show 2 * k ^ 5 = (k ^ 4 + k ^ 4) * k by ring]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hpow _)
  have hkp : k ^ 7 ≤ 128 * (k - 8 + 1)^7 := by
    calc
      k ^ 7 ≤ (2 * (k - 8 + 1)) ^ 7 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have hmiddle : (k ^ 4 + 1) * k ≤ (k - 8 + 1)^7 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    calc
      128 * ((k ^ 4 + 1) * k) ≤ 128 * (2 * k ^ 5) := Nat.mul_le_mul_left _ hsmall
      _ = 128 * k ^ 5 * 2 := by ring
      _ ≤ k ^ 7 := hp
      _ ≤ 128 * (k - 8 + 1)^7 := hkp
  rw [show (k ^ 4 + 1) * (k - 8)! * k = (k - 8)! * ((k ^ 4 + 1) * k) by ring]
  exact (Nat.mul_le_mul_left _ hmiddle).trans
    (by simpa only [show k - 8 + 7 = k - 1 by omega] using
      (@Nat.factorial_mul_pow_le_factorial (k - 8) 7))

end EdgeOrderedDiamond



namespace EdgeOrderedDiamond

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every missing edge has two common neighbors ranked oppositely by its endpoints. -/
def Reversal (l : V → V → ℚ) : Prop :=
  ∀ u v, u ≠ v → ¬G.Adj u v → ∃ x y,
    G.Adj u x ∧ G.Adj v x ∧ G.Adj u y ∧ G.Adj v y ∧
    l u x < l u y ∧ l v y < l v x

/-- Potential conflicts, witnessed by an existing edge or by a common neighbor in U. -/
def exceptional (U : Finset V) (v : V) : Finset V :=
  G.neighborFinset v ∪
    (U ∩ G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v)

theorem sum_exceptional (U : Finset V) (K : ℕ) (hK : 1 ≤ K)
    (hd : ∀ x ∈ U, G.degree x ≤ K) :
    ∑ v, (exceptional G U v).card ≤ K * (∑ v, G.degree v) := by
  classical
  have oneBound (v : V) :
      (exceptional G U v).card ≤ G.degree v +
        ∑ x ∈ U ∩ G.neighborFinset v, (G.degree x - 1) := by
    refine (card_union_le _ _).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    apply Nat.add_le_add_left
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro x hx
    have ha : G.Adj v x := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).2
    have hv : v ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr ha.symm
    rw [card_erase_of_mem hv, G.card_neighborFinset_eq_degree]
  have swap :
      (∑ v, ∑ x ∈ U ∩ G.neighborFinset v, (G.degree x - 1)) =
      ∑ x ∈ U, G.degree x * (G.degree x - 1) := by
    calc
      _ = ∑ v, ∑ x ∈ U, if G.Adj v x then G.degree x - 1 else 0 := by
        apply sum_congr rfl
        intro v hv
        rw [← sum_filter]
        congr 1
        ext x
        simp [G.mem_neighborFinset]
      _ = ∑ x ∈ U, ∑ v, if G.Adj v x then G.degree x - 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        rw [← sum_filter]
        have hf : (univ.filter fun v => G.Adj v x) = G.neighborFinset x := by
          ext v
          simp only [mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        rw [hf]
        simp [G.card_neighborFinset_eq_degree]
  have loc : ∑ x ∈ U, G.degree x * (G.degree x - 1) ≤
      (K - 1) * (∑ v, G.degree v) := by
    calc
      _ ≤ ∑ x ∈ U, (K - 1) * G.degree x := by
        apply sum_le_sum
        intro x hx
        rw [mul_comm (G.degree x) (G.degree x - 1)]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hd x hx) _)
      _ = (K-1) * (∑ x ∈ U, G.degree x) := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
  calc
    _ ≤ ∑ v, (G.degree v + ∑ x ∈ U ∩ G.neighborFinset v, (G.degree x - 1)) :=
      sum_le_sum fun v _ => oneBound v
    _ = (∑ v, G.degree v) + ∑ x ∈ U, G.degree x * (G.degree x - 1) := by
      rw [sum_add_distrib, swap]
    _ ≤ (∑ v, G.degree v) + (K - 1) * (∑ v, G.degree v) :=
      Nat.add_le_add_left loc _
    _ = (1 + (K - 1)) * (∑ v, G.degree v) := by simp [Nat.add_mul]
    _ = _ := by rw [show 1 + (K - 1) = K by omega]

/-- Edges running between disjoint vertex sets are counted once. -/
theorem sum_disjoint_cross (Y H : Finset V) (hdisj : Disjoint Y H) :
    ∑ v ∈ Y, (G.neighborFinset v ∩ H).card ≤ G.edgeFinset.card := by
  classical
  let I := Y.sigma fun v => G.neighborFinset v ∩ H
  have hs : I.card = ∑ v ∈ Y, (G.neighborFinset v ∩ H).card := card_sigma _ _
  rw [← hs]
  apply Finset.card_le_card_of_injOn (fun p : Sigma fun _ : V => V => s(p.1,p.2))
  · intro p hp
    have ha := (mem_inter.mp (mem_sigma.mp hp).2).1
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp ha)
  · rintro ⟨v,x⟩ hp ⟨w,y⟩ hq he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨h1,h2⟩
    · rfl
    · have hv : v ∈ Y := (mem_sigma.mp hp).1
      have hy : y ∈ H := (mem_inter.mp (mem_sigma.mp hq).2).2
      have h1' : v = y := h1
      rw [← h1'] at hy
      exact False.elim (Finset.disjoint_left.mp hdisj hv hy)

/-- Finite lower bound valid for the whole reversed-common-neighbor class. -/
theorem reversed_neighbor_lower (l : V → V → ℚ)
    (hinj : ∀ v, (G.neighborSet v).InjOn (l v)) (hrev : Reversal G l)
    (k : ℕ) (hk : 16 ≤ k) (hn : (k-1)! < Fintype.card V) :
    Fintype.card V * (k - 12) ≤ G.edgeFinset.card := by
  classical
  let n := Fintype.card V
  let m := G.edgeFinset.card
  change n * (k - 12) ≤ m
  by_cases hm : m < n * k
  swap
  · exact (Nat.mul_le_mul_left n (Nat.sub_le ..)).trans (by omega)
  let H : Finset V := univ.filter fun v => k^2 < G.degree v
  let U : Finset V := univ \ H
  let B := exceptional G U
  let R : Finset V := U.filter fun v => k^4 < (B v).card
  let S (v : V) := G.neighborFinset v ∩ H
  let X : Finset V := (U \ R).filter fun v => (S v).card ≤ k - 8
  let Y : Finset V := (U \ R) \ X
  have hHd : k * H.card ≤ 2*n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
    calc
      k*(k*H.card) = H.card*k^2 := by ring
      _ = ∑ _v ∈ H, k^2 := by simp
      _ ≤ ∑ v ∈ H, G.degree v := by
        apply sum_le_sum
        intro v hv
        exact (mem_filter.mp hv).2.le
      _ ≤ ∑ v, G.degree v := sum_le_sum_of_subset (subset_univ _)
      _ = 2*m := G.sum_degrees_eq_twice_card_edges
      _ ≤ k*(2*n) := by
        rw [show k*(2*n) = 2*(n*k) by ring]
        exact Nat.mul_le_mul_left _ hm.le
  have hBd : ∑ v, (B v).card ≤ k^2 * (2*m) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply sum_exceptional G U (k^2) (Nat.one_le_pow _ _ (by omega))
    intro v hv
    exact le_of_not_gt fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hRd : k * R.card ≤ 2*n := by
    have hpos : 0 < k^3 := pow_pos (by omega : 0 < k) _
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      k^3*(k*R.card) = R.card*k^4 := by ring
      _ = ∑ _v ∈ R, k^4 := by simp
      _ ≤ ∑ v ∈ R, (B v).card := by
        apply sum_le_sum
        intro v hv
        exact (mem_filter.mp hv).2.le
      _ ≤ ∑ v, (B v).card := sum_le_sum_of_subset (subset_univ _)
      _ ≤ k^2 * (2*m) := hBd
      _ ≤ k^3*(2*n) := by
        rw [show k^3*(2*n) = k^2*(2*(n*k)) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm.le)
  have hcap (p : VertexOrder V) :
      (X.filter (fun v => Agrees (S v) (l v) p)).card ≤ k ^ 4 + 1 := by
    let C := X.filter (fun v => Agrees (S v) (l v) p)
    change C.card ≤ _
    by_cases hC : C.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hC]
    obtain ⟨v,hv⟩ := hC
    have hvx : v ∈ X := (mem_filter.mp hv).1
    have hvr : v ∉ R := (mem_sdiff.mp (mem_filter.mp hvx).1).2
    have hvu : v ∈ U := (mem_sdiff.mp (mem_filter.mp hvx).1).1
    have hvB : (B v).card ≤ k^4 :=
      le_of_not_gt fun h => hvr (mem_filter.mpr ⟨hvu,h⟩)
    have hsub : C.erase v ⊆ B v := by
      intro w hw
      obtain ⟨hwv, hwc⟩ := mem_erase.mp hw
      by_contra hb
      have hnA : ¬G.Adj v w := fun ha => hb (mem_union_left _ ((G.mem_neighborFinset _ _).mpr ha))
      obtain ⟨x,y,hvx,hwx,hvy,hwy,hlt,hgt⟩ := hrev v w hwv.symm hnA
      have wit (a : V) (hva : G.Adj v a) (hwa : G.Adj w a) : a ∈ H := by
        by_contra ha
        have hau : a ∈ U := mem_sdiff.mpr ⟨mem_univ _,ha⟩
        apply hb
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨a,mem_inter.mpr ⟨hau,(G.mem_neighborFinset _ _).mpr hva⟩,
            mem_erase.mpr ⟨hwv,(G.mem_neighborFinset _ _).mpr hwa.symm⟩⟩)
      have hxH := wit x hvx hwx
      have hyH := wit y hvy hwy
      have hxy := (mem_filter.mp hv).2 x (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvx,hxH⟩)
        y (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvy,hyH⟩) hlt
      have hyx := (mem_filter.mp hwc).2 y (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwy,hyH⟩)
        x (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwx,hxH⟩) hgt
      exact (lt_asymm hxy) hyx
    have hcB := (card_le_card hsub).trans hvB
    rw [card_erase_of_mem hv] at hcB
    omega
  have hXd : k * X.card ≤ n := by
    have hx := count_light_vertices X S l (k-8) (k^4+1)
      (fun v hv => (mem_filter.mp hv).2)
      (fun v _ _ hx _ hy he => hinj v ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) he) hcap
    exact (by
      calc
        k*X.card ≤ k*((k^4+1)*(k-8)!) := Nat.mul_le_mul_left _ hx
        _ = (k^4+1)*(k-8)!*k := by ring
        _ ≤ (k-1)! := factorial_cut hk
        _ ≤ n := hn.le)
  have hHsplit : U.card + H.card = n := by
    rw [card_sdiff_add_card_eq_card (subset_univ H), card_univ]
  have hRsplit : (U \ R).card + R.card = U.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hXsplit : Y.card + X.card = (U \ R).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hYscaled : (k-5)*n ≤ k*Y.card := by
    have he : k*Y.card + k*X.card + k*R.card + k*H.card = k*n := by
      rw [← mul_add, hXsplit, ← mul_add, hRsplit, ← mul_add, hHsplit]
    rw [Nat.sub_mul]
    omega
  have hcost : Y.card*(k-7) ≤ m := by
    have hyH : Disjoint Y H :=
      Finset.disjoint_left.mpr fun _ hy hh =>
        (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).2 hh
    calc
      Y.card*(k-7) = ∑ _v ∈ Y, (k-7) := by simp
      _ ≤ ∑ v ∈ Y, (S v).card := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hvr, hvx⟩ := mem_sdiff.mp hv
        have hh : ¬(S v).card ≤ k - 8 := fun hle =>
          hvx (mem_filter.mpr ⟨hvr,hle⟩)
        omega
      _ ≤ m := sum_disjoint_cross G Y H hyH
  have hfactor : k*(k-12) ≤ (k-7)*(k-5) := by
    zify [show 12 ≤ k by omega, show 7 ≤ k by omega, show 5 ≤ k by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
  calc
    k*(n*(k-12)) = (k*(k-12))*n := by ring
    _ ≤ ((k-7)*(k-5))*n := Nat.mul_le_mul_right _ hfactor
    _ = (k-7)*((k-5)*n) := by ring
    _ ≤ (k-7)*(k*Y.card) := Nat.mul_le_mul_left _ hYscaled
    _ = k*(Y.card*(k-7)) := by ring
    _ ≤ k*m := Nat.mul_le_mul_left _ hcost

end EdgeOrderedDiamond

