module

public import problems.balanced_beta_designs.lean.Inclusion
public import problems.balanced_beta_designs.lean.QuotientBound

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators Classical
open Matrix Polynomial
noncomputable section

def G (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) (j : Fin (R+1)) : Fn α :=
  if j.val<R then F U k C j.val else Outer U k C R

def Layer (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) (X : Finset α) (i : Fin (R+1)) : Prop :=
  ∀ j, G U k C R j X = if j=i then 1 else 0

theorem layer_of_inner {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    {X : Finset α} (hx : X∈verts U k) {j : ℕ} (hj : j<R) (hit : 0<countShell C j X) :
    Layer U k C R X ⟨j,by omega⟩ := by
  have hci : countInner C R X=1 := by
    have hb := shell_le_inner (C:=C) hj X
    have h1 := at_most_one_inner h hx
    omega
  intro l
  by_cases hl : l.val<R
  · simp [G,hl,F,hx,inner_eq_one_signature h hx hj hit l.val hl,Fin.ext_iff]
  · have hne : l.val≠j := by omega
    simp [G,hl,Outer_apply hx,hci,Fin.ext_iff,hne]

theorem layer_of_outer {U : Finset α} {k R : ℕ} {C : Family α} {X : Finset α}
    (hx : X∈verts U k) (hc : countInner C R X=0) : Layer U k C R X ⟨R,by omega⟩ := by
  intro l
  by_cases hl : l.val<R
  · simp [G,hl,F,hx,inner_eq_zero_iff.mp hc l.val hl,Fin.ext_iff,show l.val≠R by omega]
  · have hEq : l.val=R := by omega
    simp [G,Outer_apply hx,hc,Fin.ext_iff,hEq]

theorem layer_exists {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    {X : Finset α} (hx : X∈verts U k) : ∃ i, Layer U k C R X i := by
  by_cases hc : countInner C R X=0
  · exact ⟨_,layer_of_outer hx hc⟩
  · obtain ⟨B,hB⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    let j := dist X B
    have hj : j<R := (Finset.mem_filter.mp hB).2
    exact ⟨_,layer_of_inner h hx hj (Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1,rfl⟩⟩)⟩

theorem layer_nonempty {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hk : R≤k) (hC : C.Nonempty) (i : Fin (R+1)) : ∃ X∈verts U k, Layer U k C R X i := by
  obtain ⟨B,hB⟩ := hC
  obtain ⟨X,hX⟩ := shell_nonempty h.1 (h.2.1 hB) (show i.val≤k by omega)
  obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hX
  have hd' := (dist_symm ((mem_verts.mp hx).2.trans (mem_verts.mp (h.2.1 hB)).2.symm)).trans hd
  refine ⟨X,hx,?_⟩
  by_cases hi : i.val<R
  · have hh : 0<countShell C i.val X := Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,hd'⟩⟩
    exact layer_of_inner h hx hi hh
  · have he : i=⟨R,by omega⟩ := Fin.ext (by change i.val=R; omega)
    rw [he]
    apply layer_of_outer hx
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro D hD
    obtain ⟨hDC,hXD⟩ := Finset.mem_filter.mp hD
    have hne : B≠D := by rintro rfl; omega
    have hb := h.2.2.1 B hB D hDC hne
    have H := dist_triangle B X D
    omega

theorem F_layer_lt {U : Finset α} {k R : ℕ} {C : Family α} {X : Finset α} {i : Fin (R+1)}
    (hL : Layer U k C R X i) {j : ℕ} (hj : j<R) :
    F U k C j X=if j=i.val then 1 else 0 := by
  simpa [G,hj,Fin.ext_iff] using hL ⟨j,by omega⟩

theorem F_layer_boundary {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) {X : Finset α} (_hx : X∈verts U k) {i : Fin (R+1)}
    (hL : Layer U k C R X i) : F U k C R X=if i.val=R then (k:ℚ)/R else 0 := by
  rw [F_boundary hR hk h]
  change ((k:ℚ)/R)*(Outer U k C R X)=_
  have he := hL ⟨R,by omega⟩
  have hO : Outer U k C R X=if R=i.val then 1 else 0 := by simpa [G,Fin.ext_iff] using he
  rw [hO]
  by_cases hh : i.val=R
  · simp [hh]
  · rw [ite_eq_right hh,ite_eq_right (Ne.symm hh),mul_zero]

theorem A_G_inner {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) {X : Finset α} (hx : X∈verts U k) {i j : Fin (R+1)}
    (hL : Layer U k C R X i) (hj : j.val<R) : A U k (G U k C R j) X=Q k R i j := by
  rw [G,ite_eq_left hj,A_F h.1 h.2.1]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,F_layer_lt hL hj]
  have hlast : (if j.val=0 then (0:Fn α) else ((k-(j.val-1):ℕ):ℚ)^2 • F U k C (j.val-1)) X =
      if j.val=0 then 0 else ((k-(j.val-1):ℕ):ℚ)^2*(if j.val-1=i.val then 1 else 0) := by
    by_cases h0 : j.val=0
    · rw [ite_eq_left h0,ite_eq_left h0]; rfl
    · rw [ite_eq_right h0,ite_eq_right h0]
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [F_layer_lt hL (by omega : j.val-1<R)]
  rw [hlast]
  have hrc : (R:ℚ)≠0 := by exact_mod_cast hR.ne'
  have h1 : j.val≤k := by omega
  have h2 : j.val-1≤k := by omega
  simp only [Nat.cast_sub h1,Nat.cast_sub h2]
  by_cases he : j.val+1=R
  · rw [he,F_layer_boundary h hR hk hx hL]
    simp only [Q]
    split_ifs <;> (try omega) <;>
      (try rw [show i.val=j.val by omega]) <;>
      (try rw [show j.val-1=i.val by omega]) <;> field_simp <;> ring
  · have hl : j.val+1<R := by omega
    rw [F_layer_lt hL hl]
    simp only [Q]
    split_ifs <;> (try omega) <;> push_cast <;> (try rw [show i.val=j.val+1 by omega]) <;>
      (try rw [show i.val=j.val by omega]) <;>
      (try rw [show j.val-1=i.val by omega]) <;> push_cast <;> ring

theorem G_sum (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) : ∑ i : Fin (R+1), G U k C R i=one U k := by
  rw [Fin.sum_univ_castSucc]
  simp only [G,Fin.val_castSucc,Fin.is_lt,ite_true,Fin.val_last,lt_self_iff_false,ite_false]
  rw [Fin.sum_univ_eq_sum_range]
  simp [Outer]

theorem A_G_all {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) {X : Finset α} (hx : X∈verts U k) {i j : Fin (R+1)}
    (hL : Layer U k C R X i) : A U k (G U k C R j) X=Q k R i j := by
  by_cases hj : j.val<R
  · exact A_G_inner h hR hk hx hL hj
  · have hEq : j=Fin.last R := Fin.ext (by change j.val=R; omega)
    subst j
    have H := congrFun (congrArg (A U k) (G_sum U k C R)) X
    rw [map_sum,A_one h.1] at H
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one,hx,ite_true,mul_one] at H
    rw [Fin.sum_univ_castSucc] at H
    have HE : (∑ l : Fin R, A U k (G U k C R l.castSucc) X) = ∑ l : Fin R, Q k R i l.castSucc := by
      exact Finset.sum_congr rfl (fun l _=>A_G_inner h hR hk hx hL l.is_lt)
    rw [HE] at H
    have Hq : (∑ l : Fin (R+1), Q k R i l) = (k:ℚ)^2 := by
      have hr := qb_mulVec_row (k:=k) (R:=R) (fun _=> (1:ℚ)) i
      simp only [Matrix.mulVec,dotProduct,mul_one] at hr
      exact hr.trans (qb_row_sum hk hR i)
    rw [Fin.sum_univ_castSucc] at Hq
    linarith

def liftLayer (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) : (Fin (R+1)→ℚ)→ₗ[ℚ] Fn α where
  toFun f := ∑ j : Fin (R+1), f j • G U k C R j
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c f := by simp [smul_smul,Finset.smul_sum]

theorem liftLayer_apply {U : Finset α} {k R : ℕ} {C : Family α} {X : Finset α} {i : Fin (R+1)}
    (hL : Layer U k C R X i) (v : Fin (R+1)→ℚ) : liftLayer U k C R v X=v i := by
  change (∑ j : Fin (R+1), v j • G U k C R j) X=_
  change ∀ j, G U k C R j X = if j=i then 1 else 0 at hL
  simp [Finset.sum_apply,Pi.smul_apply,hL,mul_ite]

theorem liftLayer_unsupported (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) (f : Fin (R+1)→ℚ)
    (X : Finset α) (hx : X∉verts U k) : liftLayer U k C R f X=0 := by
  change (∑ j : Fin (R+1), f j • G U k C R j) X=0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val<R <;> simp [G,hj,F,hx,Outer,one,Finset.sum_apply]

theorem liftLayer_injective {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hk : R≤k) (hC : C.Nonempty) : Function.Injective (liftLayer U k C R) := by
  intro v w he
  funext i
  obtain ⟨X,hX,hL⟩ := layer_nonempty h hk hC i
  simpa [liftLayer_apply hL] using congrFun he X

theorem intertwine_Q {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) (v : Fin (R+1)→ℚ) :
    A U k (liftLayer U k C R v) = liftLayer U k C R (Q k R *ᵥ v) := by
  ext X
  by_cases hx : X∈verts U k
  · obtain ⟨i,hL⟩ := layer_exists h hx
    rw [liftLayer_apply hL]
    change A U k (∑ j : Fin (R+1), v j • G U k C R j) X = _
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _=>by rw [A_G_all h hR hk hx hL])]
    simp [Matrix.mulVec,dotProduct,mul_comm]
  · rw [A_apply,ite_eq_right hx,liftLayer_unsupported _ _ _ _ _ _ hx]

theorem liftLayer_const (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) (D : ℚ) :
    liftLayer U k C R (fun _=>D)=D • one U k := by
  change ∑ j : Fin (R+1), D • G U k C R j = _
  rw [←Finset.smul_sum,G_sum]

theorem liftLayer_e0 (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) (hR : 0<R) :
    liftLayer U k C R (Pi.single 0 1)=F U k C 0 := by
  change ∑ j : Fin (R+1), (Pi.single (0:Fin (R+1)) (1:ℚ) : Fin (R+1)→ℚ) j • G U k C R j = _
  rw [Finset.sum_eq_single 0]
  · simp [G,hR]
  · intro j _ hn; simp [Pi.single_eq_of_ne hn]
  · simp


theorem intertwine_pow {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) (n : ℕ) (v : Fin (R+1)→ℚ) :
    ((A U k)^n) (liftLayer U k C R v) = liftLayer U k C R ((Q k R)^n *ᵥ v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,intertwine_Q h hR hk,pow_succ',Matrix.mulVec_mulVec]

theorem intertwine_polynomial {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) (p : ℚ[X]) (v : Fin (R+1)→ℚ) :
    aeval (A U k) p (liftLayer U k C R v) = liftLayer U k C R (aeval (Q k R) p *ᵥ v) := by
  rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,Matrix.sum_mulVec,map_sum]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Matrix.smul_mulVec,map_smul,intertwine_pow h hR hk]

theorem quotient_spectrum_annihilator {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hR : 0<R) (hk : R≤k) (hC : C.Nonempty) :
    aeval (Q k R) (spectrumPoly k)=0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply liftLayer_injective h hk hC
  rw [←intertwine_polynomial h hR hk,spectrum_annihilate_supported h.1]
  · simp
  · intro X hx; exact liftLayer_unsupported _ _ _ _ _ X hx

theorem projector_realized {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hR : 0<R) (hk : R≤k) {p : ℚ[X]} {D : ℚ}
    (hp : aeval (Q k R) p *ᵥ Pi.single 0 1 = fun _=>D) :
    aeval (A U k) p (F U k C 0)=D • one U k := by
  rw [←liftLayer_e0 U k C R hR,intertwine_polynomial h hR hk,hp,liftLayer_const]

end
end BalancedBeta
