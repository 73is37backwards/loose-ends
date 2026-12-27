module

public import problems.balanced_beta_designs.lean.Deletion
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators
abbrev Fn (α : Type*) := Finset α → ℚ

def one (U : Finset α) (k : ℕ) : Fn α := fun X=>if X∈verts U k then 1 else 0

def F (U : Finset α) (k : ℕ) (C : Family α) (j : ℕ) : Fn α :=
  fun X=>if X∈verts U k then countShell C j X else 0

def A (U : Finset α) (k : ℕ) : Fn α →ₗ[ℚ] Fn α where
  toFun f X := if X∈verts U k then ∑ Y∈shell U k X 1, f Y else 0
  map_add' f g := by
    ext X
    by_cases h : X∈verts U k <;> simp [h,Finset.sum_add_distrib]
  map_smul' c f := by
    ext X
    by_cases h : X∈verts U k <;> simp [h,Finset.mul_sum]

theorem A_apply {U : Finset α} {k} (f : Fn α) (X : Finset α) :
    A U k f X = if X∈verts U k then ∑ Y∈shell U k X 1, f Y else 0 := rfl

theorem A_one {U : Finset α} {k} (hU : U.card=2*k) :
    A U k (one U k) = (k:ℚ)^2 • one U k := by
  ext X
  rw [A_apply]
  by_cases hx : X∈verts U k
  · simp only [hx,ite_true,Pi.smul_apply,smul_eq_mul,one,mul_one]
    calc
      _ = ∑ Y∈shell U k X 1, (1:ℚ) := Finset.sum_congr rfl (fun Y hY=>by simp [(Finset.mem_filter.mp hY).1])
      _ = _ := by simp [shell_one_card hU hx]
  · simp [hx,one]

theorem A_F {U : Finset α} {k} {C : Family α} (hU : U.card=2*k) (hC : C⊆verts U k) (j : ℕ) :
    A U k (F U k C j) = ((j+1:ℕ):ℚ)^2 • F U k C (j+1) +
      (2*(j:ℚ)*((k-j:ℕ):ℚ)) • F U k C j +
      (if j=0 then 0 else ((k-(j-1):ℕ):ℚ)^2 • F U k C (j-1)) := by
  classical
  ext X
  rw [A_apply]
  by_cases hx : X∈verts U k
  · simp only [hx,ite_true]
    calc
      _ = ∑ Y∈shell U k X 1, (countShell C j Y : ℚ) := by
        apply Finset.sum_congr rfl; intro Y hY
        simp [F,(Finset.mem_filter.mp hY).1]
      _ = ∑ B∈C, (((shell U k X 1).filter (fun Y=>dist Y B=j)).card : ℚ) := by
        simp only [countShell,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        rw [Finset.sum_comm]
      _ = ∑ B∈C, ((if dist X B=j+1 then ((j+1:ℕ):ℚ)^2 else 0) +
          (if dist X B=j then 2*(j:ℚ)*((k-j:ℕ):ℚ) else 0) +
          (if j=0 then 0 else if dist X B=j-1 then ((k-(j-1):ℕ):ℚ)^2 else 0)) := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [neighbour_count hU hx (hC hB)]
        simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_pow,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
        by_cases hj : j=0
        · subst j; by_cases h1 : dist X B=1 <;> by_cases h0 : dist X B=0 <;> simp [h1,h0]
        · have H : dist X B+1=j ↔ dist X B=j-1 := by omega
          simp only [H]
          by_cases h1 : dist X B=j+1 <;> by_cases h2 : dist X B=j <;>
            by_cases h3 : dist X B=j-1 <;> simp [hj,h1,h2,h3] <;> split_ifs <;> first | rfl | omega
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
          nsmul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,F,hx,ite_true,countShell]
        by_cases hj : j=0 <;> simp [hj,F,hx,countShell,mul_comm]
  · by_cases hj : j=0 <;> simp [hx,F,hj]

def Span (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) : Submodule ℚ (Fn α) :=
  Submodule.span ℚ ({one U k} ∪ {f | ∃ j<R, f=F U k C j})

theorem one_mem_span (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) :
    one U k∈Span U k C R := Submodule.subset_span (Or.inl rfl)

theorem F_mem_span {U : Finset α} {k : ℕ} {C : Family α} {R j : ℕ} (hj : j<R) :
    F U k C j∈Span U k C R := Submodule.subset_span (Or.inr ⟨j,hj,rfl⟩)

theorem F_sum_apply {U : Finset α} {k R : ℕ} {C : Family α} {X : Finset α}
    (hx : X∈verts U k) : (∑ j∈Finset.range R, F U k C j) X = countInner C R X := by
  simp [Finset.sum_apply, F,hx,countInner_eq_sum]

theorem F_boundary {U : Finset α} {k R : ℕ} {C : Family α} (hR : 0<R) (hk : R≤k)
    (h : Beta U k R C) : F U k C R = ((k:ℚ)/(R:ℚ)) •
      (one U k - ∑ j∈Finset.range R, F U k C j) := by
  ext X
  have hr : (R:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hR
  by_cases hx : X∈verts U k
  · simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,one,F,hx,ite_true]
    rw [F_sum_apply hx]
    have he := beta_deletion_identity hk h hx
    have he' : (k:ℚ) = (k:ℚ)*(countInner C R X:ℚ)+(R:ℚ)*(countShell C R X:ℚ) := by exact_mod_cast he
    field_simp [hr]
    linarith
  · simp [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,one,F,hx,Finset.sum_apply]

theorem F_boundary_mem {U : Finset α} {k R : ℕ} {C : Family α} (hR : 0<R) (hk : R≤k)
    (h : Beta U k R C) : F U k C R∈Span U k C R := by
  rw [F_boundary hR hk h]
  apply Submodule.smul_mem
  apply Submodule.sub_mem _ (one_mem_span U k C R)
  exact Submodule.sum_mem _ (fun j hj=>F_mem_span (Finset.mem_range.mp hj))

theorem A_preserves_span {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 0<R) (hk : R≤k) (h : Beta U k R C) {f : Fn α}
    (hf : f∈Span U k C R) : A U k f∈Span U k C R := by
  unfold Span at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with he|⟨j,hj,rfl⟩
    · have he' : f=one U k := he
      rw [he',A_one h.1]
      exact Submodule.smul_mem _ _ (one_mem_span U k C R)
    · rw [A_F h.1 h.2.1 j]
      apply Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (F_mem_span hj)))
      · split_ifs with h0
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (F_mem_span (by omega))
      · by_cases he : j+1=R
        · rw [he]; exact F_boundary_mem hR hk h
        · exact F_mem_span (by omega)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem every_F_mem_span {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 0<R) (hk : R≤k) (h : Beta U k R C) (j : ℕ) : F U k C j∈Span U k C R := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j<R
    · exact F_mem_span hj
    · have hjpos : 0<j := by omega
      let n := j-1
      have he : n+1=j := by dsimp [n]; omega
      have hn : n<j := by omega
      have hm := A_preserves_span hR hk h (ih n hn)
      rw [A_F h.1 h.2.1 n,he] at hm
      have hmiddle := Submodule.smul_mem (Span U k C R) (2*(n:ℚ)*((k-n:ℕ):ℚ)) (ih n hn)
      have hlast : (if n=0 then 0 else ((k-(n-1):ℕ):ℚ)^2 • F U k C (n-1))∈Span U k C R := by
        split_ifs
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (ih _ (by omega))
      have hsum : ((j:ℚ)^2) • F U k C j ∈ Span U k C R := by
        have hs := Submodule.sub_mem _ (Submodule.sub_mem _ hm hlast) hmiddle
        simpa only [add_sub_cancel_right] using hs
      have hj' : (j:ℚ)^2≠0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hjpos)
      have hz := Submodule.smul_mem _ ((j:ℚ)^2)⁻¹ hsum
      simpa [smul_smul,hj'] using hz

theorem same_inner_same_F {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 0<R) (hk : R≤k) (h : Beta U k R C) {X Y : Finset α}
    (hX : X∈verts U k) (hY : Y∈verts U k)
    (he : ∀ j<R, countShell C j X=countShell C j Y) (j : ℕ) :
    F U k C j X = F U k C j Y := by
  have H (f : Fn α) (hf : f∈Span U k C R) : f X=f Y := by
    unfold Span at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with he'|⟨s,hs,rfl⟩
      · have : g=one U k := he'; simp [this,one,hX,hY]
      · simp [F,hX,hY,he s hs]
    | zero => rfl
    | add f g _ _ hf hg => simp [Pi.add_apply,hf,hg]
    | smul a f _ hf => simp [Pi.smul_apply,hf]
  exact H _ (every_F_mem_span hR hk h j)

end BalancedBeta
