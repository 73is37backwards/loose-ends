module

public import problems.balanced_beta_designs.lean.Intertwine

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators Classical
open Polynomial
noncomputable section

def Pair (U : Finset α) (k : ℕ) (f g : Fn α) : ℚ := ∑ X∈verts U k, f X*g X

omit [DecidableEq α] in
theorem pair_symm (U : Finset α) (k : ℕ) (f g : Fn α) : Pair U k f g=Pair U k g f := by
  simp [Pair,mul_comm]

omit [DecidableEq α] in
theorem pair_zero (U : Finset α) (k : ℕ) (f : Fn α) : Pair U k f 0=0 := by simp [Pair]

omit [DecidableEq α] in
theorem pair_add (U : Finset α) (k : ℕ) (f g h : Fn α) : Pair U k f (g+h)=Pair U k f g+Pair U k f h := by
  simp [Pair,mul_add,Finset.sum_add_distrib]

omit [DecidableEq α] in
theorem pair_sub (U : Finset α) (k : ℕ) (f g h : Fn α) : Pair U k f (g-h)=Pair U k f g-Pair U k f h := by
  simp [Pair,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq α] in
theorem pair_smul (U : Finset α) (k : ℕ) (f g : Fn α) (c : ℚ) : Pair U k f (c•g)=c*Pair U k f g := by
  simp [Pair,Finset.mul_sum,mul_left_comm]

omit [DecidableEq α] in
theorem pair_sum {β : Type*} (U : Finset α) (k : ℕ) (f : Fn α) (s : Finset β) (g : β→Fn α) :
    Pair U k f (∑ i∈s,g i)=∑ i∈s,Pair U k f (g i) := by
  simp only [Pair,Finset.sum_apply,Finset.mul_sum]; rw [Finset.sum_comm]

theorem pair_A (U : Finset α) (k : ℕ) (f g : Fn α) : Pair U k (A U k f) g=Pair U k f (A U k g) := by
  classical
  calc
    _ = ∑ X∈verts U k, ∑ Y∈verts U k, if dist X Y=1 then f Y*g X else 0 := by
      apply Finset.sum_congr rfl; intro X hx
      rw [A_apply,ite_eq_left hx,shell,Finset.sum_filter,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro Y _; split_ifs <;> simp
    _ = ∑ Y∈verts U k, ∑ X∈verts U k, if dist X Y=1 then f Y*g X else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro Y hy
      rw [A_apply,ite_eq_left hy,shell,Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro X hx
      rw [dist_symm ((mem_verts.mp hx).2.trans (mem_verts.mp hy).2.symm)]
      split_ifs <;> simp

theorem pair_A_pow (U : Finset α) (k n : ℕ) (f g : Fn α) :
    Pair U k (((A U k)^n) f) g=Pair U k f (((A U k)^n) g) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pair_A,ih,←mul_apply_eq_comp,←pow_succ,pow_succ']

theorem pair_aeval (U : Finset α) (k : ℕ) (p : ℚ[X]) (f g : Fn α) :
    Pair U k (aeval (A U k) p f) g=Pair U k f (aeval (A U k) p g) := by
  rw [Polynomial.aeval_eq_sum_range,LinearMap.sum_apply,LinearMap.sum_apply,pair_symm U k _ g,pair_sum,pair_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [LinearMap.smul_apply,pair_smul]
  rw [pair_symm U k g _,pair_A_pow]

theorem A_pow_one {U : Finset α} {k : ℕ} (hU : U.card=2*k) (n : ℕ) :
    (((A U k)^n) (one U k))=((k:ℚ)^2)^n • one U k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,A_one hU,smul_smul,show ((k:ℚ)^2)^(n+1)=((k:ℚ)^2)^n*((k:ℚ)^2) from pow_succ _ _]

theorem aeval_one {U : Finset α} {k : ℕ} (hU : U.card=2*k) (p : ℚ[X]) :
    aeval (A U k) p (one U k)=(p.eval ((k:ℚ)^2)) • one U k := by
  rw [Polynomial.aeval_eq_sum_range,Polynomial.eval_eq_sum_range,LinearMap.sum_apply,Finset.sum_smul]
  simp [LinearMap.smul_apply,A_pow_one hU,smul_smul]

theorem pair_one_one {U : Finset α} {k : ℕ} (hU : U.card=2*k) :
    Pair U k (one U k) (one U k)=((2*k).choose k : ℕ) := by
  simp only [Pair,one]
  calc
    _ = ∑ X∈verts U k, (1:ℚ) := Finset.sum_congr rfl (fun X hX=>by simp [hX])
    _ = _ := by simp [verts,hU]

theorem pair_F0_one {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C) :
    Pair U k (F U k C 0) (one U k)=C.card := by
  unfold Pair
  rw [show (∑ X∈verts U k, F U k C 0 X*one U k X) = ∑ X∈verts U k, (if X∈C then 1 else 0:ℚ) from
    Finset.sum_congr rfl (fun X hx=>by simp [F,one,hx,count_zero_shell h hx])]
  have he : (verts U k).filter (fun X=>X∈C)=C := by ext X; simp only [Finset.mem_filter]; exact ⟨And.right,fun hh=>⟨h.2.1 hh,hh⟩⟩
  calc
    _ = (((verts U k).filter (fun X=>X∈C)).card:ℚ) := by simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    _ = _ := by rw [he]

theorem projection_sphere_eval {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : 2*R≤k) (hC : C.Nonempty) {p : ℚ[X]} {D : ℚ}
    (hp : aeval (A U k) p (F U k C 0)=D • one U k) :
    p.eval ((k:ℚ)^2)=D*phi k R := by
  have H := pair_aeval U k p (F U k C 0) (one U k)
  rw [hp,aeval_one h.1,pair_smul,pair_F0_one h,pair_symm U k (D • one U k) (one U k),
    pair_smul,pair_one_one h.1,beta_card_phi h hR hk,Nat.cast_mul] at H
  have hc : (C.card:ℚ)≠0 := by exact_mod_cast (Finset.card_pos.mpr hC).ne'
  apply mul_right_cancel₀ hc
  linarith

def centered (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) : Fn α :=
  F U k C 0 - (1/(phi k R:ℚ)) • one U k

theorem phi_pos {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C) (hR : 0<R) (hk : 2*R≤k) :
    0<phi k R := by
  have he := beta_card_phi h hR hk
  have hpos := Nat.choose_pos (show k≤2*k by omega)
  by_contra! h0
  have hz : phi k R=0 := by omega
  rw [hz,mul_zero] at he; omega

theorem centered_annihilated {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : 2*R≤k) (hC : C.Nonempty) {p : ℚ[X]} {D : ℚ}
    (hp : aeval (A U k) p (F U k C 0)=D • one U k) :
    aeval (A U k) p (centered U k C R)=0 := by
  rw [centered,map_sub,map_smul,hp,aeval_one h.1,projection_sphere_eval h hR hk hC hp,smul_smul]
  have hphi : (phi k R:ℚ)≠0 := by exact_mod_cast (phi_pos h hR hk).ne'
  rw [show (1/(phi k R:ℚ))*(D*phi k R)=D by field_simp,sub_self]

theorem power_inc_moment {U S : Finset α} {k : ℕ} (hU : U.card=2*k) (hS : S⊆U) (hs : S.card≤k)
    (f : Fn α) (hlower : ∀ T⊂S, Pair U k f (Inc U k T)=0) (n : ℕ) :
    Pair U k f (((A U k)^n) (Inc U k S)) = (theta k S.card)^n * Pair U k f (Inc U k S) := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,A_Inc hU hS hs,map_add,map_smul,map_smul,map_sum,pair_add,pair_smul,pair_smul,pair_sum,ih hS hs hlower]
    have he : (∑ a∈S, Pair U k f (((A U k)^n) (Inc U k (S.erase a))))=0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ht : S.erase a⊂S := Finset.erase_ssubset ha
      have htc := Finset.card_lt_card ht
      rw [ih (ht.le.trans hS) (by omega) (fun T hT=>hlower T (hT.trans ht)),hlower _ ht,mul_zero]
    rw [he,mul_zero,add_zero,pow_succ]; ring

theorem polynomial_inc_moment {U S : Finset α} {k : ℕ} (hU : U.card=2*k) (hS : S⊆U) (hs : S.card≤k)
    (f : Fn α) (hlower : ∀ T⊂S, Pair U k f (Inc U k T)=0) (p : ℚ[X]) :
    Pair U k f (aeval (A U k) p (Inc U k S)) = p.eval (theta k S.card)*Pair U k f (Inc U k S) := by
  rw [Polynomial.aeval_eq_sum_range,LinearMap.sum_apply,pair_sum,Polynomial.eval_eq_sum_range,Finset.sum_mul]
  simp [LinearMap.smul_apply,pair_smul,power_inc_moment hU hS hs f hlower,mul_assoc]

theorem vanishing_moments {U S : Finset α} {k t : ℕ} (hU : U.card=2*k) (hS : S⊆U)
    (ht : t≤k) (hs : S.card≤t) {f : Fn α} {p : ℚ[X]}
    (hP : aeval (A U k) p f=0) (hn : ∀ j≤t, p.eval (theta k j)≠0) : Pair U k f (Inc U k S)=0 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind s ih =>
    have hlower : ∀ T⊂S, Pair U k f (Inc U k T)=0 := by
      intro T hT
      have hc := Finset.card_lt_card hT
      exact ih T.card (by omega) (hT.le.trans hS) (by omega) rfl
    have H := pair_aeval U k p f (Inc U k S)
    rw [hP,pair_symm U k 0 _,pair_zero,polynomial_inc_moment hU hS (hs.trans ht) f hlower] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (hn S.card hs)

theorem superset_card {U S : Finset α} {k : ℕ} (hU : U.card=2*k) (hS : S⊆U) (hs : S.card≤k) :
    ((verts U k).filter (fun X=>S⊆X)).card=(2*k-S.card).choose (k-S.card) := by
  have H : (verts U k).filter (fun X=>S⊆X) = profile U S (S.card+(k-S.card)) S.card := by
    ext X
    simp only [profile,Finset.mem_filter,mem_verts]
    constructor
    · rintro ⟨⟨hXU,hXc⟩,hsub⟩
      exact ⟨⟨hXU,by omega⟩,by simp [Finset.inter_eq_right.mpr hsub]⟩
    · rintro ⟨⟨hXU,hXc⟩,hc⟩
      have he : X∩S=S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨⟨hXU,by omega⟩,he ▸ Finset.inter_subset_left⟩
  rw [H,profile_card hS,Finset.card_sdiff_of_subset hS,hU,Nat.choose_self,one_mul]

theorem pair_one_inc {U S : Finset α} {k : ℕ} (hU : U.card=2*k) (hS : S⊆U) (hs : S.card≤k) :
    Pair U k (one U k) (Inc U k S)=((2*k-S.card).choose (k-S.card):ℕ) := by
  rw [←superset_card hU hS hs]
  simp only [Finset.card_filter,Nat.cast_sum,Pair]
  apply Finset.sum_congr rfl
  intro X hx
  simp [one,Inc,hx]

theorem pair_F0_inc {U S : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C) :
    Pair U k (F U k C 0) (Inc U k S)=((C.filter (fun B=>S⊆B)).card:ℕ) := by
  have H : (verts U k).filter (fun B=>B∈C ∧ S⊆B) = C.filter (fun B=>S⊆B) := by
    ext X
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hb=>⟨h.2.1 hb.1,hb⟩⟩
  rw [←H,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro X hx
  simp only [F,hx,ite_true,count_zero_shell h hx,Inc,true_and,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  split_ifs <;> simp_all

theorem design_divisibility {U : Finset α} {k R t : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : 2*R≤k) (ht : t≤k) (hC : C.Nonempty) {p : ℚ[X]} {D : ℚ}
    (hp : aeval (A U k) p (F U k C 0)=D • one U k)
    (hn : ∀ j≤t, p.eval (theta k j)≠0) :
    ∀ j≤t, phi k R∣(2*k-j).choose (k-j) := by
  intro j hj
  obtain ⟨S,hS,hsc⟩ := Finset.exists_subset_card_eq (show j≤U.card by rw [h.1]; omega)
  have H := vanishing_moments h.1 hS ht (show S.card≤t by omega) (centered_annihilated h hR hk hC hp) hn
  rw [centered,pair_symm U k _ _,pair_sub,pair_smul,pair_symm U k (Inc U k S) _,pair_F0_inc h,
    pair_symm U k (Inc U k S) (one U k),pair_one_inc h.1 hS (by omega),hsc] at H
  have hc : (phi k R:ℚ)≠0 := by exact_mod_cast (phi_pos h hR hk).ne'
  field_simp at H
  have H' : ((2*k-j).choose (k-j):ℚ) = (phi k R:ℚ)*((C.filter (fun B=>S⊆B)).card:ℚ) := by linarith
  exact ⟨_,by exact_mod_cast H'⟩

end
end BalancedBeta
