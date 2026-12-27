module
public import problems.balanced_beta_designs.lean.Profile
public import problems.balanced_beta_designs.lean.Steiner
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators

private theorem choose_two_formula (k : ℕ) (hk : 1 ≤ k) :
    (k.choose 2 : ℚ) = (k : ℚ)*((k : ℚ)-1)/2 := by
  have H := Nat.choose_succ_right_eq k 1
  rw [Nat.choose_one_right] at H
  have HH := congrArg (fun x : ℕ => (x : ℚ)) H
  push_cast [Nat.cast_sub hk] at HH
  linarith

private theorem choose_three_formula (k : ℕ) (hk : 2 ≤ k) :
    (k.choose 3 : ℚ) = (k : ℚ)*((k : ℚ)-1)*((k : ℚ)-2)/6 := by
  have H := Nat.choose_succ_right_eq k 2
  have HH := congrArg (fun x : ℕ => (x : ℚ)) H
  push_cast [Nat.cast_sub hk] at HH
  rw [choose_two_formula k (by omega)] at HH
  linear_combination HH/3

private theorem psi_two_formula (k : ℕ) (hk : 1 ≤ k) :
    (Psi k 2 : ℚ) = (k : ℚ)+(k : ℚ)^2*((k : ℚ)-1)/2 := by
  simp [Psi,Finset.sum_range_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_mul]
  rw [choose_two_formula k hk]
  ring

/-- A balanced β(2) design with k>4 cannot cover every (k−3)-subset by containment. -/
theorem r2_uncontained_subset {U : Finset α} {k : ℕ} {C : Family α}
    (h : Beta U k 2 C) (hk : 4 < k) :
    ∃ X ∈ verts U (k-3), ∀ B∈C, ¬X⊆B := by
  classical
  by_contra! hAll
  have hSteiner : Steiner U (k-3) k C := by
    refine ⟨h.2.1,?_⟩
    intro X hX
    obtain ⟨B,hB,hXB⟩ := hAll X hX
    refine ⟨B,⟨hB,hXB⟩,?_⟩
    intro D hD
    by_contra! hBD
    have hsep := h.2.2.1 D hD.1 B hB hBD
    have hi := dist_inter D B
    rw [(mem_verts.mp (h.2.1 hD.1)).2] at hi
    have hcard := Finset.card_le_card (Finset.subset_inter hD.2 hXB)
    rw [(mem_verts.mp hX).2] at hcard
    omega
  have hCnt := steiner_count (T := ∅) hSteiner (Finset.empty_subset U) (by simp)
  simp [h.1] at hCnt
  rw [Nat.choose_symm (by omega : 3≤k)] at hCnt
  have hCntQ : ((2*k).choose (k-3) : ℚ) = (C.card : ℚ)*(k.choose 3 : ℚ) := by exact_mod_cast hCnt
  have hSph := beta_sphere_count h (by omega) (by omega)
  have hSphQ : ((2*k).choose (k-1) : ℚ) = (C.card : ℚ)*(Psi k 2 : ℚ) := by exact_mod_cast hSph
  obtain ⟨A,hA,B,hB,hAB,hI⟩ := beta_nontrivial_of_lt h (by decide : 0<2) (by omega)
  have hb : (0 : ℚ) < C.card := by exact_mod_cast Finset.card_pos.mpr ⟨A,hA⟩
  have h1 := Nat.choose_succ_right_eq (2*k) (k-3)
  have h2 := Nat.choose_succ_right_eq (2*k) (k-2)
  rw [show k-3+1=k-2 by omega,show 2*k-(k-3)=k+3 by omega] at h1
  rw [show k-2+1=k-1 by omega,show 2*k-(k-2)=k+2 by omega] at h2
  have h1Q := congrArg (fun x : ℕ => (x : ℚ)) h1
  have h2Q := congrArg (fun x : ℕ => (x : ℚ)) h2
  push_cast [Nat.cast_sub (by omega : 2≤k)] at h1Q
  push_cast [Nat.cast_sub (by omega : 1≤k)] at h2Q
  have hRel : ((2*k).choose (k-1) : ℚ)*((k : ℚ)-1)*((k : ℚ)-2) =
      ((2*k).choose (k-3) : ℚ)*((k : ℚ)+3)*((k : ℚ)+2) := by
    rw [h2Q,mul_assoc, mul_comm ((k : ℚ)+2), ←mul_assoc, h1Q]
  rw [hCntQ,hSphQ] at hRel
  have H : (C.card : ℚ)*((Psi k 2 : ℚ)*((k : ℚ)-1)*((k : ℚ)-2)-
      (k.choose 3 : ℚ)*((k : ℚ)+3)*((k : ℚ)+2)) =0 := by linear_combination hRel
  have H' := (mul_eq_zero.mp H).resolve_left hb.ne'
  rw [psi_two_formula k (by omega), choose_three_formula k (by omega)] at H'
  have HE : (k : ℚ)^2*((k : ℚ)-1)*((k : ℚ)-2)*((k : ℚ)-4)=0 := by
    linear_combination 3*H'
  have hkQ : (4 : ℚ) < k := by exact_mod_cast hk
  have hp0 : 0 < (k : ℚ) := by linarith
  have hp1 : 0 < (k : ℚ)-1 := by linarith
  have hp2 : 0 < (k : ℚ)-2 := by linarith
  have hp4 : 0 < (k : ℚ)-4 := by linarith
  have hp : 0 < (k : ℚ)^2*((k : ℚ)-1)*((k : ℚ)-2)*((k : ℚ)-4) := by positivity
  linarith

/-- The β(2) coverage rule induces a literal Steiner system S(2,4,k+3)
on the complement of an uncontained (k−3)-subset. -/
theorem r2_outer_steiner {U X : Finset α} {k : ℕ} {C : Family α}
    (h : Beta U k 2 C) (hk : 4 < k) (hX : X∈verts U (k-3))
    (hno : ∀ B∈C, ¬X⊆B) : ∃ D : Family α, Steiner (U\X) 2 4 D := by
  classical
  let E := (C.filter (fun B => (X∩B).card=k-4)).image (fun B=>B\X)
  obtain ⟨hXU,hXc⟩ := mem_verts.mp hX
  have hInter (B : Finset α) (hB : B∈C) : (X∩B).card ≤ k-4 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left : X∩B⊆X)
    by_contra! hbad
    have he : X∩B=X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hno B hB (Finset.inter_eq_left.mp he)
  refine ⟨E,?_,?_⟩
  · intro D hD
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hBC,hIB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBU,hBc⟩ := mem_verts.mp (h.2.1 hBC)
    refine mem_verts.mpr ⟨?_,?_⟩
    · intro a ha
      exact Finset.mem_sdiff.mpr ⟨hBU (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩
    · have hcard := Finset.card_sdiff_add_card_inter B X
      rw [Finset.inter_comm,hIB,hBc] at hcard
      omega
  · intro Y hY
    obtain ⟨hYsub,hYc⟩ := mem_verts.mp hY
    have hdis : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_sdiff.mp (hYsub hb)).2 ha
    let Z := X∪Y
    have hZ : Z∈verts U (k-1) := by
      refine mem_verts.mpr ⟨Finset.union_subset hXU (hYsub.trans Finset.sdiff_subset),?_⟩
      dsimp [Z]
      rw [Finset.card_union_of_disjoint hdis,hXc,hYc]
      omega
    obtain ⟨B,hB,huniq⟩ := h.2.2.2 Z hZ
    have hpart (D : Finset α) : (Z∩D).card=(X∩D).card+(Y∩D).card := by
      dsimp [Z]
      rw [Finset.union_inter_distrib_right,Finset.card_union_of_disjoint]
      exact hdis.mono Finset.inter_subset_left Finset.inter_subset_left
    have hIB := hInter B hB.1
    have hYB := Finset.card_le_card (Finset.inter_subset_left : Y∩B⊆Y)
    have hCov := hB.2
    rw [hpart] at hCov
    have hIe : (X∩B).card=k-4 := by omega
    have hYe : Y∩B=Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hYBs : Y⊆B := Finset.inter_eq_left.mp hYe
    have hYBX : Y⊆B\X := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hYBs ha,(Finset.mem_sdiff.mp (hYsub ha)).2⟩
    refine ⟨B\X,⟨Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB.1,hIe⟩,rfl⟩,hYBX⟩,?_⟩
    intro D hD
    obtain ⟨D',hD',rfl⟩ := Finset.mem_image.mp hD.1
    obtain ⟨hDC,hDI⟩ := Finset.mem_filter.mp hD'
    have hYDs : Y⊆D' := hD.2.trans Finset.sdiff_subset
    have hDcov : k-2≤(Z∩D').card := by
      rw [hpart,hDI,Finset.inter_eq_left.mpr hYDs,hYc]
      omega
    rw [huniq D' ⟨hDC,hDcov⟩]

private theorem four_dvd_product_of_choose {n : ℕ} (h : 6 ∣ n.choose 2) :
    (n*(n-1)) % 4=0 := by
  obtain ⟨t,ht⟩ := h
  have hh := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right,ht] at hh
  omega

/-- Elementary reconstruction of the impossible balanced β(2) case (known from Noda).
No external theorem or spectral information is used. -/
theorem r2_no_balanced {U : Finset α} {k : ℕ} {C : Family α}
    (h : Beta U k 2 C) (hk : 4 < k) : False := by
  obtain ⟨hnt,hkl,hdout,hdin⟩ := beta_steiner_parameters h
    (beta_nontrivial_of_lt h (by decide : 0<2) (by omega)) (by decide : 2≤2)
  obtain ⟨m,hm,hkform⟩ := hnt
  have hEven : k%2=0 := by omega
  have hdiv1 : 6 ∣ k.choose 2 := by
    have hh := hdout 2 (by decide)
    change (4 : ℕ).choose 2 ∣ (k-2+2).choose 2 at hh
    rw [show (4 : ℕ).choose 2=6 by decide,show k-2+2=k by omega] at hh
    exact hh
  have hprod1 := four_dvd_product_of_choose hdiv1
  rw [Nat.mul_mod] at hprod1
  have hk4 : k%4=0 := by
    by_contra! hn
    have h2 : k%4=2 := by omega
    have h1 : (k-1)%4=1 := by omega
    rw [h2,h1] at hprod1
    norm_num at hprod1
  obtain ⟨X,hX,hno⟩ := r2_uncontained_subset h hk
  obtain ⟨D,hD⟩ := r2_outer_steiner h hk hX hno
  have hcard : (U\X).card=k+3 := by
    rw [Finset.card_sdiff_of_subset (mem_verts.mp hX).1,h.1,(mem_verts.mp hX).2]
    omega
  have H := steiner_divisibility hD (by decide : 2≤4) (by rw [hcard]; omega) (by decide : 2≤2)
  have hdiv2 : 6 ∣ (k+3).choose 2 := by
    rw [hcard] at H
    change (4 : ℕ).choose 2 ∣ (k+3-2+2).choose 2 at H
    rw [show (4 : ℕ).choose 2=6 by decide,show k+3-2+2=k+3 by omega] at H
    exact H
  have hprod2 := four_dvd_product_of_choose hdiv2
  rw [Nat.mul_mod] at hprod2
  have h3 : (k+3)%4=3 := by omega
  have h2 : (k+3-1)%4=2 := by omega
  rw [h3,h2] at hprod2
  norm_num at hprod2

#print axioms r2_uncontained_subset
#print axioms r2_outer_steiner
#print axioms r2_no_balanced

end BalancedBeta
