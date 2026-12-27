module

public import problems.balanced_beta_designs.lean.Complement
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators Classical
noncomputable section

def profile (U B : Finset α) (n s : ℕ) : Family α :=
  (verts U n).filter (fun X=>(X∩B).card=s)

theorem profile_card {U B : Finset α} (hB : B⊆U) (s t : ℕ) :
    (profile U B (s+t) s).card = B.card.choose s * (U\B).card.choose t := by
  let P := (B.powersetCard s).product ((U\B).powersetCard t)
  let join : Finset α×Finset α → Finset α := fun AB=>AB.1∪AB.2
  have hrecover (AB : Finset α×Finset α) (h : AB∈P) : (join AB)∩B=AB.1 ∧ (join AB)\B=AB.2 := by
    obtain ⟨hA,hD⟩ := Finset.mem_product.mp h
    obtain ⟨hAs,_⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hDs,_⟩ := Finset.mem_powersetCard.mp hD
    constructor <;> ext x <;> simp only [join,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    · constructor
      · rintro ⟨(hA|hD),hxB⟩
        · exact hA
        · exact ((Finset.mem_sdiff.mp (hDs hD)).2 hxB).elim
      · intro hA; exact ⟨Or.inl hA,hAs hA⟩
    · constructor
      · rintro ⟨(hA|hD),hnB⟩
        · exact (hnB (hAs hA)).elim
        · exact hD
      · intro hD; exact ⟨Or.inr hD,(Finset.mem_sdiff.mp (hDs hD)).2⟩
  have hinj : Set.InjOn join (↑P : Set (Finset α×Finset α)) := by
    intro AB hAB CD hCD he
    have H := hrecover AB hAB
    rw [he] at H
    exact Prod.ext (H.1.symm.trans (hrecover CD hCD).1) (H.2.symm.trans (hrecover CD hCD).2)
  have himg : profile U B (s+t) s = P.image join := by
    ext X
    constructor
    · intro hX
      obtain ⟨hX,hi⟩ := Finset.mem_filter.mp hX
      obtain ⟨hXU,hXc⟩ := mem_verts.mp hX
      refine Finset.mem_image.mpr ⟨(X∩B,X\B),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hi⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
        · intro a ha; exact Finset.mem_sdiff.mpr ⟨hXU (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩
        · change (X\B).card=t
          have := Finset.card_sdiff_add_card_inter X B; omega
      · ext a; simp [join]
    · intro hX
      obtain ⟨AB,hAB,rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hA,hD⟩ := Finset.mem_product.mp hAB
      obtain ⟨hAs,hAc⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hDs,hDc⟩ := Finset.mem_powersetCard.mp hD
      have hd : Disjoint AB.1 AB.2 := by
        rw [Finset.disjoint_left]; intro a ha hb
        exact (Finset.mem_sdiff.mp (hDs hb)).2 (hAs ha)
      exact Finset.mem_filter.mpr ⟨mem_verts.mpr ⟨Finset.union_subset (hAs.trans hB) (hDs.trans Finset.sdiff_subset),
        by simp [join,Finset.card_union_of_disjoint hd,hAc,hDc]⟩,by rw [(hrecover AB hAB).1,hAc]⟩
  rw [himg,Finset.card_image_of_injOn hinj]
  simp [P]

theorem shell_card {U x : Finset α} {k : ℕ} (hU : U.card=2*k) (hx : x∈verts U k)
    {j : ℕ} (hj : j≤k) : (shell U k x j).card=(k.choose j)^2 := by
  have hcard := (mem_verts.mp hx).2
  have H : shell U k x j = profile U x ((k-j)+j) (k-j) := by
    ext y
    simp only [shell,profile,Finset.mem_filter,mem_verts]
    constructor
    · rintro ⟨⟨hyU,hyc⟩,he⟩
      have H := dist_inter x y
      rw [hcard,he] at H
      exact ⟨⟨hyU,by omega⟩,by rw [Finset.inter_comm]; omega⟩
    · rintro ⟨⟨hyU,hyc⟩,he⟩
      have H := dist_inter x y
      rw [Finset.inter_comm x y,he,hcard] at H
      exact ⟨⟨hyU,by omega⟩,by omega⟩
  rw [H,profile_card (mem_verts.mp hx).1,Finset.card_sdiff_of_subset (mem_verts.mp hx).1,hU,hcard,
    show 2*k-k=k by omega,Nat.choose_symm hj,pow_two]

theorem shell_nonempty {U x : Finset α} {k j : ℕ} (hU : U.card=2*k) (hx : x∈verts U k)
    (hj : j≤k) : (shell U k x j).Nonempty := by
  apply Finset.card_pos.mp
  rw [shell_card hU hx hj]
  exact pow_pos (Nat.choose_pos hj) _

def phi (k R : ℕ) : ℕ := ∑ j∈Finset.range R, (k-1).choose j * (k+1).choose (j+1)

def Psi (k R : ℕ) : ℕ := ∑ j∈Finset.range R, k.choose j * k.choose (j+1)

theorem beta_hit_card {U B : Finset α} {k R : ℕ} (hU : U.card=2*k) (hB : B∈verts U k)
    (hR : R≤k) (hk : 0<k) : ((verts U (k-1)).filter (fun X=>k-R≤(X∩B).card)).card=Psi k R := by
  have hprofile (j : ℕ) (hj : j<R) :
      ((verts U (k-1)).filter (fun X=>(X\B).card=j)).card=k.choose j*k.choose (j+1) := by
    have H : (verts U (k-1)).filter (fun X=>(X\B).card=j) = profile U B ((k-1-j)+j) (k-1-j) := by
      ext X
      simp only [Finset.mem_filter,profile,mem_verts]
      constructor
      · rintro ⟨⟨hX,hc⟩,he⟩
        have H := Finset.card_sdiff_add_card_inter X B
        exact ⟨⟨hX,by omega⟩,by omega⟩
      · rintro ⟨⟨hX,hc⟩,he⟩
        have H := Finset.card_sdiff_add_card_inter X B
        exact ⟨⟨hX,by omega⟩,by omega⟩
    rw [H,profile_card (mem_verts.mp hB).1,Finset.card_sdiff_of_subset (mem_verts.mp hB).1,hU,(mem_verts.mp hB).2,
      show 2*k-k=k by omega,show k-1-j=k-(j+1) by omega,Nat.choose_symm (show j+1≤k by omega),mul_comm]
  rw [Psi,Finset.sum_congr rfl (fun j hj=>(hprofile j (Finset.mem_range.mp hj)).symm)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X hx
  simp [eq_comm]
  have H := Finset.card_sdiff_add_card_inter X B
  rw [(mem_verts.mp hx).2] at H
  split_ifs <;> omega

theorem beta_sphere_count {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C) (hR : R≤k) (hk : 0<k) :
    (2*k).choose (k-1) = C.card*Psi k R := by
  have H (X : Finset α) (hx : X∈verts U (k-1)) : (C.filter (fun B=>k-R≤(X∩B).card)).card=1 :=
    existsUnique_card_eq_one _ (h.2.2.2 X hx)
  calc
    (2*k).choose (k-1) = (verts U (k-1)).card := by simp [verts,h.1]
    _ = ∑ X∈verts U (k-1), (C.filter (fun B=>k-R≤(X∩B).card)).card := by
      rw [Finset.sum_congr rfl H]; simp
    _ = ∑ B∈C, ((verts U (k-1)).filter (fun X=>k-R≤(X∩B).card)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ = C.card*Psi k R := by
      rw [Finset.sum_congr rfl (fun B hB=>beta_hit_card h.1 (h.2.1 hB) hR hk)]; simp [mul_comm]

theorem odd_ball_card {W x : Finset α} {k R : ℕ} (hW : W.card=2*(k-1)+1)
    (hx : x∈verts W (k-1)) (hR : 0<R) (hk : 2*R≤k) :
    ((verts W (k-1)).filter (NearOdd W (k-1) R x)).card=phi k R := by
  classical
  have hp (j : ℕ) (hj : j<R) :
      ((verts W (k-1)).filter (fun y=>dist x y=j)).card=(k-1).choose j*k.choose j := by
    have H : (verts W (k-1)).filter (fun y=>dist x y=j) = profile W x ((k-1-j)+j) (k-1-j) := by
      ext y
      simp only [Finset.mem_filter,profile,mem_verts]
      constructor
      · rintro ⟨⟨hy,hc⟩,he⟩
        have H := dist_inter x y; rw [(mem_verts.mp hx).2,he] at H
        exact ⟨⟨hy,by omega⟩,by rw [Finset.inter_comm]; omega⟩
      · rintro ⟨⟨hy,hc⟩,he⟩
        have H := dist_inter x y; rw [Finset.inter_comm x y,he,(mem_verts.mp hx).2] at H
        exact ⟨⟨hy,by omega⟩,by omega⟩
    rw [H,profile_card (mem_verts.mp hx).1,Finset.card_sdiff_of_subset (mem_verts.mp hx).1,hW,(mem_verts.mp hx).2,
      show 2*(k-1)+1-(k-1)=k by omega,Nat.choose_symm (show j≤k-1 by omega)]
  have hq (j : ℕ) (hj : j<R) :
      ((verts W (k-1)).filter (fun y=>(x∩y).card=j)).card=(k-1).choose j*k.choose (j+1) := by
    have H : (verts W (k-1)).filter (fun y=>(x∩y).card=j) = profile W x (j+(k-1-j)) j := by
      ext y; simp [profile,Finset.inter_comm,show j+(k-1-j)=k-1 by omega]
    rw [H,profile_card (mem_verts.mp hx).1,Finset.card_sdiff_of_subset (mem_verts.mp hx).1,hW,(mem_verts.mp hx).2,
      show 2*(k-1)+1-(k-1)=k by omega,show k-1-j=k-(j+1) by omega,Nat.choose_symm (show j+1≤k by omega)]
  have hsum : phi k R = ∑ j∈Finset.range R, (((verts W (k-1)).filter (fun y=>dist x y=j)).card +
      ((verts W (k-1)).filter (fun y=>(x∩y).card=j)).card) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hp j (Finset.mem_range.mp hj),hq j (Finset.mem_range.mp hj),Nat.choose_succ_succ]
    ring
  rw [hsum]
  simp only [Finset.card_filter,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.range R),Finset.sum_comm (s:=Finset.range R),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [near_odd_iff hW hR hx hy]
  simp [eq_comm]
  have H := dist_inter x y
  rw [(mem_verts.mp hx).2] at H
  split_ifs <;> omega

theorem odd_sphere_count {W : Finset α} {k R : ℕ} {P : Family α}
    (hR : 0<R) (hk : 2*R≤k) (h : PerfectOdd W (k-1) R P) :
    (2*k-1).choose (k-1)=P.card*phi k R := by
  classical
  have H (X : Finset α) (hx : X∈verts W (k-1)) : (P.filter (NearOdd W (k-1) R X)).card=1 :=
    existsUnique_card_eq_one _ (h.2.2 X hx)
  calc
    (2*k-1).choose (k-1) = (verts W (k-1)).card := by rw [verts,Finset.card_powersetCard,h.1,show 2*(k-1)+1=2*k-1 by omega]
    _ = ∑ X∈verts W (k-1), (P.filter (NearOdd W (k-1) R X)).card := by
      rw [Finset.sum_congr rfl H]; simp
    _ = ∑ c∈P, ((verts W (k-1)).filter (NearOdd W (k-1) R c)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c hc
      apply Finset.sum_congr rfl; intro X hx
      simp [near_odd_iff h.1 hR hx (h.2.1 hc),near_odd_iff h.1 hR (h.2.1 hc) hx,
        dist_symm ((mem_verts.mp hx).2.trans (mem_verts.mp (h.2.1 hc)).2.symm),Finset.inter_comm]
    _ = P.card*phi k R := by
      rw [Finset.sum_congr rfl (fun c hc=>odd_ball_card h.1 (h.2.1 hc) hR hk)]; simp [mul_comm]


theorem puncture_card_half {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    {p : α} (hp : p∈U) (hcc : ComplementClosed U C) : C.card=2*(puncture p C).card := by
  let P := C.filter (fun B=>p∈B)
  let M := C.filter (fun B=>p∉B)
  have he : (puncture p C).card=P.card := by
    change (P.image (fun B=>B.erase p)).card=P.card
    apply Finset.card_image_of_injOn
    intro B hB D hD hEq
    have hb := (Finset.mem_filter.mp (show B∈P from hB)).2
    have hd := (Finset.mem_filter.mp (show D∈P from hD)).2
    simpa [Finset.insert_erase hb,Finset.insert_erase hd] using congrArg (insert p) hEq
  have himg : M=P.image (fun B=>U\B) := by
    ext B
    constructor
    · intro hB
      obtain ⟨hb,hn⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_image.mpr ⟨U\B,Finset.mem_filter.mpr ⟨hcc B hb,Finset.mem_sdiff.mpr ⟨hp,hn⟩⟩,
        complement_invol (mem_verts.mp (h.2.1 hb)).1⟩
    · intro hB
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hd,hpd⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨hcc D hd,fun hin=> (Finset.mem_sdiff.mp hin).2 hpd⟩
  have hm : M.card=P.card := by
    rw [himg]
    apply Finset.card_image_of_injOn
    intro B hB D hD hEq
    have hb := (Finset.mem_filter.mp (show B∈P from hB)).1
    have hd := (Finset.mem_filter.mp (show D∈P from hD)).1
    simpa [complement_invol (mem_verts.mp (h.2.1 hb)).1,complement_invol (mem_verts.mp (h.2.1 hd)).1] using
      congrArg (fun x=>U\x) hEq
  have hsum : P.card+M.card=C.card := Finset.card_filter_add_card_filter_not (s:=C) (fun B=>p∈B)
  omega

theorem beta_card_phi {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : 2*R≤k) : (2*k).choose k = C.card*phi k R := by
  have hkp : 0<k := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<U.card by rw [h.1]; omega)
  have hcc := complement_closed hR (by omega) h
  have hP := beta_puncture_perfect hR hkp h hp hcc
  have hcount := odd_sphere_count hR hk hP
  have hh := puncture_card_half h hp hcc
  have hc : (2*k).choose k=2*(2*k-1).choose (k-1) := by
    have hks : k-1+1=k := by omega
    have hts : 2*k-1+1=2*k := by omega
    have H := Nat.choose_succ_succ (2*k-1) (k-1)
    change (2*k-1+1).choose (k-1+1)=(2*k-1).choose (k-1)+(2*k-1).choose (k-1+1) at H
    rw [hks,hts] at H
    have hs : (2*k-1).choose k=(2*k-1).choose (k-1) := by
      calc
        _ = (2*k-1).choose (2*k-1-(k-1)) := by congr 1; omega
        _ = _ := Nat.choose_symm (show k-1≤2*k-1 by omega)
    rw [hs] at H; omega
  rw [hc,hcount,hh]; ring

end
end BalancedBeta
