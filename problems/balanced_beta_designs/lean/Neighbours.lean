module

public import problems.balanced_beta_designs.lean.Distance
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]

def shell (U : Finset α) (k : ℕ) (x : Finset α) (j : ℕ) : Family α :=
  (verts U k).filter (fun y => dist x y=j)

def swap (x : Finset α) (ab : α×α) : Finset α := insert ab.2 (x.erase ab.1)

theorem swap_diff {x : Finset α} {a b : α} (ha : a∈x) (hb : b∉x) :
    x\swap x (a,b) = {a} ∧ swap x (a,b)\x = {b} := by
  have hn : a≠b := fun he => hb (he ▸ ha)
  constructor <;> ext c <;> simp [swap] <;> aesop

theorem swap_mem {U x : Finset α} {k} (hx : x∈verts U k) {ab : α×α}
    (hab : ab∈x.product (U\x)) : swap x ab∈shell U k x 1 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hbU,hbn⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hxU,hxc⟩ := mem_verts.mp hx
  have hpos : 0<k := by rw [←hxc]; exact Finset.card_pos.mpr ⟨ab.1,ha⟩
  refine Finset.mem_filter.mpr ⟨mem_verts.mpr ⟨?_,?_⟩,?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨hbU,(Finset.erase_subset _ _).trans hxU⟩
  · rw [swap,Finset.card_insert_of_notMem (fun hm => hbn (Finset.mem_erase.mp hm).2),
      Finset.card_erase_of_mem ha,hxc]; omega
  · simp [dist, (swap_diff ha hbn).1]

theorem swap_injective {U x : Finset α} : Set.InjOn (swap x) (↑(x.product (U\x)) : Set (α×α)) := by
  intro ab hab cd hcd he
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  have h1 := swap_diff ha (Finset.mem_sdiff.mp hb).2
  have h2 := swap_diff hc (Finset.mem_sdiff.mp hd).2
  rw [he] at h1
  exact Prod.ext (Finset.singleton_inj.mp (h1.1.symm.trans h2.1))
    (Finset.singleton_inj.mp (h1.2.symm.trans h2.2))

theorem shell_one_image {U x : Finset α} {k : ℕ} (hx : x∈verts U k) :
    shell U k x 1 = (x.product (U\x)).image (swap x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyv,hxy⟩ := Finset.mem_filter.mp hy
    have hcard := (mem_verts.mp hx).2.trans (mem_verts.mp hyv).2.symm
    have hyx := (dist_symm hcard).symm.trans hxy
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hxy
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hyx
    have ha' := Finset.mem_sdiff.mp (show a∈x\y by rw [ha]; simp)
    have hb' := Finset.mem_sdiff.mp (show b∈y\x by rw [hb]; simp)
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha'.1,
      Finset.mem_sdiff.mpr ⟨(mem_verts.mp hyv).1 hb'.1,hb'.2⟩⟩,?_⟩
    ext c
    have haC : c∈x ∧ c∉y ↔ c=a := by simpa [Finset.mem_sdiff] using Finset.ext_iff.mp ha c
    have hbC : c∈y ∧ c∉x ↔ c=b := by simpa [Finset.mem_sdiff] using Finset.ext_iff.mp hb c
    simp only [swap,Finset.mem_insert,Finset.mem_erase]
    tauto
  · rintro hy
    obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp hy
    exact swap_mem hx hab

theorem shell_one_card {U x : Finset α} {k : ℕ} (hU : U.card=2*k) (hx : x∈verts U k) :
    (shell U k x 1).card=k^2 := by
  rw [shell_one_image hx,Finset.card_image_of_injOn swap_injective,Finset.product_eq_sprod,Finset.card_product,
    Finset.card_sdiff_of_subset (mem_verts.mp hx).1,(mem_verts.mp hx).2,hU]
  rw [show 2*k-k=k by omega,pow_two]

theorem swap_dist {x z : Finset α} {ab : α×α} (ha : ab.1∈x) (hb : ab.2∉x) :
    dist (swap x ab) z = (dist x z - if ab.1∉z then 1 else 0) + if ab.2∉z then 1 else 0 := by
  have hset : swap x ab \ z = if ab.2∈z then (x\z).erase ab.1 else insert ab.2 ((x\z).erase ab.1) := by
    by_cases h : ab.2∈z <;> ext c <;> simp [swap,h] <;> aesop
  rw [dist, hset]
  have he : ab.1∈x\z ↔ ab.1∉z := by simp [ha]
  by_cases h : ab.2∈z
  · simp [h,Finset.card_erase_eq_ite,dist,he]
    split_ifs <;> simp
  · simp [h,Finset.card_insert_of_notMem (fun hm => hb (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).1),
      Finset.card_erase_eq_ite,dist,he]
    split_ifs <;> simp

private theorem mem_ite_empty {β : Type*} (q : Prop) [Decidable q] (s : Finset β) (a : β) :
    a ∈ (if q then s else ∅) ↔ q ∧ a∈s := by split_ifs <;> simp [*]

theorem neighbour_count {U x z : Finset α} {k : ℕ} (hU : U.card=2*k)
    (hx : x∈verts U k) (hz : z∈verts U k) (j : ℕ) :
    ((shell U k x 1).filter (fun y=>dist y z=j)).card =
      (if dist x z=j+1 then (dist x z)^2 else 0) +
      (if dist x z=j then 2*dist x z*(k-dist x z) else 0) +
      (if dist x z+1=j then (k-dist x z)^2 else 0) := by
  classical
  let d := dist x z
  let D := x\z
  let I := x∩z
  let E := z\x
  let F := U\(x∪z)
  let p1 := if d=j+1 then D.product E else ∅
  let p2 := if d=j then D.product F else ∅
  let p3 := if d=j then I.product E else ∅
  let p4 := if d+1=j then I.product F else ∅
  have hd : D.card=d := rfl
  have hi : I.card=k-d := by have H := dist_inter x z; rw [(mem_verts.mp hx).2] at H; dsimp [I,d]; omega
  have he : E.card=d := dist_symm ((mem_verts.mp hz).2.trans (mem_verts.mp hx).2.symm)
  have hf : F.card=k-d := by
    rw [show F=U\(x∪z) from rfl,Finset.card_sdiff_of_subset (Finset.union_subset (mem_verts.mp hx).1 (mem_verts.mp hz).1),
      hU,union_card,(mem_verts.mp hz).2]
    dsimp [d]; omega
  let P := (x.product (U\x)).filter (fun ab=>dist (swap x ab) z=j)
  have hImage : (shell U k x 1).filter (fun y=>dist y z=j) = P.image (swap x) := by
    rw [shell_one_image hx]
    ext y
    simp only [P,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨ab,hab,rfl⟩,h⟩; exact ⟨ab,⟨hab,h⟩,rfl⟩
    · rintro ⟨ab,⟨hab,h⟩,rfl⟩; exact ⟨⟨ab,hab,rfl⟩,h⟩
  have hP : P = ((p1∪p2)∪p3)∪p4 := by
    ext ab
    constructor
    · intro hab
      obtain ⟨hab,hj⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hbU,hbn⟩ := Finset.mem_sdiff.mp hb
      have H := swap_dist (z:=z) ha hbn
      rw [hj] at H
      by_cases haZ : ab.1∈z <;> by_cases hbZ : ab.2∈z
      · have hdj : d=j := by simpa [d,haZ,hbZ] using H.symm
        simp [p1,p2,p3,p4,hdj,I,E,ha,hbn,haZ,hbZ]
      · have hdj : d+1=j := by simpa [d,haZ,hbZ] using H.symm
        simp [p4,hdj,I,F,ha,hbn,hbU,haZ,hbZ]
      · have hdpos : 0<d := Finset.card_pos.mpr ⟨ab.1,Finset.mem_sdiff.mpr ⟨ha,haZ⟩⟩
        have hdj : d=j+1 := by simp [←show d=dist x z from rfl,haZ,hbZ] at H; omega
        simp [p1,hdj,D,E,ha,hbn,haZ,hbZ]
      · have hdpos : 0<d := Finset.card_pos.mpr ⟨ab.1,Finset.mem_sdiff.mpr ⟨ha,haZ⟩⟩
        have hdj : d=j := by simp [←show d=dist x z from rfl,haZ,hbZ] at H; omega
        simp [p1,p2,p3,p4,hdj,D,F,ha,hbn,hbU,haZ,hbZ]
    · intro hab
      simp only [Finset.mem_union, p1,p2,p3,p4,mem_ite_empty,Finset.product_eq_sprod,Finset.mem_product,
        D,I,E,F,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union] at hab
      rcases hab with ((⟨hdj,⟨ha,haZ⟩,hbZ,hbn⟩|⟨hdj,⟨ha,haZ⟩,hbU,hbNZ⟩)|⟨hdj,⟨ha,haZ⟩,hbZ,hbn⟩)|⟨hdj,⟨ha,haZ⟩,hbU,hbNZ⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_sdiff.mpr ⟨(mem_verts.mp hz).1 hbZ,hbn⟩⟩,?_⟩
        rw [swap_dist ha hbn]; simp [haZ,hbZ,←show d=dist x z from rfl,hdj]
      · have hbn : ab.2∉x := fun h=>hbNZ (Or.inl h)
        have hbZ : ab.2∉z := fun h=>hbNZ (Or.inr h)
        have hdpos : 0<d := Finset.card_pos.mpr ⟨ab.1,Finset.mem_sdiff.mpr ⟨ha,haZ⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_sdiff.mpr ⟨hbU,hbn⟩⟩,?_⟩
        rw [swap_dist ha hbn]; simp [haZ,hbZ,←show d=dist x z from rfl]; omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_sdiff.mpr ⟨(mem_verts.mp hz).1 hbZ,hbn⟩⟩,?_⟩
        rw [swap_dist ha hbn]; simp [haZ,hbZ,←show d=dist x z from rfl,hdj]
      · have hbn : ab.2∉x := fun h=>hbNZ (Or.inl h)
        have hbZ : ab.2∉z := fun h=>hbNZ (Or.inr h)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_sdiff.mpr ⟨hbU,hbn⟩⟩,?_⟩
        rw [swap_dist ha hbn]; simp [haZ,hbZ,←show d=dist x z from rfl,hdj]
  have hPs : P⊆x.product (U\x) := Finset.filter_subset _ _
  rw [hImage,Finset.card_image_of_injOn (swap_injective.mono hPs),hP]
  have h12 : Disjoint p1 p2 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [p1,p2,mem_ite_empty,Finset.product_eq_sprod,Finset.mem_product] at h1 h2
    omega
  have h123 : Disjoint (p1∪p2) p3 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [p1,p2,p3,Finset.mem_union,mem_ite_empty,Finset.product_eq_sprod,Finset.mem_product,D,I,Finset.mem_sdiff,Finset.mem_inter] at h1 h2
    tauto
  have h1234 : Disjoint ((p1∪p2)∪p3) p4 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [p1,p2,p3,p4,Finset.mem_union,mem_ite_empty,Finset.product_eq_sprod,Finset.mem_product,D,I,E,F,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union] at h1 h2
    tauto
  rw [Finset.card_union_of_disjoint h1234,Finset.card_union_of_disjoint h123,Finset.card_union_of_disjoint h12]
  change p1.card+p2.card+p3.card+p4.card = _
  simp only [p1,p2,p3,p4,apply_ite Finset.card,Finset.card_empty,Finset.product_eq_sprod,Finset.card_product,hd,hi,he,hf]
  simp only [←show d=dist x z from rfl,pow_two]
  split_ifs <;> ring

end BalancedBeta
