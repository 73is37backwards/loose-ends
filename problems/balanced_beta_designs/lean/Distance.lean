module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def verts (U : Finset α) (m : ℕ) : Family α := U.powersetCard m

omit [DecidableEq α] in
theorem mem_verts {U : Finset α} {m : ℕ} {x : Finset α} :
    x ∈ verts U m ↔ x ⊆ U ∧ x.card = m := by simp [verts,Finset.mem_powersetCard]

def dist (x y : Finset α) : ℕ := (x \ y).card

theorem dist_symm {x y : Finset α} (h : x.card = y.card) : dist x y = dist y x :=
  Finset.card_sdiff_eq_card_sdiff_iff.mpr h

theorem dist_eq_zero {x y : Finset α} (h : x.card = y.card) : dist x y = 0 ↔ x = y := by
  constructor
  · intro h0
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    have he := Finset.card_eq_zero.mp h0
    simpa using (Finset.sdiff_eq_empty_iff_subset.mp he)
  · rintro rfl; simp [dist]

theorem dist_triangle (x y z : Finset α) : dist x z ≤ dist x y + dist y z := by
  have sub : x \ z ⊆ (x \ y) ∪ (y \ z) := by
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem dist_inter (x y : Finset α) : dist x y + (x∩y).card = x.card :=
  Finset.card_sdiff_add_card_inter x y

theorem union_card (x y : Finset α) : (x ∪ y).card = dist x y + y.card := by
  exact (Finset.card_sdiff_add_card x y).symm

theorem extend_subset {x U : Finset α} {m : ℕ} (h : x ⊆ U) (hlo : x.card ≤ m)
    (hhi : m ≤ U.card) : ∃ z ∈ verts U m, x ⊆ z := by
  have hcard : m - x.card ≤ (U \ x).card := by
    rw [Finset.card_sdiff_of_subset h]; omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hcard
  have hdis : Disjoint x t := by
    rw [Finset.disjoint_left]
    intro a ha hat
    exact (Finset.mem_sdiff.mp (ht hat)).2 ha
  refine ⟨x ∪ t, mem_verts.mpr ⟨Finset.union_subset h (ht.trans Finset.sdiff_subset), ?_⟩,
    Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdis, htc]; omega

theorem swap_towards {U : Finset α} {m : ℕ} {x y : Finset α}
    (hx : x∈verts U m) (hy : y∈verts U m) (hne : x ≠ y) :
    ∃ z∈verts U m, dist x z = 1 ∧ dist z y + 1 = dist x y := by
  have hcard := (mem_verts.mp hx).2.trans (mem_verts.mp hy).2.symm
  have hpos : 0 < dist x y := Nat.pos_of_ne_zero (fun hz => hne ((dist_eq_zero hcard).mp hz))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0<dist y x by rwa [←dist_symm hcard])
  have ha1 := (Finset.mem_sdiff.mp ha).1
  have ha2 := (Finset.mem_sdiff.mp ha).2
  have hb1 := (Finset.mem_sdiff.mp hb).1
  have hb2 := (Finset.mem_sdiff.mp hb).2
  let z := insert b (x.erase a)
  have hneab : a ≠ b := fun he => hb2 (he ▸ ha1)
  refine ⟨z, mem_verts.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp [z]
    exact Finset.insert_subset_iff.mpr ⟨(mem_verts.mp hy).1 hb1,
      (Finset.erase_subset a x).trans (mem_verts.mp hx).1⟩
  · dsimp [z]
    rw [Finset.card_insert_of_notMem (fun hb => hb2 (Finset.mem_erase.mp hb).2),
      Finset.card_erase_of_mem ha1, (mem_verts.mp hx).2]
    have := Finset.card_pos.mpr ⟨a,ha1⟩; rw [(mem_verts.mp hx).2] at this; omega
  · have hs : x \ z = {a} := by
      ext c
      simp [z, Finset.mem_sdiff]
      constructor <;> aesop
    simp [dist, hs]
  · have hs : z \ y = (x \ y).erase a := by
      ext c
      simp [z, Finset.mem_sdiff]
      constructor <;> aesop
    simp only [dist, hs, Finset.card_erase_add_one ha]

/-- An exact walk in the disjointness graph on m-subsets of U. -/
def Walk (U : Finset α) (m : ℕ) : ℕ → Finset α → Finset α → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z∈verts U m, Disjoint x z ∧ Walk U m n z y

theorem common_neighbour {U : Finset α} {m : ℕ} (hU : U.card = 2*m+1)
    {x y : Finset α} (hx : x∈verts U m) (hy : y∈verts U m) :
    (∃ z∈verts U m, Disjoint x z ∧ Disjoint z y) ↔ dist x y ≤ 1 := by
  have hxu := (mem_verts.mp hx).1
  have hyu := (mem_verts.mp hy).1
  have hsub : x ∪ y ⊆ U := Finset.union_subset hxu hyu
  have hcap : (U \ (x ∪ y)).card = 2*m+1-(dist x y+m) := by
    rw [Finset.card_sdiff_of_subset hsub, hU, union_card, (mem_verts.mp hy).2]
  have hdi (z : Finset α) (hzu : z⊆U) :
      z⊆U\(x∪y) ↔ Disjoint x z ∧ Disjoint z y := by
    rw [Finset.subset_sdiff, Finset.disjoint_union_right, disjoint_comm (a:=z) (b:=x)]
    tauto
  constructor
  · rintro ⟨z,hz,h1,h2⟩
    have hc := Finset.card_le_card ((hdi z (mem_verts.mp hz).1).2 ⟨h1,h2⟩)
    rw [(mem_verts.mp hz).2,hcap] at hc
    have hb := Finset.card_le_card hsub
    rw [union_card,(mem_verts.mp hy).2,hU] at hb
    omega
  · intro hl
    have hcard : m ≤ (U \ (x∪y)).card := by rw [hcap]; omega
    obtain ⟨z,hz,hzc⟩ := Finset.exists_subset_card_eq hcard
    have hzu := hz.trans Finset.sdiff_subset
    exact ⟨z,mem_verts.mpr ⟨hzu,hzc⟩,(hdi z hzu).1 hz⟩

theorem walk_even {U : Finset α} {m : ℕ} (hU : U.card = 2*m+1)
    (s : ℕ) {x y : Finset α} (hx : x∈verts U m) (hy : y∈verts U m) :
    Walk U m (2*s) x y ↔ dist x y ≤ s := by
  induction s generalizing x y with
  | zero =>
    simpa [Walk, Nat.le_zero] using (dist_eq_zero ((mem_verts.mp hx).2.trans (mem_verts.mp hy).2.symm)).symm
  | succ s ih =>
    have hlen : 2*(s+1) = 2*s+1+1 := by omega
    rw [hlen]
    change (∃ z∈verts U m, Disjoint x z ∧ ∃ w∈verts U m, Disjoint z w ∧ Walk U m (2*s) w y) ↔ _
    constructor
    · rintro ⟨z,hz,hxz,w,hw,hzw,hwyp⟩
      have h1 := (common_neighbour hU hx hw).mp ⟨z,hz,hxz,hzw⟩
      have h2 := (ih hw hy).mp hwyp
      have := dist_triangle x w y
      omega
    · intro hd
      have hex : ∃ w∈verts U m, dist x w ≤ 1 ∧ dist w y ≤ s := by
        by_cases he : x=y
        · exact ⟨x,hx,by simp [dist],by simp [he,dist]⟩
        · obtain ⟨w,hw,hxw,hwy⟩ := swap_towards hx hy he
          exact ⟨w,hw,by omega,by omega⟩
      obtain ⟨w,hw,hxw,hwy⟩ := hex
      obtain ⟨z,hz,hxz,hzw⟩ := (common_neighbour hU hx hw).mpr hxw
      exact ⟨z,hz,hxz,w,hw,hzw,(ih hw hy).mpr hwy⟩

theorem walk_odd {U : Finset α} {m : ℕ} (hU : U.card = 2*m+1)
    (s : ℕ) {x y : Finset α} (hx : x∈verts U m) (hy : y∈verts U m) :
    Walk U m (2*s+1) x y ↔ (x∩y).card ≤ s := by
  change (∃ z∈verts U m, Disjoint x z ∧ Walk U m (2*s) z y) ↔ _
  constructor
  · rintro ⟨z,hz,hxz,hw⟩
    have h := (walk_even hU s hz hy).mp hw
    have hsub : x∩y ⊆ y\z := by
      intro a ha
      simp only [Finset.mem_inter,Finset.mem_sdiff] at *
      exact ⟨ha.2,fun haz => Finset.disjoint_left.mp hxz ha.1 haz⟩
    exact (Finset.card_le_card hsub).trans ((dist_symm ((mem_verts.mp hy).2.trans (mem_verts.mp hz).2.symm)).trans_le h)
  · intro h
    have hsub : y\x ⊆ U\x := by
      intro a ha
      simp only [Finset.mem_sdiff] at *
      exact ⟨(mem_verts.mp hy).1 ha.1,ha.2⟩
    have hlo := Finset.card_le_card (show y\x⊆y from Finset.sdiff_subset)
    rw [(mem_verts.mp hy).2] at hlo
    have hhi : m ≤ (U\x).card := by
      rw [Finset.card_sdiff_of_subset (mem_verts.mp hx).1,hU,(mem_verts.mp hx).2]; omega
    obtain ⟨z,hz,hys⟩ := extend_subset hsub hlo hhi
    have hzu : z⊆U\x := (mem_verts.mp hz).1
    have hzc : z.card=m := (mem_verts.mp hz).2
    have hxz : Disjoint x z := by
      rw [Finset.disjoint_left]
      intro a ha haz; exact (Finset.mem_sdiff.mp (hzu haz)).2 ha
    have hz' : z∈verts U m := mem_verts.mpr ⟨hzu.trans Finset.sdiff_subset,hzc⟩
    have hsub' : y\z ⊆ x∩y := by
      intro a ha
      simp only [Finset.mem_sdiff,Finset.mem_inter] at *
      exact ⟨by_contra (fun hn => ha.2 (hys (Finset.mem_sdiff.mpr ⟨ha.1,hn⟩))),ha.1⟩
    have hd : dist y z ≤ s := (Finset.card_le_card hsub').trans h
    exact ⟨z,hz',hxz,(walk_even hU s hz' hy).mpr (by rwa [dist_symm (hzc.trans (mem_verts.mp hy).2.symm)])⟩

def NearOdd (U : Finset α) (m R : ℕ) (x y : Finset α) : Prop :=
  ∃ n ≤ 2*R-1, Walk U m n x y

theorem near_odd_iff {U : Finset α} {m R : ℕ} (hU : U.card=2*m+1) (hR : 0<R)
    {x y : Finset α} (hx : x∈verts U m) (hy : y∈verts U m) :
    NearOdd U m R x y ↔ dist x y < R ∨ (x∩y).card < R := by
  constructor
  · rintro ⟨n,hn,hw⟩
    by_cases he : n%2=0
    · have hlen : n = 2*(n/2) := by omega
      rw [hlen] at hw
      have := (walk_even hU (n/2) hx hy).mp hw
      exact Or.inl (by omega)
    · have hlen : n=2*(n/2)+1 := by omega
      rw [hlen] at hw
      have := (walk_odd hU (n/2) hx hy).mp hw
      exact Or.inr (by omega)
  · rintro (h|h)
    · exact ⟨2*(R-1),by omega,(walk_even hU (R-1) hx hy).mpr (by omega)⟩
    · exact ⟨2*(R-1)+1,by omega,(walk_odd hU (R-1) hx hy).mpr (by omega)⟩

end BalancedBeta
