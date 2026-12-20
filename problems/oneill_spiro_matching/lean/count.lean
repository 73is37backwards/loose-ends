module

public import problems.oneill_spiro_matching.lean.widths
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-! Exact omitted-gap counting in a cyclic window family. -/

@[expose] public section


open scoped BigOperators
namespace GeometricMatchingCount

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def cw {n : ℕ} (a b : Fin n) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

theorem cw_lt {n : ℕ} (a b : Fin n) : cw a b < n := by
  have ha := a.isLt
  have hb := b.isLt
  unfold cw
  split <;> omega

theorem cw_eq_zero {n : ℕ} (a b : Fin n) : cw a b = 0 ↔ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  rw [← Fin.val_inj]
  unfold cw
  split <;> omega

theorem cw_rebase {n : ℕ} (a b c : Fin n) :
    cw b c = if cw a b ≤ cw a c then cw a c - cw a b
      else n + cw a c - cw a b := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [cw]
  split_ifs <;> omega

def offset {n : ℕ} (a t : Fin n) : Fin n :=
  ⟨if a.val + t.val < n then a.val + t.val else a.val + t.val - n, by
    have ha := a.isLt
    have ht := t.isLt
    split <;> omega⟩

theorem cw_offset {n : ℕ} (a t : Fin n) : cw a (offset a t) = t.val := by
  have ha := a.isLt
  have ht := t.isLt
  simp only [offset, cw]
  split_ifs <;> omega

theorem offset_cw {n : ℕ} (a b : Fin n) : offset a ⟨cw a b, cw_lt a b⟩ = b := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [offset, cw]
  split_ifs <;> omega

def front {n : ℕ} (a : Fin n) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => 0 < cw a x ∧ cw a x ≤ d

def tail {n : ℕ} (a : Fin n) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => d < cw a x

@[simp] theorem mem_front {n : ℕ} {a x : Fin n} {d : ℕ} :
    x ∈ front a d ↔ 0 < cw a x ∧ cw a x ≤ d := by simp [front]

@[simp] theorem mem_tail {n : ℕ} {a x : Fin n} {d : ℕ} :
    x ∈ tail a d ↔ d < cw a x := by simp [tail]

theorem self_not_tail {n : ℕ} (a : Fin n) (d : ℕ) : a ∉ tail a d := by simp [cw]

theorem tail_card {n : ℕ} (a : Fin n) (d : ℕ) :
    (tail a d).card = n-d-1 := by
  have heq : (tail a d).card = (Finset.Ico (d+1) n).card := by
    refine Finset.card_bij (fun x _ => cw a x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_tail] at hx
      exact Finset.mem_Ico.mpr ⟨hx,cw_lt a x⟩
    · intro x hx y hy he
      have hh : (⟨cw a x,cw_lt a x⟩ : Fin n) = ⟨cw a y,cw_lt a y⟩ := Fin.ext he
      simpa only [offset_cw] using congrArg (offset a) hh
    · intro k hk
      obtain ⟨hk₀,hkn⟩ := Finset.mem_Ico.mp hk
      refine ⟨offset a ⟨k,hkn⟩, ?_, cw_offset _ _⟩
      rw [mem_tail, cw_offset]
      change d < k
      omega
  rw [heq, Nat.card_Ico]
  omega

/-- All other selected vertices lie after the critical initial interval. -/
def marked {n : ℕ} (d : Fin n → ℕ) (A : Finset (Fin n)) (a : Fin n) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, x ≠ a → d a < cw a x

theorem fronts_disjoint {n : ℕ} {a b : Fin n} {da db : ℕ}
    (hab : da < cw a b) (hba : db < cw b a) :
    Disjoint (front a da) (front b db) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hxb
  have hx₀ := (mem_front.mp hx).1
  have hx₁ := (mem_front.mp hx).2
  have hxb₁ := (mem_front.mp hxb).2
  rw [cw_rebase a b x, ite_eq_right (by omega)] at hxb₁
  rw [cw_rebase a b a, (cw_eq_zero a a).mpr rfl, ite_eq_right (by omega)] at hba
  omega

theorem marked_unique {n h : ℕ} {C : Finset (Fin n)} {d : Fin n → ℕ}
    (hC : C.card < 2*h) (hd : ∀ a, h ≤ (C ∩ front a (d a)).card)
    {A : Finset (Fin n)} {a b : Fin n} (ha : marked d A a) (hb : marked d A b) : a = b := by
  by_contra hab
  have hdis := fronts_disjoint (ha.2 b hb.1 (Ne.symm hab)) (hb.2 a ha.1 hab)
  have hcdis : Disjoint (C ∩ front a (d a)) (C ∩ front b (d b)) := by
    exact hdis.mono Finset.inter_subset_right Finset.inter_subset_right
  have hc : ((C ∩ front a (d a)) ∪ (C ∩ front b (d b))).card ≤ C.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  rw [Finset.card_union_of_disjoint hcdis] at hc
  have hp := hd a
  have hq := hd b
  omega

/-- The bijection removes the uniquely marked point, leaving an arbitrary residual set. -/
theorem card_marked_subsets {n r h : ℕ} (hr : 0 < r)
    {C : Finset (Fin n)} {d : Fin n → ℕ}
    (hC : C.card < 2*h) (hd : ∀ a, h ≤ (C ∩ front a (d a)).card) :
    ((Finset.univ.powersetCard r).filter (fun A => ∃ a : Fin n, marked d A a)).card =
      ∑ a : Fin n, (n-d a-1).choose (r-1) := by
  classical
  let T : Finset ((a : Fin n) × Finset (Fin n)) :=
    Finset.univ.sigma fun a => (tail a (d a)).powersetCard (r-1)
  have ht : T.card = ∑ a : Fin n, (n-d a-1).choose (r-1) := by
    simp [T, Finset.card_sigma, Finset.card_powersetCard, tail_card]
  rw [← ht]
  symm
  refine Finset.card_bij (s := T) (fun p _ => insert p.1 p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hsub,hpc⟩ := Finset.mem_powersetCard.mp hp
    have hnot : p.1 ∉ p.2 := fun hh => self_not_tail _ _ (hsub hh)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hpc]
      omega
    · refine ⟨p.1,Finset.mem_insert_self _ _,?_⟩
      intro x hx hne
      exact mem_tail.mp (hsub (Finset.mem_insert.mp hx |>.resolve_left hne))
  · intro p hp q hq he
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_,hq⟩ := Finset.mem_sigma.mp hq
    have hs := (Finset.mem_powersetCard.mp hp).1
    have ht := (Finset.mem_powersetCard.mp hq).1
    have hm : marked d (insert p.1 p.2) p.1 := by
      exact ⟨Finset.mem_insert_self _ _,fun x hx hne =>
        mem_tail.mp (hs (Finset.mem_insert.mp hx |>.resolve_left hne))⟩
    have hm' : marked d (insert q.1 q.2) q.1 := by
      exact ⟨Finset.mem_insert_self _ _,fun x hx hne =>
        mem_tail.mp (ht (Finset.mem_insert.mp hx |>.resolve_left hne))⟩
    rw [← he] at hm'
    have hmark := marked_unique hC hd hm hm'
    have hpn : p.1 ∉ p.2 := fun hh => self_not_tail _ _ (hs hh)
    have hqn : q.1 ∉ q.2 := fun hh => self_not_tail _ _ (ht hh)
    have herr := congrArg (fun Z : Finset (Fin n) => Z.erase p.1) he
    have hqerr : (insert q.1 q.2).erase p.1 = q.2 := by
      rw [hmark, Finset.erase_insert hqn]
    rw [Finset.erase_insert hpn, hqerr] at herr
    cases p; cases q
    simp only at hmark herr
    subst hmark
    subst herr
    rfl
  · intro A hA
    obtain ⟨hA,⟨a,ha⟩⟩ := Finset.mem_filter.mp hA
    have hAc := (Finset.mem_powersetCard.mp hA).2
    refine ⟨⟨a, A.erase a⟩,?_,Finset.insert_erase ha.1⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨hne,hxA⟩ := Finset.mem_erase.mp hx
      exact mem_tail.mpr (ha.2 x hxA hne)
    · have h := Finset.card_erase_add_one ha.1
      change (A.erase a).card = r-1
      omega

theorem cw_inj {n : ℕ} (a : Fin n) : Function.Injective (cw a) := by
  intro x y he
  have hh : (⟨cw a x,cw_lt a x⟩ : Fin n) = ⟨cw a y,cw_lt a y⟩ := Fin.ext he
  simpa only [offset_cw] using congrArg (offset a) hh

def arc {n : ℕ} (u v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => cw u x ≤ cw u v

@[simp] theorem mem_arc {n : ℕ} {u v x : Fin n} :
    x ∈ arc u v ↔ cw u x ≤ cw u v := by simp [arc]

theorem arc_relative {n : ℕ} (a u v x : Fin n) (huv : cw a u ≤ cw a v) :
    x ∈ arc u v ↔ cw a u ≤ cw a x ∧ cw a x ≤ cw a v := by
  have hu := cw_lt a u
  have hv := cw_lt a v
  have hx := cw_lt a x
  rw [mem_arc, cw_rebase a u x, cw_rebase a u v, ite_eq_left huv]
  split <;> omega

/-- The selected point just before an unhit window marks exactly that omission. -/
theorem marked_iff_misses {n : ℕ} {ι : Type*} (L R : ι → Fin n) (d : Fin n → ℕ)
    (eligible : ∀ a, ∃ i, 0 < cw a (L i) ∧ cw a (L i) ≤ cw a (R i) ∧ cw a (R i) ≤ d a)
    (minimal : ∀ a i, 0 < cw a (L i) → cw a (L i) ≤ cw a (R i) → d a ≤ cw a (R i))
    {A : Finset (Fin n)} (hA : A.Nonempty) :
    (∃ a : Fin n, marked d A a) ↔ ∃ i, Disjoint A (arc (L i) (R i)) := by
  constructor
  · intro hm
    obtain ⟨a,ha,hm⟩ := hm
    obtain ⟨i,hi₀,hi₁,hi₂⟩ := eligible a
    refine ⟨i,Finset.disjoint_left.mpr ?_⟩
    intro x hx hxi
    obtain ⟨hx₀,hx₁⟩ := (arc_relative a (L i) (R i) x hi₁).mp hxi
    have hne : x ≠ a := by
      intro he
      subst x
      have hh := (cw_eq_zero a a).mpr rfl
      omega
    have hp := hm x hx hne
    omega
  · rintro ⟨i,hi⟩
    let V := A.image (cw (L i))
    have hV : V.Nonempty := hA.image _
    obtain ⟨a, haA, ha⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    have hU : cw (L i) (R i) < cw (L i) a := by
      by_contra! h
      exact (Finset.disjoint_left.mp hi haA) (mem_arc.mpr h)
    have hL : cw (L i) (L i) = 0 := (cw_eq_zero _ _).mpr rfl
    have ha_lt := cw_lt (L i) a
    have hxa : cw a (L i) = n - cw (L i) a := by
      rw [cw_rebase (L i), hL, ite_eq_right (by omega)]
      omega
    have hxr : cw a (R i) = n + cw (L i) (R i) - cw (L i) a := by
      rw [cw_rebase (L i), ite_eq_right (by omega)]
    have hmin : d a ≤ cw a (R i) := minimal a i (by omega) (by omega)
    refine ⟨a,haA,?_⟩
    intro x hx hne
    have hx_le : cw (L i) x ≤ cw (L i) a := by
      rw [ha]
      exact Finset.le_max' V _ (Finset.mem_image_of_mem _ hx)
    have hstrict : cw (L i) x < cw (L i) a := by
      exact lt_of_le_of_ne hx_le (fun he => hne (cw_inj _ he))
    have hX : cw (L i) (R i) < cw (L i) x := by
      by_contra! h
      exact (Finset.disjoint_left.mp hi hx) (mem_arc.mpr h)
    rw [cw_rebase (L i), ite_eq_right (by omega)]
    omega

def hittingFamily {n : ℕ} {ι : Type*} (L R : ι → Fin n) (r : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter (fun A => ∀ i, ¬Disjoint A (arc (L i) (R i)))

theorem card_hittingFamily {n r h : ℕ} {ι : Type*} (hr : 0 < r)
    (L R : ι → Fin n) {C : Finset (Fin n)} (d : Fin n → ℕ)
    (hC : C.card < 2*h) (hd : ∀ a, h ≤ (C ∩ front a (d a)).card)
    (eligible : ∀ a, ∃ i, 0 < cw a (L i) ∧ cw a (L i) ≤ cw a (R i) ∧ cw a (R i) ≤ d a)
    (minimal : ∀ a i, 0 < cw a (L i) → cw a (L i) ≤ cw a (R i) → d a ≤ cw a (R i)) :
    ((hittingFamily L R r).card : ℤ) =
      (n.choose r : ℤ) - ∑ a : Fin n, ((n-d a-1).choose (r-1) : ℤ) := by
  classical
  let All : Finset (Finset (Fin n)) := Finset.univ.powersetCard r
  let Miss := All.filter (fun A => ∃ a : Fin n, marked d A a)
  have heq : hittingFamily L R r = All \ Miss := by
    ext A
    simp only [hittingFamily, All, Miss, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨ha,h⟩
      refine ⟨ha,fun ⟨_,hm⟩ => ?_⟩
      have hA : A.Nonempty := by
        apply Finset.card_pos.mp
        rw [(Finset.mem_powersetCard.mp ha).2]
        exact hr
      obtain ⟨i,hi⟩ := (marked_iff_misses L R d eligible minimal hA).mp hm
      exact h i hi
    · rintro ⟨ha,hh⟩
      refine ⟨ha,?_⟩
      have hA : A.Nonempty := by
        apply Finset.card_pos.mp
        rw [(Finset.mem_powersetCard.mp ha).2]
        exact hr
      intro i hi
      exact hh ⟨ha,(marked_iff_misses L R d eligible minimal hA).mpr ⟨i,hi⟩⟩
  have hMs : Miss ⊆ All := Finset.filter_subset _ _
  have hm := card_marked_subsets hr hC hd
  change Miss.card = _ at hm
  have ha : All.card = n.choose r := by simp [All,Finset.card_powersetCard]
  rw [heq,Finset.card_sdiff,Finset.inter_eq_left.mpr hMs,Nat.cast_sub (Finset.card_le_card hMs),ha,hm]
  push_cast
  rfl

section OrderedCore
open ConvexMatching
variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : Fin m ↪o Fin n)

abbrev E (i : ℤ) := liftOrderedCore hm e i

include hn

private theorem E_lt {a b : ℤ} (hab : a < b) : E hm e a < E hm e b :=
  liftOrderedCore_mono hm hn e e.strictMono a b hab

private theorem E_le {a b : ℤ} (hab : a ≤ b) : E hm e a ≤ E hm e b := by
  rcases lt_or_eq_of_le hab with h|h
  · exact (E_lt hm hn e h).le
  · rw [h]

omit hn in
private theorem E_per (i : ℤ) : E hm e (i+m) = E hm e i+n :=
  liftOrderedCore_period hm e i

private theorem E_mod (i : ℤ) : zvertex hn (E hm e i) = coreVertex hm e i :=
  liftOrderedCore_mod hm hn e i

theorem exists_next (x : ℤ) :
    ∃ i : ℤ, E hm e (i-1) ≤ x ∧ x < E hm e i := by
  obtain ⟨i,hi,hx⟩ := cut_of_lift hm hn e (x+1)
  change E hm e (i-1) < x+1 at hi
  change x+1 ≤ E hm e i at hx
  exact ⟨i,by omega,by omega⟩

noncomputable def nextCore (x : ℤ) : ℤ := Classical.choose (exists_next hm hn e x)

theorem nextCore_spec (x : ℤ) : E hm e (nextCore hm hn e x-1) ≤ x ∧ x < E hm e (nextCore hm hn e x) :=
  Classical.choose_spec (exists_next hm hn e x)

theorem nextCore_unique {x k : ℤ} (h₁ : E hm e (k-1) ≤ x) (h₂ : x < E hm e k) :
    nextCore hm hn e x = k := by
  obtain ⟨hs₁,hs₂⟩ := nextCore_spec hm hn e x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hh | hh
  · have := E_le hm hn e (show nextCore hm hn e x ≤ k-1 by omega)
    omega
  · have := E_le hm hn e (show k ≤ nextCore hm hn e x-1 by omega)
    omega

theorem nextCore_period (x : ℤ) : nextCore hm hn e (x+n) = nextCore hm hn e x + m := by
  apply nextCore_unique hm hn e
  · rw [show nextCore hm hn e x+(m : ℤ)-1 = (nextCore hm hn e x-1)+m by omega,E_per]
    have := (nextCore_spec hm hn e x).1
    omega
  · rw [E_per]
    have := (nextCore_spec hm hn e x).2
    omega

def coreD (j x : ℤ) : ℕ := (E hm e (nextCore hm hn e x+j)-x).toNat

theorem coreD_period (j x : ℤ) : coreD hm hn e j (x+n) = coreD hm hn e j x := by
  unfold coreD
  rw [nextCore_period,show nextCore hm hn e x+(m : ℤ)+j = nextCore hm hn e x+j+m by omega,E_per]
  congr 1
  omega

theorem coreDist {i j : ℤ} (hj : 0 ≤ j) (hmj : j < m) :
    (cw (coreVertex hm e i) (coreVertex hm e (i+j)) : ℤ) = E hm e (i+j) - E hm e i := by
  have hh := E_le hm hn e (show i ≤ i+j by omega)
  have ht := E_lt hm hn e (show i+j < i+(m : ℤ) by omega)
  rw [E_per] at ht
  have h := zvertex_clockwise_coord hn (E hm e i) (E hm e (i+j)) hh ht
  rw [E_mod, E_mod] at h
  change _ + (cw (coreVertex hm e i) (coreVertex hm e (i+j)) : ℤ) = _ at h
  omega

theorem next_coords {a : Fin n} {j z : ℤ} (_hj : 0 ≤ j) (hmj : j+1 < m)
    (lo : nextCore hm hn e a.val ≤ z) (hi : z ≤ nextCore hm hn e a.val+j) :
    0 < (cw a (coreVertex hm e z) : ℤ) ∧
    (cw a (coreVertex hm e z) : ℤ) = E hm e z-a.val ∧
    cw a (coreVertex hm e z) ≤ coreD hm hn e j a.val := by
  obtain ⟨hs₁,hs₂⟩ := nextCore_spec hm hn e a.val
  have hl := E_le hm hn e lo
  have hh := E_le hm hn e hi
  have ht := E_lt hm hn e (show nextCore hm hn e a.val+j < (nextCore hm hn e a.val-1)+(m : ℤ) by omega)
  rw [E_per] at ht
  have h := zvertex_clockwise_coord hn a.val (E hm e z) (by omega) (by omega)
  rw [zvertex_of_val,E_mod] at h
  change (a.val : ℤ) + (cw a (coreVertex hm e z) : ℤ) = E hm e z at h
  unfold coreD
  omega

theorem coreD_exact {j : ℤ} (hj : 0 ≤ j) (hmj : j+1 < m) (a : Fin n) :
    cw a (coreVertex hm e (nextCore hm hn e a.val+j)) = coreD hm hn e j a.val := by
  have h := (next_coords hm hn e hj hmj (a := a)
    (z := nextCore hm hn e a.val+j) (by omega) (by omega)).2.1
  unfold coreD
  omega

theorem core_eligible {j : ℤ} (hj : 0 ≤ j) (hmj : j+1 < m) (a : Fin n) :
    ∃ i : ℤ, 0 < cw a (coreVertex hm e i) ∧
      cw a (coreVertex hm e i) ≤ cw a (coreVertex hm e (i+j)) ∧
      cw a (coreVertex hm e (i+j)) ≤ coreD hm hn e j a.val := by
  let i := nextCore hm hn e a.val
  have hi := next_coords hm hn e hj hmj (a := a) (z := i) le_rfl (by dsimp [i]; omega)
  have hz := coreD_exact hm hn e hj hmj a
  change cw a (coreVertex hm e (i+j)) = _ at hz
  refine ⟨i,by omega,?_,hz.le⟩
  rw [hz]; exact hi.2.2

theorem core_minimal {j : ℤ} (hj : 0 ≤ j) (hmj : j+1 < m) (a : Fin n) (i : ℤ)
    (hl : 0 < cw a (coreVertex hm e i))
    (hr : cw a (coreVertex hm e i) ≤ cw a (coreVertex hm e (i+j))) :
    coreD hm hn e j a.val ≤ cw a (coreVertex hm e (i+j)) := by
  let x := (a.val : ℤ) + cw a (coreVertex hm e i)
  have ha := zvertex_advance hn a.val (coreVertex hm e i)
  rw [zvertex_of_val] at ha
  change zvertex hn x = coreVertex hm e i at ha
  obtain ⟨k,hk⟩ := (liftOrderedCore_range hm hn e x).mpr ⟨zvertex hm i,ha.symm⟩
  change E hm e k = x at hk
  have he : coreVertex hm e k = coreVertex hm e i := by
    rw [← E_mod hm hn e k,hk,ha]
  have hz : zvertex hm k = zvertex hm i := e.injective he
  have hmod := zvertex_inject_mod hm hz
  have hend : coreVertex hm e (k+j) = coreVertex hm e (i+j) := by
    apply coreVertex_modEq hm e
    rw [Int.add_emod k,Int.add_emod i,hmod]
  obtain ⟨hs₁,hs₂⟩ := nextCore_spec hm hn e a.val
  have hnk : nextCore hm hn e a.val ≤ k := by
    by_contra! h
    have := E_le hm hn e (show k ≤ nextCore hm hn e a.val-1 by omega)
    unfold x at hk
    omega
  have hh := coreDist hm hn e (i := k) hj (by omega : j < m)
  rw [he,hend,cw_rebase a,ite_eq_left hr] at hh
  have ht := E_le hm hn e (show nextCore hm hn e a.val+j ≤ k+j by omega)
  unfold coreD x at *
  omega

omit hn hm in
def support : Finset (Fin n) := Finset.univ.map e.toEmbedding

omit hn hm in
@[simp] theorem support_card : (support e).card = m := by
  simp [support]

theorem core_mass {j : ℤ} (hj : 0 ≤ j) (hmj : j+1 < m) (a : Fin n) :
    j.toNat+1 ≤ ((support e) ∩ front a (coreD hm hn e j a.val)).card := by
  let i := nextCore hm hn e a.val
  let f : Fin (j.toNat+1) → Fin n := fun q => coreVertex hm e (i+q.val)
  have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  have hf : Function.Injective f := by
    intro q q' he
    have he' : zvertex hm (i+q.val) = zvertex hm (i+q'.val) := e.injective he
    have hh := zvertex_inject_mod hm he'
    have hq := q.isLt
    have hq' := q'.isLt
    have hqm : (q.val : ℤ) < m := by omega
    have hq'm : (q'.val : ℤ) < m := by omega
    have he'' : ((q.val : ℤ) % (m : ℤ)) = ((q'.val : ℤ) % (m : ℤ)) := by
      calc
        _ = ((i+q.val)-i) % (m : ℤ) := by congr 1; omega
        _ = ((i+q'.val)-i) % (m : ℤ) := by rw [Int.sub_emod (i+q.val),Int.sub_emod (i+q'.val),hh]
        _ = _ := by congr 1; omega
    rw [Int.emod_eq_of_lt (by omega) hqm,Int.emod_eq_of_lt (by omega) hq'm] at he''
    exact Fin.ext (by omega)
  let F : Finset (Fin n) := Finset.univ.map ⟨f,hf⟩
  have hc : F.card = j.toNat+1 := by simp [F]
  rw [← hc]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hu
  have hq := q.isLt
  have hp := next_coords hm hn e hj hmj (a := a) (z := i+q.val)
    (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hpos : 0 < cw a (coreVertex hm e (i+q.val)) := by
    have := hp.1; omega
  refine Finset.mem_inter.mpr ⟨?_,mem_front.mpr ⟨hpos,hp.2.2⟩⟩
  exact Finset.mem_map.mpr ⟨zvertex hm (i+q.val),Finset.mem_univ _,rfl⟩

theorem card_windowFamily_vertex_sum {r : ℕ} {j : ℤ} (hr : 0 < r)
    (hj : 0 < j) (hmj : (m : ℤ) = 2*j+1) :
    ((windowFamily hm e j r).card : ℤ) =
      (n.choose r : ℤ) - ∑ a : Fin n, ((n-coreD hm hn e j a.val-1).choose (r-1) : ℤ) := by
  have heq : windowFamily hm e j r =
      hittingFamily (fun i : ℤ => coreVertex hm e i) (fun i => coreVertex hm e (i+j)) r := by
    ext A
    simp [windowFamily_mem,hittingFamily,Finset.mem_powersetCard,HitsWindows,coreWindow,
      arc,ConvexMatching.arcCC,cw,ConvexMatching.cw]
  rw [heq]
  apply card_hittingFamily hr _ _ (C := support e) (h := j.toNat+1)
  · rw [support_card]
    omega
  · exact core_mass hm hn e (by omega) (by omega)
  · exact core_eligible hm hn e (by omega) (by omega)
  · exact core_minimal hm hn e (by omega) (by omega)

omit hn in
private theorem sum_int_block (f : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    (∑ x ∈ Finset.Ico a b, f x) = ∑ q ∈ Finset.range (b-a).toNat, f (a+q) := by
  refine Finset.sum_bij (fun x _ => (x-a).toNat) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
    rw [Finset.mem_range]
    omega
  · intro x hx y hy he
    have hl := (Finset.mem_Ico.mp hx).1
    have hu := (Finset.mem_Ico.mp hy).1
    omega
  · intro q hq
    have hq' := Finset.mem_range.mp hq
    refine ⟨a+q,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro x hx
    have hl := (Finset.mem_Ico.mp hx).1
    congr 1
    omega

private theorem sum_core_blocks (f : ℤ → ℤ) (k : ℕ) :
    (∑ x ∈ Finset.Ico (E hm e 0) (E hm e k), f x) =
      ∑ i ∈ Finset.range k, ∑ x ∈ Finset.Ico (E hm e i) (E hm e ((i : ℤ)+1)), f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,← ih]
    rw [← Finset.Ico_union_Ico_eq_Ico
      (E_le hm hn e (show (0 : ℤ) ≤ k by omega))
      (E_le hm hn e (show (k : ℤ) ≤ (k : ℤ)+1 by omega)),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]

omit hn in
private theorem choose_block (b w r : ℕ) (hr : 0 < r) :
    (∑ q ∈ Finset.range w, ((b+q).choose (r-1) : ℤ)) =
      ((b+w).choose r : ℤ) - (b.choose r : ℤ) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ,ih]
    have h := Nat.choose_succ_succ (b+w) (r-1)
    rw [show (r-1).succ = r by omega] at h
    change (b+w+1).choose r = (b+w).choose (r-1) + (b+w).choose r at h
    rw [← Nat.add_assoc]
    omega

omit hn in
def windowSpan (j i : ℤ) : ℕ := (E hm e (i+j)-E hm e i).toNat

omit hn in
theorem windowSpan_period (j i : ℤ) : windowSpan hm e j (i+m) = windowSpan hm e j i := by
  unfold windowSpan
  rw [show i+(m : ℤ)+j=i+j+m by omega,E_per,E_per]
  congr 1
  omega

private theorem windowSpan_val (j i : ℤ) (hj : 0 < j) (hmj : j < m) :
    0 < windowSpan hm e j i ∧ windowSpan hm e j i < n ∧
      (windowSpan hm e j i : ℤ) = E hm e (i+j)-E hm e i := by
  have ht := E_lt hm hn e (show i+j < i+(m : ℤ) by omega)
  rw [E_per] at ht
  have hl := E_lt hm hn e (show i < i+j by omega)
  unfold windowSpan
  omega

omit hn in
private theorem E_zero (hm : 0 < m) (e : Fin m ↪o Fin n) :
    E hm e 0 = (e (zvertex hm 0)).val := by
  simp [E,liftOrderedCore]

private theorem d_representative {j t : ℤ} (h₀ : 0 ≤ t) (h₂ : t < 2*(n : ℤ)) :
    coreD hm hn e j (zvertex hn t).val = coreD hm hn e j t := by
  rw [zvertex_val_cast]
  by_cases ht : t < n
  · rw [Int.emod_eq_of_lt h₀ ht]
  · have he : t % (n : ℤ) = t-n := by
      nth_rw 1 [show t = (t-n)+(n : ℤ) by omega]
      rw [Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he,← coreD_period hm hn e j (t-n)]
    congr 1
    omega

private theorem d_sum_turn (j : ℤ) (r : ℕ) :
    (∑ a : Fin n, ((n-coreD hm hn e j a.val-1).choose (r-1) : ℤ)) =
      ∑ x ∈ Finset.Ico (E hm e 0) (E hm e 0+n),
        ((n-coreD hm hn e j x-1).choose (r-1) : ℤ) := by
  symm
  refine Finset.sum_bij (fun x _ => zvertex hn x) ?_ ?_ ?_ ?_
  · simp
  · intro x hx y hy he
    obtain ⟨hx₀,hx₁⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hy₀,hy₁⟩ := Finset.mem_Ico.mp hy
    have hcx := zvertex_clockwise_coord hn (E hm e 0) x hx₀ hx₁
    have hcy := zvertex_clockwise_coord hn (E hm e 0) y hy₀ hy₁
    rw [he] at hcx
    omega
  · intro a ha
    let x := E hm e 0 + ConvexMatching.cw (zvertex hn (E hm e 0)) a
    have h := ConvexMatching.cw_lt (zvertex hn (E hm e 0)) a
    refine ⟨x,Finset.mem_Ico.mpr ⟨?_,?_⟩,zvertex_advance hn (E hm e 0) a⟩
    · dsimp [x]
      omega
    · dsimp [x]
      omega
  · intro x hx
    obtain ⟨hx₀,hx₁⟩ := Finset.mem_Ico.mp hx
    have h0 := E_zero hm e
    have hlt := (e (zvertex hm 0)).isLt
    rw [d_representative hm hn e (by omega : 0 ≤ x) (by omega : x < 2*(n : ℤ))]

private theorem d_sum_block {j : ℤ} (hj : 0 < j) (hmj : (m : ℤ) = 2*j+1)
    (i : ℤ) (r : ℕ) (hr : 0 < r) :
    (∑ x ∈ Finset.Ico (E hm e i) (E hm e (i+1)), ((n-coreD hm hn e j x-1).choose (r-1) : ℤ)) =
      ((n-windowSpan hm e j (i+1)-1).choose r : ℤ) -
      ((windowSpan hm e j (i+j+1)-1).choose r : ℤ) := by
  let w := (E hm e (i+1)-E hm e i).toNat
  let b := windowSpan hm e j (i+j+1)-1
  have hw := E_lt hm hn e (show i < i+1 by omega)
  have hw₀ : (w : ℤ) = E hm e (i+1)-E hm e i := by
    unfold w
    omega
  obtain ⟨hb₀,hbt,hbc⟩ := windowSpan_val hm hn e j (i+j+1) hj (by omega)
  obtain ⟨_,hat,hac⟩ := windowSpan_val hm hn e j (i+1) hj (by omega)
  have hic : i+j+1+j = i+(m : ℤ) := by omega
  have hia : i+1+j = i+j+1 := by omega
  rw [hic,E_per] at hbc
  rw [hia] at hac
  have hb : (b : ℤ) = (n : ℤ)+E hm e i-E hm e (i+j+1)-1 := by
    unfold b
    omega
  have htot : b+w = n-windowSpan hm e j (i+1)-1 := by
    omega
  rw [sum_int_block _ hw.le,← htot,← choose_block b w r hr]
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hq' := Finset.mem_range.mp hq
  have hlo : E hm e ((i+1)-1) ≤ E hm e i+q := by
    rw [show i+1-1=i by omega]
    omega
  have hhi : E hm e i+q < E hm e (i+1) := by
    change q < w at hq'
    omega
  have hnext := nextCore_unique hm hn e hlo hhi
  have hA := E_le hm hn e (show i+1 ≤ i+j+1 by omega)
  have hE : E hm e (i+j+1) < E hm e i+n := by omega
  have hmarg : n-coreD hm hn e j (E hm e i+q)-1 = b+q := by
    unfold coreD
    rw [hnext,hia]
    omega
  rw [hmarg]

omit hn in
private theorem sum_shift_period {m : ℕ} (f : ℤ → ℤ) (per : ∀ i, f (i+m)=f i) (k : ℕ) :
    (∑ i ∈ Finset.range m, f ((i : ℤ)+k)) = ∑ i ∈ Finset.range m, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := Finset.sum_range_succ (fun i : ℕ => f ((i : ℤ)+k)) m
    have h₂ := Finset.sum_range_succ' (fun i : ℕ => f ((i : ℤ)+k)) m
    rw [h₂] at h₁
    have he : f ((m : ℤ)+k) = f k := by rw [add_comm,per]
    simp only [Nat.cast_zero,zero_add,he] at h₁
    rw [Nat.cast_succ,← ih]
    rw [show (∑ i ∈ Finset.range m, f ((i : ℤ) + (k+1))) =
        ∑ i ∈ Finset.range m, f (((i+1 : ℕ) : ℤ)+k) by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        omega]
    omega

theorem card_windowFamily_span_sum {r : ℕ} {j : ℤ} (hr : 0 < r)
    (hj : 0 < j) (hmj : (m : ℤ) = 2*j+1) :
    ((windowFamily hm e j r).card : ℤ) = (n.choose r : ℤ) +
      ∑ i ∈ Finset.range m, (((windowSpan hm e j i-1).choose r : ℤ) -
        ((n-windowSpan hm e j i-1).choose r : ℤ)) := by
  rw [card_windowFamily_vertex_sum hm hn e hr hj hmj, d_sum_turn hm hn e j r]
  rw [← E_per hm e 0,zero_add, sum_core_blocks hm hn e]
  have hsum : (∑ i ∈ Finset.range m,
      ∑ x ∈ Finset.Ico (E hm e i) (E hm e ((i : ℤ)+1)),
        ((n-coreD hm hn e j x-1).choose (r-1) : ℤ)) =
      ∑ i ∈ Finset.range m, (((n-windowSpan hm e j ((i : ℤ)+1)-1).choose r : ℤ) -
        ((windowSpan hm e j ((i : ℤ)+j+1)-1).choose r : ℤ)) := by
    exact Finset.sum_congr rfl (fun i _ => d_sum_block hm hn e hj hmj i r hr)
  rw [hsum,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  let f : ℤ → ℤ := fun i => ((windowSpan hm e j i-1).choose r : ℤ)
  let g : ℤ → ℤ := fun i => ((n-windowSpan hm e j i-1).choose r : ℤ)
  have hf := sum_shift_period (m := m) f (fun i => by simp [f,windowSpan_period]) (j+1).toNat
  have hg := sum_shift_period (m := m) g (fun i => by simp [g,windowSpan_period]) 1
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ j+1),f,g] at hf hg
  rw [show (∑ i ∈ Finset.range m, ((windowSpan hm e j ((i : ℤ)+j+1)-1).choose r : ℤ)) =
      ∑ i ∈ Finset.range m, ((windowSpan hm e j ((i : ℤ)+(j+1))-1).choose r : ℤ) by
      apply Finset.sum_congr rfl
      intro i hi
      rw [add_assoc]]
  norm_num at hg
  rw [hf,hg]
  omega

end OrderedCore

open ConvexMatching

theorem span_eq_width_sum {m n : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e : Fin m ↪o Fin n) (i j : ℤ) (hj : 0 ≤ j) :
    windowSpan hm e j i = ∑ k ∈ Finset.range j.toNat, widthAt hm e (i+(k : ℤ)) := by
  have hw := widthAt_sum hm hn large e i j.toNat
  rw [Int.toNat_of_nonneg hj] at hw
  simp only [windowSpan,E]
  omega

theorem profile_mass_eq_span {n r : Nat} (hn : 0 < n) (D : WindowData n r) (i : ℤ) :
    D.profile.mass i = windowSpan D.hm D.core D.j i := by
  have hm := D.odd_size
  have hj := D.j_pos
  rw [span_eq_width_sum D.hm hn (by omega) D.core i D.j (by omega)]
  unfold WidthCode.mass
  apply Finset.sum_congr rfl
  intro k hk
  exact widthAt_mod D.hm D.core (i+(k : ℤ))

theorem card_windowData_profile {n r : Nat} (hn : 0 < n) (hr : 0 < r) (D : WindowData n r) :
    (D.family.card : ℤ) = (n.choose r : ℤ) +
      ∑ i ∈ Finset.range D.m, (((D.profile.mass i-1).choose r : ℤ) -
        ((n-D.profile.mass i-1).choose r : ℤ)) := by
  unfold WindowData.family
  rw [card_windowFamily_span_sum D.hm hn D.core hr D.j_pos D.odd_size]
  simp only [profile_mass_eq_span hn D]


end
end GeometricMatchingCount
