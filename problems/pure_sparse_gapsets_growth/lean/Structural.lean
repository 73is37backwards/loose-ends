module

public import problems.pure_sparse_gapsets_growth.lean.Params
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq
public import Lean.Elab.Tactic.Omega

@[expose] public section


namespace GapsetGrowth

def IsGapset (G : Finset ℕ) : Prop :=
  0 ∉ G ∧ ∀ x y : ℕ, 0 < x → 0 < y → x+y ∈ G → x ∈ G ∨ y ∈ G

def Consecutive (G : Finset ℕ) (l r : ℕ) : Prop :=
  l ∈ G ∧ r ∈ G ∧ l < r ∧ ∀ x ∈ G, ¬ (l < x ∧ x < r)

def MaxGap (G : Finset ℕ) (k : ℕ) : Prop :=
  (∃ l r, Consecutive G l r ∧ r = l+k) ∧
  ∀ l r, Consecutive G l r → r ≤ l+k

theorem nongap_add {G : Finset ℕ} (hG : IsGapset G) {x y : ℕ}
    (hx : x ∉ G) (hy : y ∉ G) : x+y ∉ G := by
  intro h
  by_cases h0 : x=0
  · subst x; exact hy (by simpa using h)
  by_cases h0' : y=0
  · subst y; exact hx (by simpa using h)
  exact (hG.2 x y (by omega) (by omega) h).elim hx hy

theorem nongap_mul {G : Finset ℕ} (hG : IsGapset G) {m : ℕ}
    (hm : m ∉ G) (a : ℕ) : a*m ∉ G := by
  induction a with
  | zero => simpa using hG.1
  | succ a ih => simpa [Nat.succ_mul] using nongap_add hG ih hm

theorem gap_le_double_card {G : Finset ℕ} (hG : IsGapset G) {z : ℕ}
    (hz : z ∈ G) : z ≤ 2*G.card-1 := by
  have hz0 : 0 < z := by
    by_contra h
    have he : z=0 := by omega
    exact hG.1 (he ▸ hz)
  let A := G.filter (fun x => x ≤ z)
  let B := (Finset.Icc 1 (z-1)).filter (fun x => x ∉ G)
  have hB : B.card ≤ A.card - 1 := by
    have hb : ∀ b ∈ B, z-b ∈ A.erase z := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hbI := Finset.mem_Icc.mp hb'.1
      have hs : b + (z-b) = z := by omega
      have h := hG.2 b (z-b) (by omega) (by omega) (by rw [hs]; exact hz)
      apply Finset.mem_erase.mpr
      refine ⟨by omega, Finset.mem_filter.mpr ⟨h.resolve_left hb'.2,by omega⟩⟩
    rw [← Finset.card_erase_of_mem (s:=A) (a:=z) (Finset.mem_filter.mpr ⟨hz, le_rfl⟩)]
    apply Finset.card_le_card_of_injOn (f := fun b => z-b) hb
    intro x hx y hy he
    have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    change z-x = z-y at he
    omega
  have hunion : Finset.Icc 1 z ⊆ A ∪ B := by
    intro x hx
    have hx' := Finset.mem_Icc.mp hx
    by_cases h : x ∈ G
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,hx'.2⟩))
    · have hne : x ≠ z := fun he => h (he.symm ▸ hz)
      apply Finset.mem_union.mpr; right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx'.1,by omega⟩,h⟩
  have hcard := Finset.card_le_card hunion
  have hc := Finset.card_union_le A B
  have hA := Finset.card_filter_le (s:=G) (p:=fun x => x≤z)
  rw [Nat.card_Icc] at hcard
  change A.card ≤ G.card at hA
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,le_rfl⟩⟩
  omega

end GapsetGrowth

namespace GapsetGrowth

/-- The cover condition at one positive element gives a linear lower bound on |L|. -/
theorem pair_cover_card {L : Finset ℕ} {v : ℕ} (hv : 0 < v) (hvL : v ∈ L)
    (hc : ∀ i j : ℕ, 0<i → 0<j → i+j=v → i ∈ L ∨ j ∈ L) :
    v+1 ≤ 2*L.card := by
  classical
  let B := Finset.Icc 1 (v/2)
  let f := fun i : ℕ => if i ∈ L then i else v-i
  have hf : ∀ i ∈ B, f i ∈ L.erase v := by
    intro i hi
    have hb := Finset.mem_Icc.mp hi
    have hsum : i+(v-i)=v := by omega
    have h := hc i (v-i) (by omega) (by omega) hsum
    apply Finset.mem_erase.mpr
    unfold f
    split_ifs with hL
    · exact ⟨by omega,hL⟩
    · exact ⟨by omega,h.resolve_left hL⟩
  have hinj : Set.InjOn f (↑B : Set ℕ) := by
    intro x hx y hy he
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    unfold f at he
    split_ifs at he <;> omega
  have hcard := Finset.card_le_card_of_injOn f hf hinj
  rw [Finset.card_erase_of_mem hvL] at hcard
  simp [B, Nat.card_Icc] at hcard
  have hLpos : 0<L.card := Finset.card_pos.mpr ⟨v,hvL⟩
  omega

end GapsetGrowth

namespace GapsetGrowth

lemma exists_pos_nongap (G : Finset ℕ) : ∃ n : ℕ, 0<n ∧ n ∉ G := by
  refine ⟨G.sup id+1,by omega,?_⟩
  intro h
  have hle : G.sup id+1 ≤ G.sup id := Finset.le_sup (f:=id) h
  omega

def multiplicity (G : Finset ℕ) : ℕ := Nat.find (exists_pos_nongap G)

lemma multiplicity_pos (G : Finset ℕ) : 0 < multiplicity G :=
  (Nat.find_spec (exists_pos_nongap G)).1

lemma multiplicity_nongap (G : Finset ℕ) : multiplicity G ∉ G :=
  (Nat.find_spec (exists_pos_nongap G)).2

lemma mem_of_lt_multiplicity {G : Finset ℕ} {x : ℕ}
    (hx : 0 < x) (hxm : x < multiplicity G) : x ∈ G := by
  by_contra hn
  exact (not_le_of_gt hxm) (Nat.find_min' (exists_pos_nongap G) ⟨hx,hn⟩)

lemma initial_subset (G : Finset ℕ) : Finset.Icc 1 (multiplicity G - 1) ⊆ G := by
  intro x hx
  have h := Finset.mem_Icc.mp hx
  exact mem_of_lt_multiplicity (by omega) (by omega)

lemma multiplicity_le_card_add_one (G : Finset ℕ) : multiplicity G ≤ G.card+1 := by
  have h := Finset.card_le_card (initial_subset G)
  rw [Nat.card_Icc] at h
  have := multiplicity_pos G
  omega

lemma consecutive_distance_le_multiplicity {G : Finset ℕ} (hG : IsGapset G)
    {l r : ℕ} (h : Consecutive G l r) : r ≤ l + multiplicity G := by
  let m := multiplicity G
  have hm : 0 < m := multiplicity_pos G
  by_contra hn
  have hrl : l+m < r := by omega
  let d := r-l-1
  let q := d/m
  let y := r-q*m
  have hdiv := Nat.mod_add_div d m
  have hmod := Nat.mod_lt d hm
  have hq : 0 < q := Nat.div_pos (by dsimp [d]; omega) hm
  have hmulpos : 0 < q*m := Nat.mul_pos hq hm
  have hy : l < y ∧ y < r := by
    change d % m + m*q = d at hdiv
    rw [Nat.mul_comm m q] at hdiv
    have hd : d=r-l-1 := rfl
    have hydef : y=r-q*m := rfl
    omega
  have hsum : q*m+y=r := by dsimp [y]; omega
  have hyng : y ∉ G := fun hmem => h.2.2.2 y hmem hy
  have hmng := nongap_mul hG (multiplicity_nongap G) q
  have hnG := nongap_add hG hmng hyng
  exact hnG (by rw [hsum]; exact h.2.1)

lemma maxGap_multiplicity {G : Finset ℕ} (hG : IsGapset G) {k : ℕ}
    (hk : MaxGap G k) : k ≤ multiplicity G := by
  obtain ⟨l,r,h,hEq⟩ := hk.1
  have := consecutive_distance_le_multiplicity hG h
  omega

lemma multiplicity_le_card {G : Finset ℕ} (_hG : IsGapset G) {k : ℕ}
    (hk : MaxGap G k) (hk2 : 1 < k) : multiplicity G ≤ G.card := by
  have h := multiplicity_le_card_add_one G
  by_contra hn
  have he : multiplicity G = G.card+1 := by omega
  have hsub := initial_subset G
  have hc : (Finset.Icc 1 (multiplicity G-1)).card=G.card := by
    rw [Nat.card_Icc,he]; omega
  have hEq := Finset.eq_of_subset_of_card_le hsub hc.ge
  obtain ⟨l,r,hr,her⟩ := hk.1
  have hl := hr.1
  have hr' := hr.2.1
  rw [← hEq] at hl hr'
  have hl' := Finset.mem_Icc.mp hl
  have hr'' := Finset.mem_Icc.mp hr'
  have hh : l+1 ∈ G := by
    rw [← hEq]; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  exact hr.2.2.2 (l+1) hh ⟨by omega,by omega⟩

end GapsetGrowth

namespace GapsetGrowth

lemma exists_last_maxGap {G : Finset ℕ} {k : ℕ} (hk : MaxGap G k) :
    ∃ l, Consecutive G l (l+k) ∧ ∀ x, Consecutive G x (x+k) → x ≤ l := by
  classical
  let E := G.filter (fun x => Consecutive G x (x+k))
  have he : E.Nonempty := by
    obtain ⟨l,r,h,hr⟩ := hk.1
    have hl := h.1
    rw [hr] at h
    exact ⟨l,Finset.mem_filter.mpr ⟨hl,h⟩⟩
  refine ⟨E.max' he,(Finset.mem_filter.mp (Finset.max'_mem E he)).2,?_⟩
  intro x hx
  exact Finset.le_max' E x (Finset.mem_filter.mpr ⟨hx.1,hx⟩)

lemma last_gap_bound {G : Finset ℕ} (hG : IsGapset G) {k l : ℕ}
    (hk : MaxGap G k) (hl : Consecutive G l (l+k))
    (hlast : ∀ x, Consecutive G x (x+k) → x≤l) :
    ∀ z ∈ G, z≤l+multiplicity G := by
  classical
  intro z hz
  let m := multiplicity G
  by_contra hn
  let A := G.filter (fun x => x ≤ l+m)
  let B := G.filter (fun x => l+m < x)
  have ha : A.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl.1,by omega⟩⟩
  have hb : B.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,by omega⟩⟩
  let s := A.max' ha
  let t := B.min' hb
  have hs := Finset.mem_filter.mp (Finset.max'_mem A ha)
  have ht := Finset.mem_filter.mp (Finset.min'_mem B hb)
  have hst : Consecutive G s t := by
    refine ⟨hs.1,ht.1,by omega,?_⟩
    intro x hx hbetween
    by_cases h : x≤l+m
    · have hle := Finset.le_max' A x (Finset.mem_filter.mpr ⟨hx,h⟩)
      change x≤s at hle
      omega
    · have hle := Finset.min'_le B x (Finset.mem_filter.mpr ⟨hx,by omega⟩)
      change t≤x at hle
      omega
  have hgap : l+m+k ≤ t := by
    by_contra h
    have hx : t-m ∉ G := by
      intro hm
      exact hl.2.2.2 (t-m) hm ⟨by omega,by omega⟩
    have he : m+(t-m)=t := by omega
    have hnG := nongap_add hG (multiplicity_nongap G) hx
    exact hnG (by rw [he]; exact ht.1)
  have hstmax := hk.2 s t hst
  have hstlast : Consecutive G s (s+k) := by
    have he : t=s+k := by omega
    simpa [← he] using hst
  have hsL := hlast s hstlast
  have hm := multiplicity_pos G
  dsimp [m] at *
  omega

end GapsetGrowth

namespace GapsetGrowth

lemma params_mem_iff {p : Param} {w : ℕ} : p ∈ params w ↔
    p.L ⊆ Finset.Icc 1 (2*w+2) ∧ p.H ⊆ Finset.Icc 1 (2*w+2) ∧
    p.C ⊆ Finset.Icc 1 (2*w+2) ∧ p.Valid ∧ p.weight=w := by
  classical
  unfold params
  simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_product,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨⟨L,H,C⟩,⟨hL,hH,hC⟩,he⟩,hv,hw⟩
    subst p
    exact ⟨hL,hH,hC,hv,hw⟩
  · rintro ⟨hL,hH,hC,hv,hw⟩
    exact ⟨⟨(p.L,p.H,p.C),⟨hL,hH,hC⟩,by cases p; rfl⟩,hv,hw⟩

lemma sup_mem_nat {A : Finset ℕ} (h : A.Nonempty) : A.sup id ∈ A := by
  have := Finset.sup_mem_of_nonempty (f:=id) h
  simpa using this

lemma sup_pos_of_nonempty {A : Finset ℕ} (h : A.Nonempty) (h0 : 0 ∉ A) :
    0 < A.sup id := by
  have hm := sup_mem_nat h
  by_contra hn
  have he : A.sup id=0 := by omega
  exact h0 (he ▸ hm)

lemma valid_v_le_u {p : Param} (hp : p.Valid) : p.v ≤ p.u := by
  unfold Param.v Param.u
  split_ifs with hH hL hC hL
  · have := sup_pos_of_nonempty hH hp.2.1
    omega
  · have := sup_pos_of_nonempty hH hp.2.1
    omega
  · have hm := Finset.min'_mem p.C hC
    have hl := hp.2.2.1 hm
    have hle := Finset.le_sup (f:=id) hl
    simp only [id_eq] at hle
    omega
  · exact False.elim (hL ⟨_,hp.2.2.1 (Finset.min'_mem p.C hC)⟩)
  all_goals exact False.elim (hp.2.2.2.1.elim hH hC)

lemma valid_a_le_weight {p : Param} : p.a ≤ p.weight := by
  unfold Param.weight; omega

lemma param_count_positive {p : Param} (hp : p.Valid) :
    0 < p.L.card+p.H.card+p.C.card := by
  rcases hp.2.2.2.1 with h|h
  · have := Finset.card_pos.mpr h; omega
  · have := Finset.card_pos.mpr h; omega

/-- The gapset construction from a parameter and its multiplicity. -/
def buildAt (m : ℕ) (p : Param) : Finset ℕ :=
  Finset.Icc 1 (m-1) ∪ p.L.image (fun z => m+z) ∪
  p.H.image (fun z => 2*m-z) ∪ p.C.image (fun z => 2*m+z)

def build (w : ℕ) (p : Param) : Finset ℕ := buildAt (4*w+4-p.a) p

lemma buildAt_mem_iff {p : Param} {m z : ℕ} : z ∈ buildAt m p ↔
    (1 ≤ z ∧ z ≤ m-1) ∨ (∃ i ∈ p.L, m+i=z) ∨
    (∃ i ∈ p.H, 2*m-i=z) ∨ (∃ i ∈ p.C, 2*m+i=z) := by
  unfold buildAt
  simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_image]
  rw [or_assoc,or_assoc]

lemma build_gapset {p : Param} {w : ℕ} (hp : p ∈ params w) : IsGapset (build w p) := by
  obtain ⟨hL,hH,hC,hval,hw⟩ := params_mem_iff.mp hp
  let m := 4*w+4-p.a
  have ha := valid_a_le_weight (p:=p)
  have hm : 3*w+4 ≤ m := by dsimp [m]; omega
  have hLb : ∀ i∈p.L, 1≤i ∧ i≤2*w+2 := fun i h => Finset.mem_Icc.mp (hL h)
  have hHb : ∀ i∈p.H, 1≤i ∧ i≤2*w+2 := fun i h => Finset.mem_Icc.mp (hH h)
  have hCb : ∀ i∈p.C, 1≤i ∧ i≤2*w+2 := fun i h => Finset.mem_Icc.mp (hC h)
  change IsGapset (buildAt m p)
  constructor
  · intro h
    rcases buildAt_mem_iff.mp h with h|⟨i,hi,he⟩|⟨i,hi,he⟩|⟨i,hi,he⟩
    · omega
    · have := hLb i hi; omega
    · have := hHb i hi; omega
    · have := hCb i hi; omega
  · intro x y hx hy hxy
    by_cases hxm : x<m
    · exact Or.inl (buildAt_mem_iff.mpr (Or.inl ⟨by omega,by omega⟩))
    by_cases hym : y<m
    · exact Or.inr (buildAt_mem_iff.mpr (Or.inl ⟨by omega,by omega⟩))
    rcases buildAt_mem_iff.mp hxy with h|⟨i,hi,he⟩|⟨i,hi,he⟩|⟨i,hi,he⟩
    · omega
    · have := hLb i hi; omega
    · have := hHb i hi; omega
    · have hib := hCb i hi
      have hcL := hval.2.2.1 hi
      by_cases hx0 : x=m
      · right
        exact buildAt_mem_iff.mpr (Or.inr (Or.inl ⟨i,hcL,by omega⟩))
      by_cases hy0 : y=m
      · left
        exact buildAt_mem_iff.mpr (Or.inr (Or.inl ⟨i,hcL,by omega⟩))
      have hc := hval.2.2.2.2 i hi (x-m) (y-m) (by omega) (by omega) (by omega)
      rcases hc with h|h
      · left; exact buildAt_mem_iff.mpr (Or.inr (Or.inl ⟨x-m,h,by omega⟩))
      · right; exact buildAt_mem_iff.mpr (Or.inr (Or.inl ⟨y-m,h,by omega⟩))

lemma build_multiplicity {p : Param} {w : ℕ} (hp : p ∈ params w) :
    multiplicity (build w p) = 4*w+4-p.a := by
  obtain ⟨hL,hH,hC,hval,hw⟩ := params_mem_iff.mp hp
  let m := 4*w+4-p.a
  have ha := valid_a_le_weight (p:=p)
  have hm : 3*w+4 ≤ m := by dsimp [m]; omega
  have hng : m ∉ buildAt m p := by
    intro h
    rcases buildAt_mem_iff.mp h with h|⟨i,hi,he⟩|⟨i,hi,he⟩|⟨i,hi,he⟩
    · omega
    · have := Finset.mem_Icc.mp (hL hi); omega
    · have := Finset.mem_Icc.mp (hH hi); omega
    · omega
  change multiplicity (buildAt m p) = m
  apply le_antisymm
  · exact Nat.find_min' (exists_pos_nongap (buildAt m p)) ⟨by omega,hng⟩
  · by_contra h
    have hm' := multiplicity_pos (buildAt m p)
    exact multiplicity_nongap (buildAt m p)
      (buildAt_mem_iff.mpr (Or.inl ⟨by omega,by omega⟩))

end GapsetGrowth

namespace GapsetGrowth

/-- Actual endpoints of the long gap. -/
def leftEnd (m : ℕ) (p : Param) : ℕ :=
  if p.L.Nonempty then m+p.L.sup id else m-1

def rightEnd (m : ℕ) (p : Param) : ℕ :=
  if p.H.Nonempty then 2*m-p.H.sup id
  else if h : p.C.Nonempty then 2*m+p.C.min' h else 0

lemma build_end_data {p : Param} {w : ℕ} (hp : p ∈ params w) :
    let m := 4*w+4-p.a
    let l := leftEnd m p
    let r := rightEnd m p
    l ∈ build w p ∧ r ∈ build w p ∧ r=l+(3*w+4) ∧
    m-1≤l ∧ l≤m+2*w+2 ∧
    (∀ i∈p.L, m+i≤l) ∧
    (∀ i∈p.H, r≤2*m-i ∧ 2*m-i≤r+w) ∧
    (∀ i∈p.C, r≤2*m+i ∧ 2*m+i≤r+w) := by
  obtain ⟨hL,hH,hC,hval,hw⟩ := params_mem_iff.mp hp
  dsimp only
  let m := 4*w+4-p.a
  let l := leftEnd m p
  let r := rightEnd m p
  have ha := valid_a_le_weight (p:=p)
  have hm : 3*w+4≤m := by dsimp [m]; omega
  have hLb : p.L.sup id ≤ 2*w+2 := Finset.sup_le (fun i hi => (Finset.mem_Icc.mp (hL hi)).2)
  have hHb : p.H.sup id ≤ 2*w+2 := Finset.sup_le (fun i hi => (Finset.mem_Icc.mp (hH hi)).2)
  have hu : (l:ℤ) = m+p.u := by
    dsimp [l,leftEnd,Param.u]
    split_ifs <;> omega
  have hv : (r:ℤ) = 2*(m:ℤ)+p.v := by
    dsimp [r,rightEnd,Param.v]
    split_ifs with hH hC
    · omega
    · omega
    · exact False.elim (hval.2.2.2.1.elim hH hC)
  have huv := valid_v_le_u hval
  have hw' : (p.a:ℤ) + (p.u-p.v)=w := by unfold Param.weight at hw; omega
  have he : r=l+(3*w+4) := by dsimp [m] at *; omega
  have hlmin : m-1≤l := by dsimp [l,leftEnd]; split_ifs <;> omega
  have hlmax : l≤m+2*w+2 := by dsimp [l,leftEnd]; split_ifs <;> omega
  have huMin : -1 ≤ p.u := by unfold Param.u; split_ifs <;> omega
  change l∈buildAt m p ∧ r∈buildAt m p ∧ r=l+(3*w+4) ∧
    m-1≤l ∧ l≤m+2*w+2 ∧ (∀ i∈p.L,m+i≤l) ∧
    (∀ i∈p.H,r≤2*m-i ∧ 2*m-i≤r+w) ∧
    (∀ i∈p.C,r≤2*m+i ∧ 2*m+i≤r+w)
  refine ⟨?_,?_,he,hlmin,hlmax,?_,?_,?_⟩
  · apply buildAt_mem_iff.mpr
    dsimp [l,leftEnd]
    split_ifs with h
    · right; left; exact ⟨_,sup_mem_nat h,rfl⟩
    · exact Or.inl ⟨by omega,le_rfl⟩
  · apply buildAt_mem_iff.mpr
    dsimp [r,rightEnd]
    split_ifs with hH hC
    · exact Or.inr (Or.inr (Or.inl ⟨_,sup_mem_nat hH,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_,Finset.min'_mem p.C hC,rfl⟩))
    · exact False.elim (hval.2.2.2.1.elim hH hC)
  · intro i hi
    have hs : i≤p.L.sup id := Finset.le_sup (f:=id) hi
    have hNE : p.L.Nonempty := ⟨i,hi⟩
    simp [l,leftEnd,hNE]
    omega
  · intro i hi
    have hb := Finset.mem_Icc.mp (hH hi)
    have hle : i≤p.H.sup id := Finset.le_sup (f:=id) hi
    have hNE : p.H.Nonempty := ⟨i,hi⟩
    constructor
    · simp [r,rightEnd,hNE]; omega
    · omega
  · intro i hi
    have hle : i≤p.L.sup id := Finset.le_sup (f:=id) (hval.2.2.1 hi)
    have hNE : p.L.Nonempty := ⟨i,hval.2.2.1 hi⟩
    have hu' : p.u = (p.L.sup id : ℕ) := by simp [Param.u,hNE]
    constructor
    · dsimp [r,rightEnd]
      split_ifs with hH hC
      · omega
      · have := Finset.min'_le p.C i hi; omega
      · exact False.elim (hC ⟨i,hi⟩)
    · omega

lemma build_maxgap {p : Param} {w : ℕ} (hp : p ∈ params w) : MaxGap (build w p) (3*w+4) := by
  have hd := build_end_data hp
  dsimp only at hd
  let m := 4*w+4-p.a
  let l := leftEnd m p
  let r := rightEnd m p
  change l∈build w p ∧ r∈build w p ∧ r=l+(3*w+4) ∧ m-1≤l ∧ l≤m+2*w+2 ∧
    (∀ i∈p.L,m+i≤l) ∧ (∀ i∈p.H,r≤2*m-i ∧ 2*m-i≤r+w) ∧
    (∀ i∈p.C,r≤2*m+i ∧ 2*m+i≤r+w) at hd
  obtain ⟨hl,hr,he,hlmin,hlmax,hL,hH,hC⟩ := hd
  have hsplit : ∀ z∈build w p, z≤l ∨ (r≤z ∧ z≤r+w) := by
    intro z hz
    change z∈buildAt m p at hz
    rcases buildAt_mem_iff.mp hz with h|⟨i,hi,he⟩|⟨i,hi,he⟩|⟨i,hi,he⟩
    · exact Or.inl (by omega)
    · exact Or.inl (he ▸ hL i hi)
    · exact Or.inr (he ▸ hH i hi)
    · exact Or.inr (he ▸ hC i hi)
  constructor
  · refine ⟨l,r,⟨hl,hr,by omega,?_⟩,he⟩
    intro x hx hh
    rcases hsplit x hx with hh'|hh' <;> omega
  · intro x y hc
    rcases hsplit x hc.1 with hxl|hxr
    · rcases hsplit y hc.2.1 with hyl|hyr
      · by_cases hlt : x<m-1
        · have hx1 : x+1∈build w p := by
            change x+1∈buildAt m p
            exact buildAt_mem_iff.mpr (Or.inl ⟨by omega,by omega⟩)
          by_contra hn
          exact hc.2.2.2 (x+1) hx1 ⟨by omega,by omega⟩
        · omega
      · have hx_eq : x=l := by
          by_contra hn; exact hc.2.2.2 l hl ⟨by omega,by omega⟩
        have hy_eq : y=r := by
          by_contra hn; exact hc.2.2.2 r hr ⟨by omega,by omega⟩
        omega
    · rcases hsplit y hc.2.1 with hyl|hyr <;> omega

end GapsetGrowth

namespace GapsetGrowth

lemma build_card {p : Param} {w : ℕ} (hp : p ∈ params w) :
    (build w p).card = 4*w+4 := by
  obtain ⟨hbL,hbH,hbC,hval,hw⟩ := params_mem_iff.mp hp
  let m := 4*w+4-p.a
  let l := leftEnd m p
  let r := rightEnd m p
  have ha := valid_a_le_weight (p:=p)
  have hm : 3*w+4≤m := by dsimp [m]; omega
  have hd := build_end_data hp
  dsimp only at hd
  change l∈build w p ∧ r∈build w p ∧ r=l+(3*w+4) ∧ m-1≤l ∧ l≤m+2*w+2 ∧
    (∀ i∈p.L,m+i≤l) ∧ (∀ i∈p.H,r≤2*m-i ∧ 2*m-i≤r+w) ∧
    (∀ i∈p.C,r≤2*m+i ∧ 2*m+i≤r+w) at hd
  obtain ⟨_,_,he,hlmin,hlmax,hL,hH,hC⟩ := hd
  let A := Finset.Icc 1 (m-1)
  let B := p.L.image (fun i => m+i)
  let D := p.H.image (fun i => 2*m-i)
  let E := p.C.image (fun i => 2*m+i)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hzb
    have hz' := Finset.mem_Icc.mp hz
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hzb
    omega
  have hABD : Disjoint (A∪B) D := by
    rw [Finset.disjoint_left]
    intro z hz hzd
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hzd
    have hd := (hH i hi).1
    rcases Finset.mem_union.mp hz with hz|hz
    · have hza := Finset.mem_Icc.mp hz
      omega
    · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hz
      have h := hL j hj
      omega
  have hABDE : Disjoint (A∪B∪D) E := by
    rw [Finset.disjoint_left]
    intro z hz hze
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hze
    have hib := Finset.mem_Icc.mp (hbC hi)
    rcases Finset.mem_union.mp hz with hz|hz
    · rcases Finset.mem_union.mp hz with hz|hz
      · have hza := Finset.mem_Icc.mp hz; omega
      · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hz
        have hjb := Finset.mem_Icc.mp (hbL hj); omega
    · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hz; omega
  have hB : B.card=p.L.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he; dsimp only at he; omega
  have hD : D.card=p.H.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx' := Finset.mem_Icc.mp (hbH hx)
    have hy' := Finset.mem_Icc.mp (hbH hy)
    change 2*m-x=2*m-y at he
    omega
  have hE : E.card=p.C.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he; dsimp only at he; omega
  have hA : A.card=m-1 := by simp [A,Nat.card_Icc]
  change (A∪B∪D∪E).card=4*w+4
  rw [Finset.card_union_of_disjoint hABDE,Finset.card_union_of_disjoint hABD,
    Finset.card_union_of_disjoint hAB,hA,hB,hD,hE]
  have hpos := param_count_positive hval
  have hap : p.a+1=p.L.card+p.H.card+p.C.card := by unfold Param.a; omega
  have hsum : m-1+p.L.card+p.H.card+p.C.card=4*w+4 := by
    dsimp [m] at *
    omega
  simpa only [hA] using hsum

end GapsetGrowth

namespace GapsetGrowth

lemma build_injOn (w : ℕ) : Set.InjOn (build w) (↑(params w) : Set Param) := by
  intro p hp q hq he
  have hp' : p∈params w := hp
  have hq' : q∈params w := hq
  have hmEq : 4*w+4-p.a = 4*w+4-q.a := by rw [← build_multiplicity hp',he,build_multiplicity hq']
  let m := 4*w+4-p.a
  have hma := valid_a_le_weight (p:=p)
  have hpw := (params_mem_iff.mp hp').2.2.2.2
  have hm : 3*w+4≤m := by dsimp [m]; omega
  have he' : buildAt m p = buildAt m q := by
    change buildAt (4*w+4-p.a) p = buildAt (4*w+4-q.a) q at he
    rw [← hmEq] at he
    exact he
  have recover : ∀ (A B : Param), A∈params w → B∈params w →
      m=4*w+4-A.a → m=4*w+4-B.a → buildAt m A=buildAt m B →
      A.L⊆B.L ∧ A.H⊆B.H ∧ A.C⊆B.C := by
    intro A B hA hB hAm hBm hAB
    obtain ⟨AL,AH,AC,hAv,_⟩ := params_mem_iff.mp hA
    obtain ⟨BL,BH,BC,hBv,_⟩ := params_mem_iff.mp hB
    have boundRight (D : Param) (hD : D∈params w) (hDm : m=4*w+4-D.a) :
        (∀ i∈D.H,m+3*w+3≤2*m-i) := by
      have hd := build_end_data hD
      dsimp only at hd
      rw [← hDm] at hd
      obtain ⟨_,_,he,hlmin,_,_,hH,_⟩ := hd
      intro i hi
      have := (hH i hi).1
      omega
    have ar := boundRight A hA hAm
    have br := boundRight B hB hBm
    constructor
    · intro i hi
      have hib := Finset.mem_Icc.mp (AL hi)
      have hz : m+i∈buildAt m A := buildAt_mem_iff.mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))
      rw [hAB] at hz
      rcases buildAt_mem_iff.mp hz with h|⟨j,hj,h⟩|⟨j,hj,h⟩|⟨j,hj,h⟩
      · omega
      · have heq : j=i := by omega
        exact heq ▸ hj
      · have := br j hj; omega
      · omega
    constructor
    · intro i hi
      have hib := Finset.mem_Icc.mp (AH hi)
      have hz : 2*m-i∈buildAt m A := buildAt_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))
      rw [hAB] at hz
      have hza := ar i hi
      rcases buildAt_mem_iff.mp hz with h|⟨j,hj,h⟩|⟨j,hj,h⟩|⟨j,hj,h⟩
      · omega
      · have := Finset.mem_Icc.mp (BL hj); omega
      · have hjb := Finset.mem_Icc.mp (BH hj)
        have heq : j=i := by omega
        exact heq ▸ hj
      · have := Finset.mem_Icc.mp (BC hj); omega
    · intro i hi
      have hib := Finset.mem_Icc.mp (AC hi)
      have hz : 2*m+i∈buildAt m A := buildAt_mem_iff.mpr (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))
      rw [hAB] at hz
      rcases buildAt_mem_iff.mp hz with h|⟨j,hj,h⟩|⟨j,hj,h⟩|⟨j,hj,h⟩
      · omega
      · have := Finset.mem_Icc.mp (BL hj); omega
      · omega
      · have heq : j=i := by omega
        exact heq ▸ hj
  have h1 := recover p q hp' hq' rfl hmEq he'
  have h2 := recover q p hq' hp' hmEq rfl he'.symm
  have hL : p.L=q.L := Finset.Subset.antisymm h1.1 h2.1
  have hH : p.H=q.H := Finset.Subset.antisymm h1.2.1 h2.2.1
  have hC : p.C=q.C := Finset.Subset.antisymm h1.2.2 h2.2.2
  cases p; cases q; simp_all

end GapsetGrowth

namespace GapsetGrowth

/-- Extract the low positive, high negative-magnitude and high positive offsets. -/
def extractAt (G : Finset ℕ) (m l r : ℕ) : Param :=
  ⟨(G.filter (fun z => m<z ∧ z≤l)).image (fun z => z-m),
   (G.filter (fun z => r≤z ∧ z<2*m)).image (fun z => 2*m-z),
   (G.filter (fun z => 2*m<z)).image (fun z => z-2*m)⟩

lemma extract_L_iff {G : Finset ℕ} {m l r i : ℕ} :
    i ∈ (extractAt G m l r).L ↔ 0<i ∧ m+i∈G ∧ m+i≤l := by
  simp only [extractAt, Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨z,⟨hz,hmz,hzl⟩,he⟩
    have he' : m+i=z := by omega
    exact ⟨by omega,he'.symm ▸ hz,by omega⟩
  · rintro ⟨hi,hz,hl⟩
    exact ⟨m+i,⟨hz,by omega,hl⟩,by omega⟩

lemma extract_H_iff {G : Finset ℕ} {m l r i : ℕ} :
    i ∈ (extractAt G m l r).H ↔ 0<i ∧ i≤2*m ∧ (2*m-i)∈G ∧ r≤2*m-i := by
  simp only [extractAt, Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨z,⟨hz,hrz,hzm⟩,he⟩
    have he' : 2*m-i=z := by omega
    exact ⟨by omega,by omega,he'.symm ▸ hz,by omega⟩
  · rintro ⟨hi,him,hz,hr⟩
    exact ⟨2*m-i,⟨hz,hr,by omega⟩,by omega⟩

lemma extract_C_iff {G : Finset ℕ} {m l r i : ℕ} :
    i ∈ (extractAt G m l r).C ↔ 0<i ∧ (2*m+i)∈G := by
  simp only [extractAt, Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨z,⟨hz,hmz⟩,he⟩
    have he' : 2*m+i=z := by omega
    exact ⟨by omega,he'.symm ▸ hz⟩
  · rintro ⟨hi,hz⟩
    exact ⟨2*m+i,⟨hz,by omega⟩,by omega⟩

lemma extract_valid {G : Finset ℕ} (hG : IsGapset G) {l r : ℕ}
    (hr : r∈G) (hrm : multiplicity G < r)
    (hbound : ∀ z∈G,z≤l+multiplicity G) :
    (extractAt G (multiplicity G) l r).Valid := by
  let m := multiplicity G
  let p := extractAt G m l r
  change p.Valid
  unfold Param.Valid
  have hM : m∉G := multiplicity_nongap G
  have hm : 0<m := multiplicity_pos G
  have h2M : 2*m ∉ G := by
    have := nongap_add hG hM hM
    change m+m∉G at this
    simpa [show 2*m=m+m by omega] using this
  have hCL : p.C ⊆ p.L := by
    intro i hi
    have hc := extract_C_iff.mp hi
    have hcb := hbound (2*m+i) hc.2
    have hsum : m+(m+i)=2*m+i := by omega
    have hmem : m+i∈G := (hG.2 m (m+i) hm (by omega) (by rw [hsum]; exact hc.2)).resolve_left hM
    exact extract_L_iff.mpr ⟨hc.1,hmem,by omega⟩
  refine ⟨fun h=>by have := (extract_L_iff.mp h).1; omega,
    fun h=>by have := (extract_H_iff.mp h).1; omega,hCL,?_,?_⟩
  · have hne : r≠2*m := fun he => h2M (he ▸ hr)
    by_cases h : r<2*m
    · exact Or.inl ⟨2*m-r,extract_H_iff.mpr ⟨by omega,by omega,by rwa [show 2*m-(2*m-r)=r by omega],by omega⟩⟩
    · exact Or.inr ⟨r-2*m,extract_C_iff.mpr ⟨by omega,by rwa [show 2*m+(r-2*m)=r by omega]⟩⟩
  · intro c hc i j hi hj he
    have hc' := extract_L_iff.mp (hCL hc)
    have hc'' := extract_C_iff.mp hc
    have hsum : (m+i)+(m+j)=2*m+c := by omega
    have hx := hG.2 (m+i) (m+j) (by omega) (by omega) (by rw [hsum]; exact hc''.2)
    exact hx.imp (fun h => extract_L_iff.mpr ⟨hi,h,by omega⟩)
      (fun h => extract_L_iff.mpr ⟨hj,h,by omega⟩)

lemma extract_build_eq {G : Finset ℕ} (hG : IsGapset G) {l r : ℕ}
    (hc : Consecutive G l r) (_hlm : l<2*multiplicity G) (hrm : multiplicity G<r) :
    buildAt (multiplicity G) (extractAt G (multiplicity G) l r) = G := by
  classical
  let m := multiplicity G
  let p := extractAt G m l r
  have hm : 0<m := multiplicity_pos G
  have hM : m∉G := multiplicity_nongap G
  have h2M : 2*m∉G := by simpa [show 2*m=m+m by omega] using nongap_add hG hM hM
  change buildAt m p = G
  ext z
  rw [buildAt_mem_iff]
  constructor
  · rintro (h|⟨i,hi,he⟩|⟨i,hi,he⟩|⟨i,hi,he⟩)
    · exact mem_of_lt_multiplicity (by omega) (by omega)
    · exact he ▸ (extract_L_iff.mp hi).2.1
    · exact he ▸ (extract_H_iff.mp hi).2.2.1
    · exact he ▸ (extract_C_iff.mp hi).2
  · intro hz
    have hz0 : 0<z := by
      by_contra h
      have he : z=0 := by omega
      exact hG.1 (he ▸ hz)
    have hzm : z≠m := fun h => hM (h ▸ hz)
    have hz2m : z≠2*m := fun h => h2M (h ▸ hz)
    have hsplit : z≤l ∨ r≤z := by
      by_contra h; push Not at h; exact hc.2.2.2 z hz ⟨by omega,by omega⟩
    by_cases h : z<m
    · exact Or.inl ⟨by omega,by omega⟩
    by_cases h' : z≤l
    · exact Or.inr (Or.inl ⟨z-m,extract_L_iff.mpr ⟨by omega,by rwa [show m+(z-m)=z by omega],by omega⟩,by omega⟩)
    by_cases h'' : z<2*m
    · exact Or.inr (Or.inr (Or.inl ⟨2*m-z,extract_H_iff.mpr ⟨by omega,by omega,by rwa [show 2*m-(2*m-z)=z by omega],by omega⟩,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨z-2*m,extract_C_iff.mpr ⟨by omega,by rwa [show 2*m+(z-2*m)=z by omega]⟩,by omega⟩))

end GapsetGrowth

namespace GapsetGrowth

lemma extract_end_values {G : Finset ℕ} (hG : IsGapset G) {l r : ℕ}
    (hc : Consecutive G l r) (hlmin : multiplicity G-1≤l)
    (hlm : l<2*multiplicity G) (hrm : multiplicity G<r) :
    let m := multiplicity G
    let p := extractAt G m l r
    (l:ℤ) = m+p.u ∧ (r:ℤ) = 2*(m:ℤ)+p.v := by
  dsimp only
  let m := multiplicity G
  let p := extractAt G m l r
  change (l:ℤ)=m+p.u ∧ (r:ℤ)=2*(m:ℤ)+p.v
  have hM : m∉G := multiplicity_nongap G
  have hm : 0<m := multiplicity_pos G
  have h2M : 2*m∉G := by simpa [show 2*m=m+m by omega] using nongap_add hG hM hM
  have hlne : l≠m := fun h => hM (h ▸ hc.1)
  have hrne : r≠2*m := fun h => h2M (h ▸ hc.2.1)
  constructor
  · by_cases h : m<l
    · have hL : l-m∈p.L := extract_L_iff.mpr ⟨by omega,by rw [show m+(l-m)=l by omega]; exact hc.1,by omega⟩
      have hNE : p.L.Nonempty := ⟨_,hL⟩
      have hsup : p.L.sup id = l-m := by
        apply le_antisymm
        · apply Finset.sup_le
          intro i hi
          have := (extract_L_iff.mp hi).2.2
          simp only [id_eq]; omega
        · exact Finset.le_sup (f:=id) hL
      simp [Param.u,hNE,hsup]; omega
    · have hL : ¬ p.L.Nonempty := by
        rintro ⟨i,hi⟩
        have := extract_L_iff.mp hi; omega
      simp [Param.u,hL]; omega
  · by_cases h : r<2*m
    · have hH : 2*m-r∈p.H := extract_H_iff.mpr ⟨by omega,by omega,by rw [show 2*m-(2*m-r)=r by omega]; exact hc.2.1,by omega⟩
      have hNE : p.H.Nonempty := ⟨_,hH⟩
      have hsup : p.H.sup id=2*m-r := by
        apply le_antisymm
        · apply Finset.sup_le
          intro i hi; have := extract_H_iff.mp hi; simp only [id_eq]; omega
        · exact Finset.le_sup (f:=id) hH
      simp [Param.v,hNE,hsup]; omega
    · have hH : ¬ p.H.Nonempty := by
        rintro ⟨i,hi⟩; have := extract_H_iff.mp hi; omega
      have hC : r-2*m∈p.C := extract_C_iff.mpr ⟨by omega,by rw [show 2*m+(r-2*m)=r by omega]; exact hc.2.1⟩
      have hNE : p.C.Nonempty := ⟨_,hC⟩
      have hmin : p.C.min' hNE=r-2*m := by
        apply le_antisymm (Finset.min'_le _ _ hC)
        have hh := extract_C_iff.mp (Finset.min'_mem p.C hNE)
        by_contra hn
        exact hc.2.2.2 (2*m+p.C.min' hNE) hh.2 ⟨by omega,by omega⟩
      simp [Param.v,hH,hNE,hmin]; omega

lemma extract_card_relation {G : Finset ℕ} (hG : IsGapset G) {l r : ℕ}
    (hc : Consecutive G l r) (hlm : l<2*multiplicity G) (hrm : multiplicity G<r) :
    G.card = multiplicity G-1+(extractAt G (multiplicity G) l r).L.card+
      (extractAt G (multiplicity G) l r).H.card+(extractAt G (multiplicity G) l r).C.card := by
  classical
  let m := multiplicity G
  let p := extractAt G m l r
  let A := Finset.Icc 1 (m-1)
  let B := p.L.image (fun i => m+i)
  let D := p.H.image (fun i => 2*m-i)
  let E := p.C.image (fun i => 2*m+i)
  have hEq : G=A∪B∪D∪E := (extract_build_eq hG hc hlm hrm).symm
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hzb; have hz' := Finset.mem_Icc.mp hz
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hzb; omega
  have hABD : Disjoint (A∪B) D := by
    rw [Finset.disjoint_left]
    intro z hz hzd
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hzd
    have hb := extract_H_iff.mp hi
    rcases Finset.mem_union.mp hz with hz|hz
    · have hza := Finset.mem_Icc.mp hz; omega
    · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hz
      have h := extract_L_iff.mp hj
      have hlt := hc.2.2.1
      omega
  have hABDE : Disjoint (A∪B∪D) E := by
    rw [Finset.disjoint_left]
    intro z hz hze
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hze
    have hib := extract_C_iff.mp hi
    rcases Finset.mem_union.mp hz with hz|hz
    · rcases Finset.mem_union.mp hz with hz|hz
      · have hza := Finset.mem_Icc.mp hz; omega
      · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hz
        have hjb := extract_L_iff.mp hj; omega
    · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hz; omega
  have hB : B.card=p.L.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he; dsimp only at he; omega
  have hD : D.card=p.H.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx' := extract_H_iff.mp hx
    have hy' := extract_H_iff.mp hy
    change 2*m-x=2*m-y at he
    omega
  have hE : E.card=p.C.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he; dsimp only at he; omega
  have hA : A.card=m-1 := by simp [A,Nat.card_Icc]
  change G.card=m-1+p.L.card+p.H.card+p.C.card
  rw [hEq,Finset.card_union_of_disjoint hABDE,Finset.card_union_of_disjoint hABD,
    Finset.card_union_of_disjoint hAB,hA,hB,hD,hE]

end GapsetGrowth

namespace GapsetGrowth

lemma build_surjective {G : Finset ℕ} {w : ℕ} (hG : IsGapset G)
    (hg : G.card=4*w+4) (hk : MaxGap G (3*w+4)) :
    ∃ p∈params w, build w p=G := by
  obtain ⟨l,hc,hlast⟩ := exists_last_maxGap hk
  let r := l+(3*w+4)
  let m := multiplicity G
  let p := extractAt G m l r
  change Consecutive G l r at hc
  have hmlo : 3*w+4≤m := maxGap_multiplicity hG hk
  have hmhi : m≤4*w+4 := by have := multiplicity_le_card hG hk (by omega); omega
  have hF := gap_le_double_card hG hc.2.1
  have hlmax : l≤5*w+3 := by dsimp [r] at hF; omega
  have hlmin : m-1≤l := by
    by_contra hn
    have hmem : l+1∈G := mem_of_lt_multiplicity (by omega) (by omega)
    exact hc.2.2.2 (l+1) hmem ⟨by omega,by dsimp [r]; omega⟩
  have hlm : l<2*m := by omega
  have hrm : m<r := by dsimp [r]; omega
  have hbound := last_gap_bound hG hk hc hlast
  have hval : p.Valid := extract_valid hG hc.2.1 hrm hbound
  have hcard := extract_card_relation hG hc hlm hrm
  change G.card=m-1+p.L.card+p.H.card+p.C.card at hcard
  have hpos := param_count_positive hval
  have ha : p.a=4*w+4-m := by unfold Param.a; omega
  have hmEq : 4*w+4-p.a=m := by omega
  have hend := extract_end_values hG hc hlmin hlm hrm
  change (l:ℤ)=m+p.u ∧ (r:ℤ)=2*(m:ℤ)+p.v at hend
  have hdiff : (p.u-p.v).toNat = m-(3*w+4) := by
    have hvle := valid_v_le_u hval
    dsimp [r] at hend
    omega
  have hweight : p.weight=w := by unfold Param.weight; omega
  have hL : p.L ⊆ Finset.Icc 1 (2*w+2) := by
    intro i hi
    have hib := extract_L_iff.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hH : p.H ⊆ Finset.Icc 1 (2*w+2) := by
    intro i hi
    have hib := extract_H_iff.mp hi
    have hrdef : r=l+(3*w+4) := rfl
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hC : p.C ⊆ Finset.Icc 1 (2*w+2) := fun _ hi => hL (hval.2.2.1 hi)
  refine ⟨p,params_mem_iff.mpr ⟨hL,hH,hC,hval,hweight⟩,?_⟩
  unfold build
  rw [hmEq]
  exact extract_build_eq hG hc hlm hrm

/-- The gapsets of sufficiently large genus representing the stable diagonal count. -/
noncomputable def largeGapsets (w : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.Icc 1 (8*w+7)).powerset).filter
    (fun G => IsGapset G ∧ G.card=4*w+4 ∧ MaxGap G (3*w+4))

lemma mem_largeGapsets_iff {G : Finset ℕ} {w : ℕ} : G∈largeGapsets w ↔
    IsGapset G ∧ G.card=4*w+4 ∧ MaxGap G (3*w+4) := by
  classical
  simp only [largeGapsets,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    intro z hz
    have hz0 : 0<z := by
      by_contra hn
      have he : z=0 := by omega
      exact h.1.1 (he ▸ hz)
    have hzmax := gap_le_double_card h.1 hz
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- Exact new parametrization of the stable diagonal population. -/
theorem card_largeGapsets (w : ℕ) : (largeGapsets w).card = (params w).card := by
  classical
  have himage : (params w).image (build w) = largeGapsets w := by
    ext G
    rw [Finset.mem_image,mem_largeGapsets_iff]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨build_gapset hp,build_card hp,build_maxgap hp⟩
    · rintro ⟨hG,hg,hk⟩
      exact build_surjective hG hg hk
  rw [← himage,Finset.card_image_of_injOn (build_injOn w)]

end GapsetGrowth

namespace GapsetGrowth

/-- The conventions used by Almeida Filho–Bernardini for the two small genera. -/
def PureSparse (G : Finset ℕ) (k : ℕ) : Prop :=
  if G.card=0 then k=0
  else if G.card=1 then k=1
  else MaxGap G k

noncomputable def gapsets (g k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.Icc 1 (2*g-1)).powerset).filter
    (fun G => IsGapset G ∧ G.card=g ∧ PureSparse G k)

/-- External published theorem: Almeida Filho–Bernardini, Theorem 5.1,
    *On pure κ-sparse gapsets* (2022). This is an explicit premise, not an axiom. -/
def stableGapsetTheorem : Prop :=
  ∀ g k : ℕ, 2*g ≤ 3*k → (gapsets g k).card = (gapsets (g+1) (k+1)).card

lemma largeGapsets_eq (w : ℕ) : largeGapsets w = gapsets (4*w+4) (3*w+4) := by
  classical
  ext G
  rw [mem_largeGapsets_iff]
  unfold gapsets
  simp only [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · intro h
    refine ⟨?_,h.1,h.2.1,?_⟩
    · intro z hz
      have hmax := gap_le_double_card h.1 hz
      have hmin : 0<z := by
        by_contra hn
        have he : z=0 := by omega
        exact h.1.1 (he ▸ hz)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · unfold PureSparse
      rw [h.2.1]
      split_ifs <;> try omega
      exact h.2.2
  · rintro ⟨_,hG,hcard,hk⟩
    refine ⟨hG,hcard,?_⟩
    unfold PureSparse at hk
    rw [hcard] at hk
    split_ifs at hk <;> omega

/-- Iteration of the exact published stabilization theorem identifies the target
    OEIS diagonal with the new parameter enumeration for every w, including 0. -/
theorem card_diagonal_of_stable (hstable : stableGapsetTheorem) (w : ℕ) :
    (gapsets (3*w) (2*w)).card = (params w).card := by
  have hiter : ∀ t : ℕ, (gapsets (3*w) (2*w)).card =
      (gapsets (3*w+t) (2*w+t)).card := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [ih]
      exact hstable (3*w+t) (2*w+t) (by omega)
  have h := hiter (w+4)
  have he1 : 3*w+(w+4)=4*w+4 := by omega
  have he2 : 2*w+(w+4)=3*w+4 := by omega
  rw [he1,he2,← largeGapsets_eq,card_largeGapsets] at h
  exact h

lemma card_params_split (w : ℕ) : (params w).card =
    (singletonParams w).card+(otherParams w).card := by
  classical
  unfold singletonParams otherParams
  exact (Finset.card_filter_add_card_filter_not (s:=params w)
    (fun p => p.H=∅ ∧ p.C.card=1)).symm

#print axioms card_largeGapsets
#print axioms card_diagonal_of_stable
#print axioms card_params_split

end GapsetGrowth
