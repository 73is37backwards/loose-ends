module
public import problems.erdos_nathanson_squarefree_oscillation.lean.OldOnly
@[expose] public section
namespace SquarefreeOscillation
open scoped BigOperators
noncomputable section

/-- Two independent integer constraints leave at most r−2 free coordinates. -/
theorem two_constraints_card (r w s q : ℕ) (u : Fin r → ℕ)
    (hu : ∃ i j, u i ≠ u j) :
    (Finset.univ.filter (fun a : Fin r → Fin (w+1) =>
      (∑ i, (a i).val) = s ∧ (∑ i, u i * (a i).val) = q)).card ≤
        (w+1)^(r-2) := by
  classical
  obtain ⟨i,j,hij⟩ := hu
  have hn : i ≠ j := by intro e; exact hij (congrArg u e)
  let rest : Finset (Fin r) := (Finset.univ.erase i).erase j
  have hi : i ∉ rest := by simp [rest]
  have hj : j ∉ rest := by simp [rest]
  have hu' : j ∈ (Finset.univ : Finset (Fin r)).erase i := by simp [Ne.symm hn]
  have hcard : rest.card = r-2 := by simp [rest, Finset.card_erase_of_mem hu'] ; omega
  let C := (Finset.univ : Finset (Fin r → Fin (w+1))).filter
    (fun a => (∑ i,(a i).val)=s ∧ (∑ i,u i*(a i).val)=q)
  let f : C → (rest → Fin (w+1)) := fun a k => a.val k.val
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨_,ha,hau⟩ := Finset.mem_filter.mp a.property
    obtain ⟨_,hb,hbu⟩ := Finset.mem_filter.mp b.property
    have hr : ∀ k ∈ rest, a.val k = b.val k := by
      intro k hk
      exact congrFun hab ⟨k,hk⟩
    have Hsum (g : Fin r → ℕ) :
        (∑ k, g k) = (∑ k ∈ rest, g k) + g j + g i := by
      change _ = (∑ k ∈ (Finset.univ.erase i).erase j, g k) + g j + g i
      rw [Finset.sum_erase_add _ g hu']
      exact (Finset.sum_erase_add (Finset.univ : Finset (Fin r)) g (Finset.mem_univ i)).symm
    have ha' := Hsum (fun k => (a.val k).val)
    have hb' := Hsum (fun k => (b.val k).val)
    have hau' := Hsum (fun k => u k * (a.val k).val)
    have hbu' := Hsum (fun k => u k * (b.val k).val)
    have hr' : (∑ k ∈ rest,(a.val k).val) = ∑ k ∈ rest,(b.val k).val := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hr k hk]
    have hr'' : (∑ k ∈ rest,u k*(a.val k).val) = ∑ k ∈ rest,u k*(b.val k).val := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hr k hk]
    have he : (a.val j).val + (a.val i).val = (b.val j).val + (b.val i).val := by
      omega
    have he' : u j * (a.val j).val + u i * (a.val i).val =
        u j * (b.val j).val + u i * (b.val i).val := by omega
    zify at he he'
    have hm : ((u i : ℤ) - u j) * (((a.val i).val : ℤ) - (b.val i).val) = 0 := by
      linear_combination he' - (u j : ℤ) * he
    have hmi : ((u i : ℤ) - u j) ≠ 0 := by
      intro h; apply hij
      exact_mod_cast sub_eq_zero.mp h
    have hai : a.val i = b.val i := by
      apply Fin.ext
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hmi)
    have haj : a.val j = b.val j := by
      apply Fin.ext
      have hh := congrArg Fin.val hai
      omega
    apply Subtype.ext
    funext k
    by_cases hki : k = i
    · simpa [hki] using hai
    by_cases hkj : k = j
    · simpa [hkj] using haj
    exact hr k (by simp [rest,hki,hkj])
  have hh := Fintype.card_le_of_injective f hf
  change Fintype.card ↥C ≤ _ at hh
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hcard] using hh


/-- Find a candidate avoiding every nonconstant weighted-sum constraint in a finite list. -/
theorem avoid_constraints (r t h : ℕ) (Q : Finset ℕ)
    (C : Finset (Fin r → Fin (t+1)))
    (hs : ∀ a ∈ C, (∑ i, (a i).val) = t)
    (hc : (h+1)^r * Q.card * (t+1)^(r-2) < C.card) :
    ∃ a ∈ C, ∀ u : Fin r → Fin (h+1), (∃ i j, u i ≠ u j) →
      ∀ q ∈ Q, (∑ i, (u i).val * (a i).val) ≠ q := by
  classical
  let W := (Finset.univ : Finset (Fin r → Fin (h+1))).filter
    (fun u => ∃ i j, u i ≠ u j)
  let pairs := W ×ˢ Q
  let bad (p : (Fin r → Fin (h+1)) × ℕ) :
      Finset (Fin r → Fin (t+1)) :=
    Finset.univ.filter (fun a =>
      (∑ i,(a i).val)=t ∧ (∑ i,(p.1 i).val * (a i).val)=p.2)
  let B := pairs.biUnion bad
  have hb (p) (hp : p ∈ pairs) : (bad p).card ≤ (t+1)^(r-2) := by
    apply two_constraints_card
    have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    obtain ⟨i,j,hij⟩ := hu
    exact ⟨i,j,fun hh => hij (Fin.ext hh)⟩
  have hW : W.card ≤ (h+1)^r := by
    simpa [W] using (Finset.card_filter_le (Finset.univ : Finset (Fin r → Fin (h+1)))
      (fun u => ∃ i j, u i ≠ u j))
  have hB : B.card ≤ (h+1)^r * Q.card * (t+1)^(r-2) := calc
    B.card ≤ pairs.card * (t+1)^(r-2) := Finset.card_biUnion_le_card_mul _ _ _ hb
    _ = W.card * Q.card * (t+1)^(r-2) := by simp [pairs]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW)
  obtain ⟨a,ha,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hB.trans_lt hc)
  refine ⟨a,ha,?_⟩
  intro u hu q hq he
  apply hnot
  apply Finset.mem_biUnion.mpr
  refine ⟨(u,q),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,hq⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs a ha,he⟩

/-- Coordinate constraints are special weighted-sum constraints. -/
theorem avoids_coordinates (r t h : ℕ) (hr : 2 ≤ r) (hh : 1 ≤ h)
    (Q : Finset ℕ) (a : Fin r → Fin (t+1))
    (H : ∀ u : Fin r → Fin (h+1), (∃ i j, u i ≠ u j) →
      ∀ q ∈ Q, (∑ i, (u i).val * (a i).val) ≠ q) :
    ∀ i, (a i).val ∉ Q := by
  classical
  intro i hi
  let u : Fin r → Fin (h+1) := fun j => if i = j then ⟨1,by omega⟩ else 0
  have hu : ∃ j k, u j ≠ u k := by
    let j : Fin r := ⟨if i.val = 0 then 1 else 0,by split <;> omega⟩
    have hij : i ≠ j := by
      intro he
      have hh' := congrArg Fin.val he
      by_cases hz : i.val = 0 <;> simp [j,hz] at hh'
    refine ⟨i,j,?_⟩
    intro he
    have h' := congrArg Fin.val he
    simp [u,hij] at h'
  apply H u hu _ hi
  simp [u,apply_ite,ite_mul,Finset.sum_ite_eq]


/-- Right-hand sides arising from an old-term sum, padded by zeros if needed. -/
def packet_rhs (r w : ℕ) (Old : Finset ℕ) : Finset ℕ :=
  Old ∪ (Finset.univ : Finset (Fin r → Old)).image (fun a => w - ∑ i, (a i).val)

theorem packet_rhs_card (r w : ℕ) (Old : Finset ℕ) (hr : 1 ≤ r)
    (hzero : 0 ∈ Old) : (packet_rhs r w Old).card ≤ 2 * Old.card^r := by
  classical
  have hp : 1 ≤ Old.card := Finset.card_pos.mpr ⟨0,hzero⟩
  have hpow : Old.card ≤ Old.card^r := by
    exact (by simpa using pow_le_pow_right₀ hp hr)
  calc
    (packet_rhs r w Old).card ≤ Old.card +
      ((Finset.univ : Finset (Fin r → Old)).image (fun a => w - ∑ i,(a i).val)).card :=
        Finset.card_union_le _ _
    _ ≤ Old.card + Old.card^r := by
      apply Nat.add_le_add_left
      simpa using (Finset.card_image_le
        (s := (Finset.univ : Finset (Fin r → Old)))
        (f := fun a => w - ∑ i,(a i).val))
    _ ≤ 2*Old.card^r := by omega

/-- All representations using a chosen block consist of that block and its intended label. -/
theorem local_packet_exhaustive (r t w b : ℕ) (hr : 2 ≤ r) (htw : t+b=w)
    (Old : Finset ℕ) (hz : 0 ∈ Old)
    (x : Fin r → Fin (t+1)) (hxi : Function.Injective x) (hxs : (∑ i,(x i).val)=t)
    (hav : ∀ u : Fin r → Fin (r+2), (∃ i j, u i ≠ u j) →
      ∀ q ∈ packet_rhs r w Old, (∑ i,(u i).val*(x i).val) ≠ q) :
    let P := Finset.univ.image (fun i => (x i).val)
    ∀ a : Fin (r+1) → ℕ, (∀ i, a i ∈ Old ∨ a i ∈ P) →
      (∑ i, a i) = w → (∃ i, a i ∈ P) →
      ∃ i, a i = b ∧ ∀ j, j ≠ i → a j ∈ P := by
  classical
  let vx : Fin r → ℕ := fun i => (x i).val
  have hvxi : Function.Injective vx := fun _ _ he => hxi (Fin.ext he)
  let P := Finset.univ.image vx
  change ∀ a : Fin (r+1) → ℕ, (∀ i, a i ∈ Old ∨ a i ∈ P) →
    (∑ i, a i) = w → (∃ i, a i ∈ P) → ∃ i, a i = b ∧ ∀ j, j ≠ i → a j ∈ P
  intro a ha hsum ⟨i0,hi0⟩
  let new : Finset (Fin (r+1)) := Finset.univ.filter (fun i => a i ∈ P)
  let old : Finset (Fin (r+1)) := Finset.univ.filter (fun i => a i ∉ P)
  have hn : i0 ∈ new := by simp [new,hi0]
  have hnp : 0 < new.card := Finset.card_pos.mpr ⟨i0,hn⟩
  have hnc : new.card ≤ r+1 := by simpa using Finset.card_le_univ new
  let u : Fin r → Fin (r+2) := fun j =>
    ⟨(Finset.univ.filter (fun i => a i = vx j)).card,
      Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i => a i = vx j)))⟩
  have hcount : (∑ j, (u j).val) = new.card := by
    dsimp [u]
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ P a]
    exact (Finset.sum_image (s := Finset.univ) (g := vx) (f := fun j => (Finset.univ.filter (fun i => a i = j)).card) hvxi.injOn).symm
  have hweight : (∑ j, (u j).val * vx j) = ∑ i ∈ new, a i := by
    rw [show (∑ j, (u j).val * vx j) =
        ∑ y ∈ P, (Finset.univ.filter (fun i => a i = y)).card * y by
      exact (Finset.sum_image (s := Finset.univ) (g := vx) (f := fun y => (Finset.univ.filter (fun i => a i = y)).card * y) hvxi.injOn).symm]
    rw [← Finset.sum_fiberwise_eq_sum_filter Finset.univ P a a]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [← Finset.sum_const_nat (fun i hi => (Finset.mem_filter.mp hi).2)]
  have hsplit : (∑ i ∈ new,a i) + (∑ i ∈ old,a i) = w := by
    rw [show new = Finset.univ.filter (fun i => a i ∈ P) by rfl,
      show old = Finset.univ.filter (fun i => a i ∉ P) by rfl,
      Finset.sum_filter_add_sum_filter_not,hsum]
  let v : Fin (r+1) → Old := fun i =>
    if h : a i ∈ P then ⟨0,hz⟩ else ⟨a i,(ha i).resolve_right h⟩
  have hvs : (∑ i,(v i).val) = ∑ i ∈ old, a i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a i ∈ P <;> simp [v,h]
  have hv0 : (v i0).val = 0 := by simp [v,hi0]
  let z : Fin r → Old := fun i => v (i0.succAbove i)
  have hzs : (∑ i,(z i).val) = ∑ i ∈ old, a i := by
    have H := Fin.sum_univ_succAbove (fun i => (v i).val) i0
    simpa [hv0,z,hvs] using H.symm
  have hq : w - (∑ i,(z i).val) ∈ packet_rhs r w Old := by
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hconst : ∀ j k, u j = u k := by
    intro j k
    by_contra hn'
    have hne := hav u ⟨j,k,hn'⟩ _ hq
    apply hne
    change (∑ j, (u j).val * vx j) = _
    rw [hweight,hzs]
    omega
  let j0 : Fin r := ⟨0,by omega⟩
  let c := (u j0).val
  have hcc (j) : (u j).val = c := congrArg Fin.val (hconst j j0)
  have hN : new.card = r*c := by
    rw [← hcount]
    simp_rw [hcc]
    simp
  have hc : c = 1 := by
    by_cases hc0 : c = 0
    · exfalso; exact (Nat.ne_of_gt hnp) (hN.trans (by rw [hc0,Nat.mul_zero]))
    by_contra hn1
    have hc2 : 2 ≤ c := by omega
    have HM := Nat.mul_le_mul_left r hc2
    omega
  have hnew : new.card = r := by simpa [hc] using hN
  have hcard : old.card = 1 := by
    have H := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (r+1)))) (fun i => a i ∈ P)
    change new.card + old.card = _ at H
    simp only [Finset.card_univ,Fintype.card_fin] at H
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
  have hww : (∑ j,(u j).val * vx j)=t := by
    simp_rw [hcc,hc,one_mul]
    exact hxs
  have hold : (∑ j ∈ old,a j)=a i := by rw [hi]; simp
  refine ⟨i,?_,?_⟩
  · rw [← hweight,hww,hold] at hsplit
    omega
  · intro j hji
    by_contra han
    have hj : j ∈ old := by simp [old,han]
    simp [hi,hji] at hj


def balancedChoices (r t : ℕ) (E : Set ℕ) (eta : ℝ) :
    Finset (Fin r → Fin (t+1)) := by
  classical
  exact Finset.univ.filter (fun a => Function.Injective a ∧
    (∀ i, (a i : ℕ) ∈ E ∧ eta * t ≤ (a i : ℕ)) ∧ ∑ i, (a i : ℕ) = t)

/-- Select one disjoint block, keeping all its mixed representations under control. -/
theorem select_local_packet (r t w b B : ℕ) (hr : 2 ≤ r) (htw : t+b=w)
    (E : Set ℕ) (Old : Finset ℕ) (hz : 0 ∈ Old) (eta : ℝ)
    (hEta : (B : ℝ) < eta * t)
    (hCount : (r+2)^r * (packet_rhs r w Old).card * (t+1)^(r-2) <
      (balancedChoices r t E eta).card) :
    ∃ P : Finset ℕ, P.card=r ∧ (∑ x ∈ P,x)+b=w ∧
      (∀ x∈P, x∈E ∧ x∉Old ∧ B<x) ∧
      (∀ a : Fin (r+1) → ℕ, (∀ i, a i ∈ Old ∨ a i ∈ P) →
        (∑ i, a i)=w → (∃ i, a i ∈ P) →
        ∃ i, a i=b ∧ ∀ j, j≠i → a j∈P) := by
  classical
  let C := balancedChoices r t E eta
  have hs : ∀ a ∈ C, (∑ i,(a i).val)=t := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2.2.2
  obtain ⟨x,hx,hav⟩ := avoid_constraints r t (r+1) (packet_rhs r w Old) C hs hCount
  obtain ⟨_,hxi,hxf,hxs⟩ := Finset.mem_filter.mp hx
  let vx : Fin r → ℕ := fun i => (x i).val
  have hvxi : Function.Injective vx := fun _ _ he => hxi (Fin.ext he)
  let P := Finset.univ.image vx
  have hc : P.card=r := by
    rw [Finset.card_image_of_injective _ hvxi]
    simp
  have hPsum : (∑ a ∈ P,a)=t := by
    rw [show P = Finset.univ.image vx by rfl,Finset.sum_image hvxi.injOn]
    exact hxs
  refine ⟨P,hc,by omega,?_,local_packet_exhaustive r t w b hr htw Old hz x hxi hxs hav⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨(hxf i).1,?_,?_⟩
  · intro hm
    exact avoids_coordinates r t (r+1) hr (by omega) (packet_rhs r w Old) x hav i
      (Finset.mem_union.mpr (Or.inl hm))
  · exact_mod_cast hEta.trans_le (hxf i).2


def packetEpsilon (r : ℕ) (c : ℝ) : ℝ :=
  c / (8 * ((r : ℝ)+2)^r * (2 : ℝ)^(r-2))

theorem packetEpsilon_pos (r : ℕ) {c : ℝ} (hc : 0<c) : 0<packetEpsilon r c := by
  unfold packetEpsilon
  positivity

theorem enough_choices (r t w : ℕ) (hr : 2≤r) (ht : 1≤t) (hw : w≤2*t)
    (Old : Finset ℕ) (hz : 0∈Old) (E : Set ℕ) (eta c : ℝ) (hc : 0<c)
    (hSparse : (Old.card : ℝ)^r ≤ packetEpsilon r c * w)
    (hRich : c*(t:ℝ)^(r-1) ≤ (balancedChoices r t E eta).card) :
    (r+2)^r * (packet_rhs r w Old).card * (t+1)^(r-2) <
      (balancedChoices r t E eta).card := by
  have hQ : ((packet_rhs r w Old).card : ℝ) ≤ 2*(Old.card : ℝ)^r := by
    exact_mod_cast packet_rhs_card r w Old (by omega) hz
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hw' : (w:ℝ) ≤ 2*t := by exact_mod_cast hw
  have hη := packetEpsilon_pos r hc
  have hp : (r-2)+1=r-1 := by omega
  have hbound :
      ((r:ℝ)+2)^r * (2*(packetEpsilon r c*(2*t))) * (2*t)^(r-2) =
        c*(t:ℝ)^(r-1)/2 := by
    rw [mul_pow,← hp,pow_succ]
    unfold packetEpsilon
    field_simp
    ring
  have H :
      (((r+2)^r * (packet_rhs r w Old).card * (t+1)^(r-2) : ℕ) : ℝ) <
      ((balancedChoices r t E eta).card:ℝ) := calc
    _ = ((r:ℝ)+2)^r * ((packet_rhs r w Old).card:ℝ) * ((t:ℝ)+1)^(r-2) := by push_cast; rfl
    _ ≤ ((r:ℝ)+2)^r * (2*(Old.card:ℝ)^r) * ((t:ℝ)+1)^(r-2) := by gcongr
    _ ≤ ((r:ℝ)+2)^r * (2*(packetEpsilon r c*(2*t))) * (2*t)^(r-2) := by
      have hh : (Old.card:ℝ)^r ≤ packetEpsilon r c*(2*t) := hSparse.trans (by gcongr)
      have hh' : (t:ℝ)+1≤2*t := by linarith
      gcongr
    _ = c*(t:ℝ)^(r-1)/2 := hbound
    _ < c*(t:ℝ)^(r-1) := by
      have H0 : 0<c*(t:ℝ)^(r-1) := by positivity
      linarith
    _ ≤ _ := hRich
  exact_mod_cast H


/-- Intermediate packet selection on a finite subset of target labels. -/
structure PacketFamily (r : ℕ) (E X : Set ℕ) (V S : Finset ℕ) (w B : ℕ) where
  block : ℕ → Finset ℕ
  card_block : ∀ b∈S, (block b).card=r
  sum_block : ∀ b∈S, (∑ x∈block b,x)+b=w
  fresh : ∀ b∈S, ∀ x∈block b, x∈E ∧ x∉X ∧ x∉V ∧ B<x
  disjoint : ∀ b∈S, ∀ c∈S, b≠c → Disjoint (block b) (block c)
  exhaustive : ∀ a : Fin (r+1)→ℕ,
    (∀ i, a i∈X ∨ a i∈V ∨ ∃ b∈S, a i∈block b) →
    (∑ i,a i)=w → (∃ i b, b∈S ∧ a i∈block b) →
    ∃ b∈S, ∃ i, a i=b ∧ ∀ j, j≠i → a j∈block b

/-- Uniform local selection is enough to plant all finite packets, one at a time. -/
theorem all_packets (r : ℕ) (E X : Set ℕ) (V T : Finset ℕ) (w B : ℕ)
    (chooseBlock : ∀ b∈T, ∀ Old : Finset ℕ, 0∈Old →
      Old.card ≤ (initialSegment X w).card + V.card + T.card*r + 1 →
      ∃ P : Finset ℕ, P.card=r ∧ (∑ x∈P,x)+b=w ∧
        (∀ x∈P, x∈E ∧ x∉Old ∧ B<x) ∧
        (∀ a : Fin (r+1)→ℕ, (∀ i, a i∈Old ∨ a i∈P) →
          (∑ i,a i)=w → (∃ i,a i∈P) →
          ∃ i,a i=b ∧ ∀ j,j≠i → a j∈P)) :
    Nonempty (PacketFamily r E X V T w B) := by
  classical
  have aux : ∀ S : Finset ℕ, S⊆T → Nonempty (PacketFamily r E X V S w B) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨{
        block := fun _ => ∅
        card_block := by simp
        sum_block := by simp
        fresh := by simp
        disjoint := by simp
        exhaustive := by simp
      }⟩
    | insert b S hb ih =>
      intro hST
      have hbT : b∈T := hST (Finset.mem_insert_self _ _)
      have hS : S⊆T := fun x hx => hST (Finset.mem_insert_of_mem hx)
      obtain ⟨p⟩ := ih hS
      let Old := insert 0 ((initialSegment X w) ∪ V ∪ S.biUnion p.block)
      have hsz : Old.card ≤ (initialSegment X w).card + V.card + T.card*r + 1 := calc
        Old.card ≤ (((initialSegment X w)∪V) ∪ S.biUnion p.block).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ ((initialSegment X w)∪V).card + (S.biUnion p.block).card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (initialSegment X w).card + V.card + S.card*r + 1 := by
          have H1 := Finset.card_union_le (initialSegment X w) V
          have H2 := Finset.card_biUnion_le_card_mul S p.block r
            (fun b hb => (p.card_block b hb).le)
          omega
        _ ≤ _ := by
          have H := Nat.mul_le_mul_right r (Finset.card_le_card hS)
          omega
      obtain ⟨P,hPcard,hPsum,hPfresh,hPex⟩ :=
        chooseBlock b hbT Old (Finset.mem_insert_self _ _) hsz
      let next := fun k => if k=b then P else p.block k
      have H_oldX : ∀ x≤w, x∈X → x∈Old := by
        intro x hx hxe
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxe⟩)))
      have H_oldV : ∀ x∈V, x∈Old := fun _ hx =>
        Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx))))
      have H_oldP : ∀ k∈S, ∀ x∈p.block k, x∈Old := fun k hk _ hx =>
        Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k,hk,hx⟩)))
      have H_next (k : ℕ) (hk : k∈S) : next k=p.block k := by
        have hn : k≠b := fun he => hb (he ▸ hk)
        simp [next,hn]
      refine ⟨{ block := next, card_block := ?_, sum_block := ?_, fresh := ?_, disjoint := ?_, exhaustive := ?_ }⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · simpa [next] using hPcard
        · simpa only [H_next k hk] using p.card_block k hk
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · simpa [next] using hPsum
        · simpa only [H_next k hk] using p.sum_block k hk
      · intro k hk x hx
        rcases Finset.mem_insert.mp hk with rfl|hk
        · have hxP : x∈P := by simpa [next] using hx
          obtain ⟨he,hnot,hBx⟩ := hPfresh x hxP
          have hxw : x≤w := by
            have hh := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hxP
            dsimp at hh
            omega
          exact ⟨he,fun h => hnot (H_oldX x hxw h),fun h => hnot (H_oldV x h),hBx⟩
        · exact p.fresh k hk x (by simpa only [H_next k hk] using hx)
      · intro k hk l hl hkl
        rcases Finset.mem_insert.mp hk with hke|hk
        · rcases Finset.mem_insert.mp hl with hle|hl
          · exact (hkl (hke.trans hle.symm)).elim
          · rw [show next k=P by simp [next,hke],H_next l hl]
            exact Finset.disjoint_left.mpr (fun x hxP hxOld =>
              (hPfresh x hxP).2.1 (H_oldP l hl x hxOld))
        · rcases Finset.mem_insert.mp hl with hle|hl
          · rw [H_next k hk,show next l=P by simp [next,hle]]
            exact Finset.disjoint_left.mpr (fun x hxOld hxP =>
              (hPfresh x hxP).2.1 (H_oldP k hk x hxOld))
          · rw [H_next k hk,H_next l hl]
            exact p.disjoint k hk l hl hkl
      · intro a ha hsum hhit
        by_cases hit : ∃ i,a i∈P
        · have Hall : ∀ i, a i∈Old ∨ a i∈P := by
            intro i
            rcases ha i with hx|hx|⟨k,hk,hx⟩
            · have hxw : a i≤w := by
                have H := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega
              exact Or.inl (H_oldX _ hxw hx)
            · exact Or.inl (H_oldV _ hx)
            · rcases Finset.mem_insert.mp hk with rfl|hk
              · exact Or.inr (by simpa [next] using hx)
              · exact Or.inl (H_oldP k hk _ (by simpa only [H_next k hk] using hx))
          obtain ⟨i,hi,hall⟩ := hPex a Hall hsum hit
          exact ⟨b,Finset.mem_insert_self _ _,i,hi,by simpa [next] using hall⟩
        · have oldhit : ∀ i k, k∈insert b S → a i∈next k → k∈S ∧ a i∈p.block k := by
            intro i k hk hx
            rcases Finset.mem_insert.mp hk with rfl|hk
            · exact (hit ⟨i,by simpa [next] using hx⟩).elim
            · exact ⟨hk,by simpa only [H_next k hk] using hx⟩
          have Hall : ∀ i,a i∈X ∨ a i∈V ∨ ∃ k∈S, a i∈p.block k := by
            intro i
            rcases ha i with hx|hx|⟨k,hk,hx⟩
            · exact Or.inl hx
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr ⟨k,oldhit i k hk hx⟩)
          obtain ⟨i,k,hk,hx⟩ := hhit
          obtain ⟨l,hl,j,hj,hall⟩ := p.exhaustive a Hall hsum ⟨i,k,oldhit i k hk hx⟩
          exact ⟨l,Finset.mem_insert_of_mem hl,j,hj,by simpa only [H_next l hl] using hall⟩
  exact aux T (fun _ hx => hx)

end
end SquarefreeOscillation
