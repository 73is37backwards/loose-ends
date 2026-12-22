module

public import problems.pure_sparse_gapsets_growth.lean.Encoding
public import problems.pure_sparse_gapsets_growth.lean.Selected
public import problems.pure_sparse_gapsets_growth.lean.Weight
public import problems.pure_sparse_gapsets_growth.lean.TailNumeric
public import problems.pure_sparse_gapsets_growth.lean.Structural

@[expose] public section



open Finset
namespace GapsetGrowth

/-- Injective encoding of a finite collection of configurations by two independent
assignment families. Ignoring any additional restrictions except the low-side
predicate can only increase the weighted sum when all local weights are nonnegative. -/
theorem sum_weight_by_encoding {A B U : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq U]
    [Fintype B] [Fintype U]
    (s : Finset A) (enc : A → (B → Fin 3) × (U → Fin 3))
    (inj : (s : Set A).InjOn enc) (W : A → ℝ)
    (x c : ℝ) (hx : 0≤x) (hc : 0≤c)
    (upper : Fin 3 → ℝ) (hu : ∀ a, 0≤upper a)
    (good : (B → Fin 3) → Prop) [DecidablePred good]
    (hgood : ∀ a∈s, good (enc a).1)
    (hW : ∀ a∈s, W a ≤ c*(∏ i, pairWeight x ((enc a).1 i))*(∏ j, upper ((enc a).2 j))) :
    ∑ a ∈ s, W a ≤ c *
      (∑ f : B → Fin 3, if good f then ∏ i, pairWeight x (f i) else 0) *
        (∑ g : U → Fin 3, ∏ i, upper (g i)) := by
  classical
  let G := fun q : (B → Fin 3) × (U → Fin 3) =>
    c * (if good q.1 then ∏ i, pairWeight x (q.1 i) else 0) * (∏ j, upper (q.2 j))
  have hG : ∀ q, 0≤G q := by
    intro q
    unfold G
    split_ifs
    · exact mul_nonneg (mul_nonneg hc (prod_nonneg fun i _=>pairWeight_nonneg x hx _)) (prod_nonneg fun j _=>hu _)
    · simp
  calc
    _ ≤ ∑ a ∈ s, G (enc a) := by
      apply sum_le_sum; intro a ha
      simpa [G,hgood a ha] using hW a ha
    _ = ∑ q ∈ s.image enc, G q := by rw [sum_image inj]
    _ ≤ ∑ q, G q := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _=>hG q)
    _ = _ := by
      unfold G
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [mul_sum (univ : Finset (B → Fin 3)) (fun f=>if good f then ∏ i, pairWeight x (f i) else 0) c]
      exact (sum_mul_sum (univ : Finset (B → Fin 3)) (univ : Finset (U → Fin 3))
        (fun f => c*(if good f then ∏ i, pairWeight x (f i) else 0))
        (fun g => ∏ i, upper (g i))).symm

/-- Weight of all unconstrained low-side pair assignments. -/
theorem all_pair_assignments {B : Type*} [Fintype B] [DecidableEq B] (x : ℝ) :
    (∑ f : B → Fin 3, ∏ i, pairWeight x (f i)) = pairTotal x ^ Fintype.card B := by
  rw [sum_all_functions]
  simp [pairWeight_sum]

/-- Weight of all upper-side assignments, in states absent / L only / L and C. -/
theorem all_upper_assignments {U : Type*} [Fintype U] [DecidableEq U] (x : ℝ) :
    (∑ f : U → Fin 3, ∏ i, x^((f i).val)) = (1+x+x^2)^Fintype.card U := by
  rw [sum_all_functions (fun (_:U) (s:Fin 3) => x^s.val)]
  have hw : ∑ j : Fin 3, x^j.val = 1+x+x^2 := by rw [Fin.sum_univ_three]; simp
  simp [hw]

#print axioms sum_weight_by_encoding
end GapsetGrowth


open Finset
namespace GapsetGrowth

theorem pairWeight_encoding_eq (x : ℝ) (s : Fin 3) :
    Param.pairWeight x s = pairWeight x s := by
  unfold Param.pairWeight Param.lowCost pairWeight
  split_ifs <;> simp [pow_two]

theorem tailP_eq : pairTotal tailX = tailP := by
  unfold pairTotal tailP
  ring

theorem tailX_pos : 0<tailX := by norm_num [tailX]
theorem tailX_le_one : tailX≤1 := by norm_num [tailX]

theorem tail_weight_le {p : Param} {v d : ℕ} (h : p.Positive v d) :
    tailX^p.weight ≤ tailX^d *
      (∏ i, pairWeight tailX (Param.lowState p v i)) *
      ∏ k, tailX^((Param.upperState p v d k).val) := by
  rw [Param.weight_factorization h tailX]
  simp only [pairWeight_encoding_eq,Param.upperWeight,Param.upperCost]
  have hx := tailX_pos.le
  have hc : tailX^(1+Param.midpoint v+d) ≤ tailX^d :=
    pow_le_pow_of_le_one hx tailX_le_one (by omega)
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _=>pow_nonneg hx _)
  apply mul_le_mul_of_nonneg_right hc (prod_nonneg fun i _=>pairWeight_nonneg _ hx _)

/-- No suppression needed if the upper segment is at least half the lower onset. -/
theorem fibre_large (s : Finset Param) (v d : ℕ)
    (hs : ∀ p∈s, p.Positive v d) (hd : v≤2*d) :
    ∑ p ∈ s, tailX^p.weight ≤ (3/4:ℝ)^d := by
  classical
  let enc := fun p : Param => (Param.lowState p v,Param.upperState p v d)
  have he : (s : Set Param).InjOn enc := by
    intro p hp q hq h
    exact Param.states_injective (hs p hp) (hs q hq) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h := sum_weight_by_encoding s enc he (fun p=>tailX^p.weight)
    tailX (tailX^d) tailX_pos.le (pow_nonneg tailX_pos.le _)
    (fun z=>tailX^z.val) (fun z=>pow_nonneg tailX_pos.le _)
    (fun _=>True) (fun _ _=>True.intro) (fun p hp=>tail_weight_le (hs p hp))
  simp only [ite_true] at h
  rw [all_pair_assignments, all_upper_assignments, Fintype.card_fin,Fintype.card_fin,tailP_eq] at h
  calc
    _ ≤ tailX^d * tailP^((v-1)/2) * (1+tailX+tailX^2)^d := h
    _ = tailP^((v-1)/2)*tailB^d := by unfold tailB; rw [mul_pow]; ring
    _ ≤ (3/4:ℝ)^d := large_segment_bound v ((v-1)/2) d hd (by omega)

theorem selected_omits {p : Param} {v d e : ℕ} (h : p.Positive v d)
    (t : Finset ℕ) (hev : e<v) (ht : t⊆secondEdges v e) (i : t) (b : Bool) :
    selectedEndpoint v e i.val b ∉ p.L ↔
      Param.lowState p v (selectedIndex v e t hev ht (i,b)) =
      selectedBad v e t i b := by
  obtain ⟨h0,hv,hm⟩ := selectedEndpoint_bounds v e hev i.val (ht i.property) b
  let n := selectedEndpoint v e i.val b
  have hmid : n+n≠v := by dsimp [n]; omega
  have hj : selectedIndex v e t hev ht (i,b) = Param.blockIndex v n h0 hv hmid := by
    apply Fin.ext
    rfl
  rw [hj]
  have hb : selectedBad v e t i b = (if n < v-n then (1:Fin 3) else 0) := by
    unfold selectedBad omitState
    change (if 2*n<v then (1:Fin 3) else 0) = _
    have hn : n<v := hv
    have heq : 2*n<v ↔ n<v-n := by omega
    by_cases hz : 2*n<v
    · simp [hz,heq.mp hz]
    · have hnot : ¬ n<v-n := fun h=>hz (heq.mpr h)
      simp [hz,hnot]
  rw [hb]
  exact Param.low_omission h h0 hv hmid

theorem selected_good {p : Param} {v d e : ℕ} (h : p.Positive v d)
    (hc : v+e∈p.C) (t : Finset ℕ) (hev : e<v) (ht : t⊆secondEdges v e) :
    ∀ i : t, ¬ (Param.lowState p v (selectedIndex v e t hev ht (i,false)) =
      selectedBad v e t i false ∧
      Param.lowState p v (selectedIndex v e t hev ht (i,true)) =
      selectedBad v e t i true) := by
  intro i hi
  have ha := (selected_omits h t hev ht i false).2 hi.1
  have hb := (selected_omits h t hev ht i true).2 hi.2
  obtain ⟨h0,hij,hjv,hs,hm,hm'⟩ := mem_secondEdges (ht i.property) hev
  have hhit := h.1.2.2.2.2 (v+e) hc i.val (secondRight v e i.val) h0 (by omega) hs
  change i.val∉p.L at ha
  change secondRight v e i.val∉p.L at hb
  exact hhit.elim ha hb

/-- At fixed e>0 with 2e<v, the second gap v+e in C forces a positive
density of independent forbidden joint states on the first-pair variables. -/
theorem fibre_small_fixed (s : Finset Param) (v d e : ℕ)
    (hs : ∀ p∈s, p.Positive v d) (hc : ∀ p∈s, v+e∈p.C)
    (he : 0<e) (hev2 : 2*e<v) :
    ∑ p ∈ s, tailX^p.weight ≤ 2*tailS^v*(3/4:ℝ)^d := by
  classical
  have hev : e<v := by omega
  obtain ⟨t,ht,hm,hk⟩ := second_matching v e he hev2
  let j := selectedIndex v e t hev ht
  let bad := selectedBad v e t
  have hinj : Function.Injective j := selectedIndex_injective v e t he hev ht hm
  let enc := fun p : Param => (Param.lowState p v,Param.upperState p v d)
  have hec : (s : Set Param).InjOn enc := by
    intro p hp q hq h
    exact Param.states_injective (hs p hp) (hs q hq) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h := sum_weight_by_encoding s enc hec (fun p=>tailX^p.weight)
    tailX (tailX^d) tailX_pos.le (pow_nonneg tailX_pos.le _)
    (fun z=>tailX^z.val) (fun z=>pow_nonneg tailX_pos.le _)
    (fun f=>∀ i:t, ¬(f (j (i,false))=bad i false ∧ f (j (i,true))=bad i true))
    (fun p hp=>selected_good (hs p hp) (hc p hp) t hev ht)
    (fun p hp=>tail_weight_le (hs p hp))
  rw [sum_matching_weight tailX j hinj bad (selectedBad_ne_two v e t),all_upper_assignments,
    Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,tailP_eq] at h
  have hkr : 2*t.card ≤ (v-1)/2 := by
    have hh := Fintype.card_le_of_injective j hinj
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at hh
    omega
  calc
    _ ≤ tailX^d * (tailP^2-tailX^2)^t.card * tailP^((v-1)/2-2*t.card) * (1+tailX+tailX^2)^d := by
      simpa only [mul_assoc] using h
    _ = (tailQ^t.card*tailP^((v-1)/2-2*t.card))*tailB^d := by
      unfold tailQ tailB
      rw [mul_pow]
      ring
    _ ≤ (2*tailS^v)*(3/4:ℝ)^d := by
      apply mul_le_mul (suppression_bound v ((v-1)/2) t.card (by omega) hk hkr)
        (pow_le_pow_left₀ (by norm_num [tailB,tailX]) tailB_le _)
      · exact pow_nonneg (by norm_num [tailB,tailX]) _
      · exact mul_nonneg (by norm_num) (pow_nonneg tailS_pos.le _)

/-- Every configuration with at least two third-layer gaps admits at least one
offset e∈[1,d] for the independent second-matching bound. -/
theorem exists_extra_C {p : Param} {v d : ℕ} (h : p.Positive v d) (hc : 2≤p.C.card) :
    ∃ e∈Icc 1 d, v+e∈p.C := by
  have hne : (p.C.erase v).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (Param.pos_v_mem h)]
    omega
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hqne,hqmem⟩ := mem_erase.mp hq
  obtain ⟨hql,hqu⟩ := Param.pos_C_range h hqmem
  exact ⟨q-v,mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [show v+(q-v)=q by omega] using hqmem⟩

theorem fibre_small (s : Finset Param) (v d : ℕ)
    (hs : ∀ p∈s, p.Positive v d) (hc : ∀ p∈s, 2≤p.C.card)
    (hd : 2*d<v) :
    ∑ p ∈ s, tailX^p.weight ≤ 2*(d:ℝ)*(3/4:ℝ)^d*tailS^v := by
  classical
  have hcov : ∀ p∈s, ∑ e ∈ Icc 1 d, (if v+e∈p.C then tailX^p.weight else 0) ≥ tailX^p.weight := by
    intro p hp
    obtain ⟨e,he,hce⟩ := exists_extra_C (hs p hp) (hc p hp)
    have h := single_le_sum (f:=fun e=>if v+e∈p.C then tailX^p.weight else 0)
      (fun i hi=>by
        split_ifs
        · exact pow_nonneg tailX_pos.le _
        · exact le_rfl) he
    simpa [hce] using h
  calc
    _ ≤ ∑ p ∈ s, ∑ e ∈ Icc 1 d, (if v+e∈p.C then tailX^p.weight else 0) :=
      sum_le_sum hcov
    _ = ∑ e ∈ Icc 1 d, ∑ p ∈ s.filter (fun p=>v+e∈p.C), tailX^p.weight := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ e ∈ Icc 1 d, 2*tailS^v*(3/4:ℝ)^d := by
      apply sum_le_sum
      intro e he
      obtain ⟨hel,heu⟩ := mem_Icc.mp he
      exact fibre_small_fixed _ v d e (fun p hp=>hs p (mem_filter.mp hp).1)
        (fun p hp=>(mem_filter.mp hp).2) (by omega) (by omega)
    _ = _ := by simp [Nat.card_Icc]; ring

#print axioms fibre_large
#print axioms fibre_small
end GapsetGrowth


open Finset
namespace GapsetGrowth

/-- Positive onset among the nondominant parameters: at least two positive
third-layer offsets, and no negative third-layer offset. -/
noncomputable def positiveParams (w : ℕ) : Finset Param := by
  classical
  exact (params w).filter (fun p=>p.H=∅ ∧ 2≤p.C.card)

def positiveKey (p : Param) : ℕ × ℕ := ((p.u-p.v).toNat,p.v.toNat)

theorem positive_data {w : ℕ} {p : Param} (hp : p∈positiveParams w) :
    p.Positive (positiveKey p).2 (positiveKey p).1 ∧
      (positiveKey p).1 ≤ 2*w+2 ∧ (positiveKey p).2 ≤ 2*w+2 := by
  classical
  obtain ⟨hpar,hH,hc⟩ := mem_filter.mp hp
  obtain ⟨hL,hHs,hCs,hval,hw⟩ := params_mem_iff.mp hpar
  have hCne : p.C.Nonempty := card_pos.mp (by omega)
  have hLne : p.L.Nonempty := hCne.mono hval.2.2.1
  have hvc : p.v = (p.C.min' hCne:ℤ) := by
    simp [Param.v,hH,hCne]
  have huc : p.u = ((p.L.sup id:ℕ):ℤ) := by simp [Param.u,hLne]
  have hmin := min'_mem p.C hCne
  have hmin0 : 0<p.C.min' hCne := by
    have hm := (mem_Icc.mp (hCs hmin)).1
    omega
  have hvpos : 0<p.v := by rw [hvc]; exact_mod_cast hmin0
  have huv := valid_v_le_u hval
  have hucap : p.u ≤ (2*w+2:ℕ) := by
    rw [huc]
    exact_mod_cast (mem_Icc.mp (hL (sup_mem_nat hLne))).2
  have hvcast := Int.toNat_of_nonneg hvpos.le
  have hdcast := Int.toNat_of_nonneg (sub_nonneg.mpr huv)
  unfold positiveKey
  dsimp only
  exact ⟨⟨hval,hH,hvcast.symm,by omega,by omega⟩,by omega,by omega⟩

noncomputable def positiveFibre (w v d : ℕ) : Finset Param := by
  classical
  exact (positiveParams w).filter fun p=>positiveKey p=(d,v)

theorem positiveFibre_valid {w v d : ℕ} {p : Param} (hp : p∈positiveFibre w v d) :
    p.Positive v d := by
  obtain ⟨hpos,hkey⟩ := mem_filter.mp hp
  have h := (positive_data hpos).1
  rw [hkey] at h
  exact h

theorem positiveFibre_multi {w v d : ℕ} {p : Param} (hp : p∈positiveFibre w v d) :
    2≤p.C.card := (mem_filter.mp (mem_filter.mp hp).1).2.2

theorem positive_weight_bound (w : ℕ) :
    ∑ p ∈ positiveParams w, tailX^p.weight ≤ 22516 := by
  classical
  let N := 2*w+3
  have hmap : ∀ p∈positiveParams w, positiveKey p∈range N ×ˢ range N := by
    intro p hp
    obtain ⟨_,hd,hv⟩ := positive_data hp
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  let F := fun v d => ∑ p ∈ positiveFibre w v d, tailX^p.weight
  have hLarge : ∀ v d, v≤2*d → F v d ≤ (3/4:ℝ)^d :=
    fun v d h => fibre_large _ v d (fun p hp=>positiveFibre_valid hp) h
  have hSmall : ∀ v d, 2*d<v → F v d ≤ 2*(d:ℝ)*(3/4:ℝ)^d*tailS^v :=
    fun v d h => fibre_small _ v d (fun p hp=>positiveFibre_valid hp)
      (fun p hp=>positiveFibre_multi hp) h
  calc
    _ = ∑ k ∈ range N ×ˢ range N, ∑ p ∈ (positiveParams w).filter (fun p=>positiveKey p=k), tailX^p.weight :=
      (sum_fiberwise_of_maps_to hmap (fun p=>tailX^p.weight)).symm
    _ = ∑ d ∈ range N, ∑ v ∈ range N, F v d := by
      rw [sum_product]
      rfl
    _ ≤ 22516 := positiveEnvelope_sum N N F hLarge hSmall

theorem positive_card_bound (w : ℕ) :
    ((positiveParams w).card:ℝ) ≤ 22516*(50/21:ℝ)^w := by
  have h := positive_weight_bound w
  have hconst : ∀ p∈positiveParams w, p.weight=w := by
    intro p hp
    exact (params_mem_iff.mp (mem_filter.mp hp).1).2.2.2.2
  have heq : ∑ p ∈ positiveParams w, tailX^p.weight = ((positiveParams w).card:ℝ)*tailX^w := by
    calc
      _ = ∑ p ∈ positiveParams w, tailX^w := by
        apply sum_congr rfl; intro p hp; rw [hconst p hp]
      _ = _ := by simp
  rw [heq] at h
  have hx : 0<tailX^w := pow_pos tailX_pos _
  apply (le_of_mul_le_mul_right ?_ hx)
  calc
    _ ≤ 22516 := h
    _ = 22516*(50/21:ℝ)^w*tailX^w := by
      rw [mul_assoc, ← mul_pow]
      norm_num [tailX]

#print axioms positive_card_bound
end GapsetGrowth
