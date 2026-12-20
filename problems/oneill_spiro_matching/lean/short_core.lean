module

public import problems.oneill_spiro_matching.lean.residual

/-! Short-core geometry and the lower estimate. -/

@[expose] public section

open scoped BigOperators
namespace GeometricMatchingResidual
noncomputable section

open ConvexMatching
section ShortRegion

variable {m n ell : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n)

def cval (i : Nat) : Nat := (coreVertex hm e (i : ℤ)).val

theorem core_numeral {i : Nat} (hi : i < m) : coreVertex hm e (i : ℤ) = e ⟨i,hi⟩ := by
  change e (zvertex hm ((⟨i,hi⟩ : Fin m).val : ℤ)) = e _
  rw [zvertex_of_val]

theorem cval_lt {i k : Nat} (hi : i < k) (hk : k < m) :
    cval hm e i < cval hm e k := by
  unfold cval
  rw [core_numeral hm e (hi.trans hk),core_numeral hm e hk]
  exact e.strictMono hi

theorem cval_le {i k : Nat} (hi : i ≤ k) (hk : k < m) :
    cval hm e i ≤ cval hm e k := by
  rcases lt_or_eq_of_le hi with h|rfl
  · exact (cval_lt hm e h hk).le
  · exact le_rfl

theorem cval_bound (i : Nat) : cval hm e i < n := (coreVertex hm e i).isLt

def liftNatIco (a b : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun x => a ≤ x.val ∧ x.val < b

def liftNatIoc (a b : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun x => a < x.val ∧ x.val ≤ b

@[simp] theorem mem_liftNatIco {a b : Nat} {x : Fin n} :
    x ∈ liftNatIco a b ↔ a ≤ x.val ∧ x.val < b := by simp [liftNatIco]

@[simp] theorem mem_liftNatIoc {a b : Nat} {x : Fin n} :
    x ∈ liftNatIoc a b ↔ a < x.val ∧ x.val ≤ b := by simp [liftNatIoc]

theorem card_liftNatIco {a b : Nat} (hb : b ≤ n) :
    ((liftNatIco a b : Finset (Fin n))).card = b-a := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_Ico.mpr (mem_liftNatIco.mp hx)
  · intro x _ y _ he
    exact Fin.ext he
  · intro x hx
    have hh := Finset.mem_Ico.mp hx
    exact ⟨⟨x,by omega⟩,mem_liftNatIco.mpr hh,rfl⟩

theorem card_liftNatIoc {a b : Nat} (hb : b < n) :
    ((liftNatIoc a b : Finset (Fin n))).card = b-a := by
  have he : (liftNatIoc a b : Finset (Fin n)) = liftNatIco (a+1) (b+1) := by
    ext x
    rw [mem_liftNatIoc,mem_liftNatIco]
    omega
  rw [he,card_liftNatIco (by omega : b+1 ≤ n)]
  omega

theorem mem_arcCC_straight {a b x : Fin n} (hab : a.val ≤ b.val) :
    x ∈ arcCC a b ↔ a.val ≤ x.val ∧ x.val ≤ b.val := by
  have hb := b.isLt
  have hx := x.isLt
  have hh : cw a b = b.val-a.val := ite_eq_left hab
  rw [ConvexMatching.mem_arcCC,hh]
  unfold cw
  split <;> omega

theorem mem_arcCC_wrap {a b x : Fin n} (hab : b.val < a.val) :
    x ∈ arcCC a b ↔ a.val ≤ x.val ∨ x.val ≤ b.val := by
  have ha := a.isLt
  have hx := x.isLt
  have hh : cw a b = n + b.val-a.val := ite_eq_right (by omega : ¬ a.val ≤ b.val)
  rw [ConvexMatching.mem_arcCC,hh]
  unfold cw
  split <;> omega

def cluster (ell : Nat) : Finset (Fin n) :=
  liftNatIco (cval hm e 0) (cval hm e (2*ell)+1)

def pivot (ell : Nat) : Fin n := coreVertex hm e (ell : ℤ)

theorem pivot_mem_cluster (hmell : m=2*ell+1) :
    pivot hm e ell ∈ cluster hm e ell := by
  rw [cluster,mem_liftNatIco]
  have h₁ := cval_le hm e (show 0 ≤ ell by omega) (by omega : ell < m)
  have h₂ := cval_le hm e (show ell ≤ 2*ell by omega) (by omega : 2*ell < m)
  change cval hm e 0 ≤ cval hm e ell ∧ cval hm e ell < cval hm e (2*ell)+1
  omega

theorem cluster_card :
    (cluster hm e ell).card = cval hm e (2*ell)+1-cval hm e 0 := by
  rw [cluster,card_liftNatIco (Nat.succ_le_of_lt (cval_bound hm e _))]

private theorem window_mod (j i : ℤ) :
    coreWindow hm e j i = coreWindow hm e j ((zvertex hm i).val : ℤ) := by
  unfold coreWindow
  rw [coreVertex_of_mod]
  congr 1
  apply coreVertex_modEq hm e
  rw [zvertex_val_cast,Int.add_emod (i % (m : ℤ)), Int.emod_emod, ← Int.add_emod]

theorem mem_nonwrapped (hmell : m=2*ell+1) {k : Nat} (hk : k ≤ ell) (x : Fin n) :
    x ∈ coreWindow hm e (ell : ℤ) (k : ℤ) ↔
      cval hm e k ≤ x.val ∧ x.val ≤ cval hm e (k+ell) := by
  unfold coreWindow
  rw [← Nat.cast_add]
  exact mem_arcCC_straight (cval_le hm e (by omega : k ≤ k+ell) (by omega : k+ell < m))

theorem outside_mem_wrapped (hmell : m=2*ell+1) {k : Nat} (hk : ell < k) (hkm : k < m)
    {x : Fin n} (hx : x ∉ cluster hm e ell) : x ∈ coreWindow hm e (ell : ℤ) (k : ℤ) := by
  let k' := k+ell-m
  have hk'm : k' < m := by unfold k'; omega
  have hk'lt : k' < k := by unfold k'; omega
  have he : coreVertex hm e ((k : ℤ)+ell) = coreVertex hm e (k' : ℤ) := by
    have hi : (k : ℤ)+ell = (k' : ℤ)+m := by unfold k'; omega
    rw [hi]
    unfold coreVertex
    rw [zvertex_period]
  rw [coreWindow,he,mem_arcCC_wrap (cval_lt hm e hk'lt hkm)]
  change cval hm e k ≤ x.val ∨ x.val ≤ cval hm e k'
  have hu := cval_le hm e (by omega : k ≤ 2*ell) (by omega : 2*ell < m)
  have hl := cval_le hm e (by omega : 0 ≤ k') hk'm
  rw [cluster,mem_liftNatIco] at hx
  omega

def leftBlock (i : Nat) : Finset (Fin n) :=
  liftNatIco (cval hm e i) (cval hm e (i+1))

def rightPrefix (ell i : Nat) : Finset (Fin n) :=
  liftNatIoc (cval hm e ell) (cval hm e (ell+i+1))

def pairData (ell : Nat) :=
  (Finset.range ell).sigma (fun i => leftBlock hm e i ×ˢ rightPrefix hm e ell i)

def localPairs (ell : Nat) : Finset (Finset (Fin n)) :=
  (pairData hm e ell).image fun t => {t.2.1,t.2.2}

theorem mem_pairData {t : (_ : Nat) × (Fin n × Fin n)} :
    t ∈ pairData hm e ell ↔ t.1 < ell ∧
      cval hm e t.1 ≤ t.2.1.val ∧ t.2.1.val < cval hm e (t.1+1) ∧
      cval hm e ell < t.2.2.val ∧ t.2.2.val ≤ cval hm e (ell+t.1+1) := by
  simp [pairData,leftBlock,rightPrefix,Finset.mem_sigma,Finset.mem_product,and_assoc]

theorem pair_left_blocks_inj (hmell : m=2*ell+1) {i k : Nat}
    (hi : i < ell) (hk : k < ell) (x : Fin n)
    (hx : x ∈ leftBlock hm e i) (hy : x ∈ leftBlock hm e k) : i = k := by
  simp only [leftBlock,mem_liftNatIco] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hh | hh
  · have := cval_le hm e (show i+1 ≤ k by omega) (by omega : k < m)
    omega
  · have := cval_le hm e (show k+1 ≤ i by omega) (by omega : i < m)
    omega

theorem pairData_side (hmell : m=2*ell+1) {t : (_ : Nat) × (Fin n × Fin n)}
    (ht : t ∈ pairData hm e ell) :
    t.2.1.val < cval hm e ell ∧ cval hm e ell < t.2.2.val := by
  obtain ⟨hi,hl,hlu,hru,hr⟩ := (mem_pairData hm e).mp ht
  have h := cval_le hm e (show t.1+1 ≤ ell by omega) (by omega : ell < m)
  omega

theorem localPairs_card (hmell : m=2*ell+1) :
    (localPairs hm e ell).card =
      ∑ i ∈ Finset.range ell, (cval hm e (i+1)-cval hm e i) *
        (cval hm e (ell+i+1)-cval hm e ell) := by
  unfold localPairs
  have hinj : Set.InjOn (fun t : (_ : Nat) × (Fin n × Fin n) =>
      ({t.2.1,t.2.2} : Finset (Fin n))) ↑(pairData hm e ell) := by
    intro t ht u hu he
    change ({t.2.1,t.2.2} : Finset (Fin n)) = {u.2.1,u.2.2} at he
    have ht' := pairData_side hm e hmell (Finset.mem_coe.mp ht)
    have hu' := pairData_side hm e hmell (Finset.mem_coe.mp hu)
    have hL : t.2.1 = u.2.1 := by
      have hh : t.2.1 ∈ ({u.2.1,u.2.2} : Finset (Fin n)) := by rw [← he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with hh | hh
      · exact hh
      · have hh' := congrArg Fin.val hh
        omega
    have hR : t.2.2 = u.2.2 := by
      have hh : t.2.2 ∈ ({u.2.1,u.2.2} : Finset (Fin n)) := by rw [← he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with hh | hh
      · have hh' := congrArg Fin.val hh
        omega
      · exact hh
    obtain ⟨htm,htl,htu,_,_⟩ := (mem_pairData hm e).mp (Finset.mem_coe.mp ht)
    obtain ⟨hum,hul,huu,_,_⟩ := (mem_pairData hm e).mp (Finset.mem_coe.mp hu)
    have heq : t.1 = u.1 := pair_left_blocks_inj hm e hmell htm hum t.2.1
      (mem_liftNatIco.mpr ⟨htl,htu⟩) (by rw [hL]; exact mem_liftNatIco.mpr ⟨hul,huu⟩)
    cases t; cases u
    simp only at heq hL hR
    subst heq
    rw [Prod.ext hL hR]
  rw [Finset.card_image_of_injOn hinj,pairData,Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.card_product,leftBlock,rightPrefix,
    card_liftNatIco (Nat.le_of_lt (cval_bound hm e _)),card_liftNatIoc (cval_bound hm e _)]

theorem localPairs_subset (hmell : m=2*ell+1) :
    ∀ A ∈ localPairs hm e ell, A ⊆ (cluster hm e ell).erase (pivot hm e ell) := by
  intro A hA x hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hi,hlo,hlu,hru,hhi⟩ := (mem_pairData hm e).mp ht
  obtain ⟨hl,hr⟩ := pairData_side hm e hmell ht
  have h₁ := cval_le hm e (show 0 ≤ t.1 by omega) (by omega : t.1 < m)
  have h₂ := cval_le hm e (show ell+t.1+1 ≤ 2*ell by omega) (by omega : 2*ell < m)
  have h₃ := cval_le hm e (show ell ≤ 2*ell by omega) (by omega : 2*ell < m)
  have h₄ := cval_le hm e (show 0 ≤ ell by omega) (by omega : ell < m)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  all_goals
    refine Finset.mem_erase.mpr ⟨?_,mem_liftNatIco.mpr ?_⟩
    · intro he
      have he' := congrArg Fin.val he
      change _ = cval hm e ell at he'
      omega
    · omega

theorem windows_star_hit {r : Nat} (hmell : m=2*ell+1) {A : Finset (Fin n)}
    (hA : A ∈ star Finset.univ (pivot hm e ell) r) (hS : ¬ A ⊆ cluster hm e ell) :
    A ∈ windowFamily hm e (ell : ℤ) r := by
  obtain ⟨hAr,hp⟩ := Finset.mem_filter.mp hA
  rw [windowFamily_mem]
  refine ⟨(Finset.mem_powersetCard.mp hAr).2,?_⟩
  intro i hd
  rw [window_mod hm e] at hd
  let k := (zvertex hm i).val
  have hk : k < m := (zvertex hm i).isLt
  change Disjoint A (coreWindow hm e (ell : ℤ) (k : ℤ)) at hd
  by_cases hh : k ≤ ell
  · apply Finset.disjoint_left.mp hd hp
    rw [mem_nonwrapped hm e hmell hh]
    exact ⟨cval_le hm e hh (by omega),cval_le hm e (by omega : ell ≤ k+ell) (by omega)⟩
  · obtain ⟨x,hx,hxs⟩ := Finset.not_subset.mp hS
    exact Finset.disjoint_left.mp hd hx (outside_mem_wrapped hm e hmell (by omega) hk hxs)

theorem windows_layer_hit {r : Nat} (hr : 3 ≤ r) (hmell : m=2*ell+1) :
    layer (localPairs hm e ell) (cluster hm e ell)ᶜ (r-2) ⊆ windowFamily hm e (ell : ℤ) r := by
  intro A hA
  obtain ⟨U,hU,V,hVS,hVn,rfl⟩ := mem_layer.mp hA
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨hi,hlo,hlu,hru,hhi⟩ := (mem_pairData hm e).mp ht
  obtain ⟨hl,hh⟩ := pairData_side hm e hmell ht
  have hne : t.2.1 ≠ t.2.2 := by
    intro he
    have he' := congrArg Fin.val he
    omega
  have hUV : Disjoint ({t.2.1,t.2.2} : Finset (Fin n)) V := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hxs := (Finset.mem_erase.mp (localPairs_subset hm e hmell _
      (Finset.mem_image.mpr ⟨t,ht,rfl⟩) hx)).2
    exact Finset.mem_compl.mp (hVS hx') hxs
  rw [windowFamily_mem]
  refine ⟨?_,?_⟩
  · rw [Finset.card_union_of_disjoint hUV,Finset.card_insert_of_notMem (by simpa using hne),
      Finset.card_singleton,hVn]
    omega
  · intro i hd
    rw [window_mod hm e] at hd
    let k := (zvertex hm i).val
    have hk : k < m := (zvertex hm i).isLt
    change Disjoint ({t.2.1,t.2.2} ∪ V) (coreWindow hm e (ell : ℤ) (k : ℤ)) at hd
    by_cases hku : k ≤ ell
    · by_cases hki : k ≤ t.1
      · apply Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inl (by simp : t.2.1 ∈ {t.2.1,t.2.2})))
        rw [mem_nonwrapped hm e hmell hku]
        have hlk := cval_le hm e hki (by omega : t.1 < m)
        have hkl := cval_le hm e (by omega : ell ≤ k+ell) (by omega : k+ell < m)
        omega
      · apply Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inl (by simp : t.2.2 ∈ {t.2.1,t.2.2})))
        rw [mem_nonwrapped hm e hmell hku]
        have hlk := cval_le hm e hku (by omega : ell < m)
        have hkl := cval_le hm e (by omega : ell+t.1+1 ≤ k+ell) (by omega : k+ell < m)
        omega
    · have hV : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x,hx⟩ := hV
      exact Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inr hx))
        (outside_mem_wrapped hm e hmell (by omega) hk (Finset.mem_compl.mp (hVS hx)))

theorem short_region_lower {r : Nat} (hr : 3 ≤ r) (hmell : m=2*ell+1) :
    ((n-1).choose (r-1) : ℤ) - (((cluster hm e ell).card-1).choose (r-1) : ℤ) +
      ((localPairs hm e ell).card : ℤ) * ((n-(cluster hm e ell).card).choose (r-2) : ℤ)
    ≤ (windowFamily hm e (ell : ℤ) r).card := by
  simpa only [Fintype.card_fin] using star_layer_lower (by omega : 2 ≤ r)
    (pivot_mem_cluster hm e hmell) (localPairs_subset hm e hmell)
    (fun _ hA hS => windows_star_hit hm e hmell hA hS)
    (windows_layer_hit hm e hr hmell)

end ShortRegion

end
end GeometricMatchingResidual
