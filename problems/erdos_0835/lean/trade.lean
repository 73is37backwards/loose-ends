module

public import problems.erdos_0835.lean.transversal

/-!
# Distance between two Steiner systems

Fix a block A in the first system only. Each trace on A has signed
multiplicity ±1 in the difference. A trace of multiplicity one must
be a transversal of the matching given by the neighbors of A.
-/

@[expose] public section

namespace Erdos835.Trade
open Finset

variable {α : Type*} [Fintype α] [LinearOrder α]
variable {k : ℕ} {S T : Finset (Finset α)} {A : Finset α}

private def delta (S T : Finset (Finset α)) (P : Finset α → Prop) [DecidablePred P] : ℤ :=
  ((S.filter P).card : ℤ) - (T.filter P).card

omit [Fintype α] in
private lemma cancel (S T : Finset (Finset α)) (P : Finset α → Prop) [DecidablePred P] :
    delta (S \ T) (T \ S) P = delta S T P := by
  have aux (U V : Finset (Finset α)) :
      ((U \ V).filter P).card + ((U ∩ V).filter P).card = (U.filter P).card := by
    have e : (U \ V).filter P = (U.filter P) \ (V.filter P) := by
      ext; simp; tauto
    have i : (U ∩ V).filter P = U.filter P ∩ V.filter P := by
      ext; simp; tauto
    rw [e, i, card_sdiff_add_card_inter]
  have h := aux S T
  have g := aux T S
  rw [inter_comm T S] at g
  unfold delta
  omega

private lemma small (hα : Fintype.card α = 2*k) (hS : IsSteiner S (k-1) k)
    (hT : IsSteiner T (k-1) k) {R : Finset α} (hr : R.card < k) :
    delta S T (fun B => R ⊆ B) = 0 := by
  have he := (hS.blocks_through hα (T := R) (by omega)).trans
    (hT.blocks_through hα (T := R) (by omega)).symm
  unfold delta
  rw [Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - R.card) he, sub_self]

omit [Fintype α] in
private lemma exclude (S T : Finset (Finset α)) (P E : Finset α) :
    delta S T (fun B => P ⊆ B ∧ E ∩ B = ∅) =
    ∑ R ∈ E.powerset, (-1 : ℤ)^R.card * delta S T (fun B => P ∪ R ⊆ B) := by
  have aux (U : Finset (Finset α)) :
      ∑ R ∈ E.powerset, (-1 : ℤ)^R.card * ((U.filter (fun B => P ∪ R ⊆ B)).card : ℤ) =
      ((U.filter (fun B => P ⊆ B ∧ E ∩ B = ∅)).card : ℤ) := by
    simp only [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    by_cases h : P ⊆ B
    · simpa only [union_subset_iff, h, true_and] using sum_subsets_inter E B
    · simp [union_subset_iff, h]
  unfold delta
  simp only [mul_sub, sum_sub_distrib, aux]

omit [Fintype α] in
private lemma exact_trace (A X B : Finset α) (hx : X ⊆ A) :
    B ∩ A = X ↔ X ⊆ B ∧ (A \ X) ∩ B = ∅ := by
  simp only [Finset.ext_iff, Finset.subset_iff, mem_inter, mem_sdiff, notMem_empty]
  grind

private lemma trace_delta (hα : Fintype.card α = 2*k) (hS : IsSteiner S (k-1) k)
    (hT : IsSteiner T (k-1) k) (ha : A ∈ S) (hat : A ∉ T)
    {X : Finset α} (hx : X ⊆ A) :
    delta (S \ T) (T \ S) (fun B => B ∩ A = X) = (-1 : ℤ)^(A \ X).card := by
  rw [cancel]
  have he (U : Finset (Finset α)) : U.filter (fun B => B ∩ A = X) =
      U.filter (fun B => X ⊆ B ∧ (A \ X) ∩ B = ∅) :=
    filter_congr fun B _ => exact_trace _ _ _ hx
  unfold delta
  rw [he, he]
  change delta S T _ = _
  rw [exclude, sum_eq_single_of_mem (A \ X) (mem_powerset.mpr (Subset.refl _))]
  · rw [union_sdiff_of_subset hx]
    have aux (U : Finset (Finset α)) (hu : IsSteiner U (k-1) k) :
        U.filter (fun B => A ⊆ B) = U.filter (fun B => B = A) := by
      refine filter_congr fun B hb => ⟨fun h => ?_, fun h => h ▸ Subset.refl _⟩
      exact (eq_of_subset_of_card_le h (by rw [hu.1 B hb, hS.1 A ha])).symm
    unfold delta
    rw [aux S hS, aux T hT]
    simp [filter_eq', ha, hat]
  · intro R hr hne
    have hs := mem_powerset.mp hr
    have sub : X ∪ R ⊆ A := union_subset hx (hs.trans sdiff_subset)
    have hlt : (X ∪ R).card < k := by
      by_contra! h
      have eq := eq_of_subset_of_card_le sub (by rw [hS.1 A ha]; exact h)
      apply hne
      exact Subset.antisymm hs (by intro a; simp only [mem_sdiff]; grind)
    rw [small hα hS hT hlt, mul_zero]

omit [Fintype α] in
private lemma separate (h : IsSteiner T (k-1) k) {a b y : α}
    (ha : a ∈ A) (hb : b ∈ A) (hy : y ∉ A) (hc : A.card = k)
    (hu : insert y (A.erase a) ∈ T) (hv : insert y (A.erase b) ∈ T) : a = b := by
  by_contra hn
  let R := insert y ((A.erase a).erase b)
  have hc' : R.card = k-1 := by
    have hm : b ∈ A.erase a := mem_erase.mpr ⟨Ne.symm hn, hb⟩
    have hn' : y ∉ (A.erase a).erase b := by simp [hy]
    unfold R
    rw [card_insert_of_notMem hn', card_erase_of_mem hm, card_erase_of_mem ha, hc]
    have := card_pos.mpr (show (A.erase a).Nonempty from ⟨b, hm⟩)
    rw [card_erase_of_mem ha, hc] at this
    omega
  obtain ⟨_, _, he⟩ := h.2 R hc'
  have ha' : R ⊆ insert y (A.erase a) := insert_subset_insert y (erase_subset _ _)
  have hb' : R ⊆ insert y (A.erase b) := by
    unfold R
    rw [erase_right_comm]
    exact insert_subset_insert y (erase_subset _ _)
  have heq := (he _ ⟨hu, ha'⟩).trans (he _ ⟨hv, hb'⟩).symm
  have hm : a ∈ insert y (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hn, ha⟩)
  rw [← heq] at hm
  simp at hm
  exact hy (hm ▸ ha)

private lemma matching (hα : Fintype.card α = 2*k) (hT : IsSteiner T (k-1) k)
    (hc : A.card = k) (hat : A ∉ T) :
    ∃ g : Equiv.Perm α, (∀ a, g (g a) = a) ∧ (∀ a, g a ≠ a) ∧
      (∀ a, g a ∈ A ↔ a ∉ A) ∧ ∀ a ∈ A, insert (g a) (A.erase a) ∈ T := by
  have h : ∀ a : ↥A, ∃ y : ↥(Aᶜ), insert (y : α) (A.erase a.val) ∈ T := by
    rintro ⟨a, ha⟩
    have hr : (A.erase a).card = k-1 := by rw [card_erase_of_mem ha, hc]
    obtain ⟨U, ⟨hu, hs⟩, _⟩ := hT.2 _ hr
    have := card_pos.mpr (show A.Nonempty from ⟨a, ha⟩)
    obtain ⟨y, hy, rfl⟩ := exists_eq_insert_iff.mpr ⟨hs, by rw [hT.1 _ hu]; omega⟩
    have hn : y ∉ A := by
      intro hm
      by_cases he : y = a
      · subst y; rw [insert_erase ha] at hu; contradiction
      exact hy (mem_erase.mpr ⟨he, hm⟩)
    exact ⟨⟨y, mem_compl.mpr hn⟩, hu⟩
  choose f hf using h
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hα, hc]; omega⟩
    intro a b he
    have ht := hf a
    rw [he] at ht
    exact Subtype.ext (separate hT a.property b.property (mem_compl.mp (f b).property)
      hc ht (hf b))
  let e := Equiv.ofBijective f bij
  let g : α → α := fun a => if ha : a ∈ A then (e ⟨a, ha⟩).val
    else (e.symm ⟨a, mem_compl.mpr ha⟩).val
  have cross (a : α) : g a ∈ A ↔ a ∉ A := by
    unfold g
    split
    · rename_i h
      simp [h, mem_compl.mp (e ⟨a,h⟩).property]
    · rename_i h
      simp [h, (e.symm ⟨a,mem_compl.mpr h⟩).property]
  have inv (a : α) : g (g a) = a := by
    by_cases ha : a ∈ A
    · have hga : g a ∉ A := fun hga => (cross a).mp hga ha
      have he : (⟨g a, mem_compl.mpr hga⟩ : ↥(Aᶜ)) = e ⟨a,ha⟩ := by
        apply Subtype.ext
        exact dite_eq_left ha
      unfold g
      rw [dite_eq_right hga, he]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨a,ha⟩)
    · have hga := (cross a).mpr ha
      have he : (⟨g a, hga⟩ : ↥A) = e.symm ⟨a, mem_compl.mpr ha⟩ := by
        apply Subtype.ext
        exact dite_eq_right ha
      unfold g
      rw [dite_eq_left hga, he]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨a,mem_compl.mpr ha⟩)
  refine ⟨⟨g,g,inv,inv⟩, inv, ?_, cross, ?_⟩
  · intro a he
    change g a = a at he
    have := cross a
    rw [he] at this
    tauto
  · intro a ha
    change insert (g a) _ ∈ T
    unfold g
    rw [dite_eq_left ha]
    exact hf ⟨a, ha⟩


private lemma joint (hα : Fintype.card α = 2*k) (hS : IsSteiner S (k-1) k)
    (hT : IsSteiner T (k-1) k) (ha : A ∈ S) {a y : α}
    (hy : y ∉ A) (hn : insert y (A.erase a) ∈ T) {P : Finset α}
    (hp : P ⊆ A) (hap : a ∈ P) :
    delta S T (fun B => insert y P ⊆ B) = 0 := by
  have hc := hS.1 A ha
  have hpy : y ∉ P := fun h => hy (hp h)
  have he := card_insert_of_notMem hpy
  rcases lt_trichotomy (insert y P).card k with h | h | h
  · exact small hα hS hT h
  · obtain ⟨b, hb, heq⟩ := exists_eq_insert_iff.mpr ⟨hp, by omega⟩
    have hba : b ∈ A := heq ▸ mem_insert_self _ _
    have hr : A.erase b = P := by rw [← heq, erase_insert hb]
    have hnS : insert y P ∉ S := by
      intro hx
      obtain ⟨_, _, hu⟩ := hS.2 P (by omega)
      have eq := (hu A ⟨ha,hp⟩).trans (hu _ ⟨hx, subset_insert _ _⟩).symm
      exact hy (eq.symm ▸ mem_insert_self _ _)
    have hnT : insert y P ∉ T := by
      intro hx
      rw [← hr] at hx
      have := separate hT (hp hap) hba hy hc hn hx
      exact hb (this ▸ hap)
    have aux (U : Finset (Finset α)) (hu : IsSteiner U (k-1) k) (hx : insert y P ∉ U) :
        U.filter (fun B => insert y P ⊆ B) = ∅ := by
      refine filter_eq_empty_iff.mpr fun B hB hs => ?_
      have eq := eq_of_subset_of_card_le hs (by rw [hu.1 B hB,h])
      exact hx (eq.symm ▸ hB)
    unfold delta
    rw [aux S hS hnS, aux T hT hnT, sub_self]
  · have aux (U : Finset (Finset α)) (hu : IsSteiner U (k-1) k) :
        U.filter (fun B => insert y P ⊆ B) = ∅ := by
      refine filter_eq_empty_iff.mpr fun B hB hs => ?_
      exact (not_le_of_gt h) ((card_le_card hs).trans_eq (hu.1 B hB))
    unfold delta
    rw [aux S hS, aux T hT, sub_self]

private lemma joint_trace (hα : Fintype.card α = 2*k) (hS : IsSteiner S (k-1) k)
    (hT : IsSteiner T (k-1) k) (ha : A ∈ S) {a y : α}
    (hy : y ∉ A) (hn : insert y (A.erase a) ∈ T) {X : Finset α}
    (hx : X ⊆ A) (hax : a ∈ X) :
    delta (S \ T) (T \ S) (fun B => B ∩ A = X ∧ y ∈ B) = 0 := by
  rw [cancel]
  have he (U : Finset (Finset α)) : U.filter (fun B => B ∩ A = X ∧ y ∈ B) =
      U.filter (fun B => insert y X ⊆ B ∧ (A \ X) ∩ B = ∅) := by
    refine filter_congr fun B _ => ?_
    rw [exact_trace A X B hx, insert_subset_iff]
    tauto
  unfold delta
  rw [he, he]
  change delta S T _ = _
  rw [exclude]
  refine sum_eq_zero fun R hr => ?_
  rw [insert_union, joint hα hS hT ha hy hn
    (union_subset hx ((mem_powerset.mp hr).trans sdiff_subset)) (mem_union_left R hax), mul_zero]


private lemma row (hα : Fintype.card α = 2*k) (hS : IsSteiner S (k-1) k)
    (hT : IsSteiner T (k-1) k) (ha : A ∈ S) (hat : A ∉ T)
    {g : Equiv.Perm α} (inv : ∀ a, g (g a) = a) (cross : ∀ a, g a ∈ A ↔ a ∉ A)
    (hn : ∀ a ∈ A, insert (g a) (A.erase a) ∈ T) {X : Finset α} (hx : X ⊆ A) :
    3 ≤ ((S \ T).filter (fun B => B ∩ A = X)).card +
      ((T \ S).filter (fun B => B ∩ A = X)).card +
      2 * (((S.filter (fun B => sng g B = k)).filter (fun B => B ∩ A = X)).card +
           ((T.filter (fun B => sng g B = k)).filter (fun B => B ∩ A = X)).card) := by
  let L := (S \ T).filter (fun B => B ∩ A = X)
  let R := (T \ S).filter (fun B => B ∩ A = X)
  have he : (L.card : ℤ) - R.card = (-1 : ℤ)^(A \ X).card :=
    trace_delta hα hS hT ha hat hx
  have hp : (L.card : ℤ) - R.card = 1 ∨ (L.card : ℤ) - R.card = -1 := by
    rw [he]
    rcases Nat.even_or_odd (A \ X).card with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  change 3 ≤ L.card + R.card + _
  by_cases h : 3 ≤ L.card + R.card
  · omega
  have eq (a : α) (ha' : a ∈ X) :
      (L.filter (fun B => g a ∈ B)).card = (R.filter (fun B => g a ∈ B)).card := by
    have e := joint_trace hα hS hT ha (fun h => (cross a).mp h (hx ha')) (hn a (hx ha')) hx ha'
    unfold delta at e
    unfold L R
    rw [filter_filter, filter_filter]
    omega
  have single (B : Finset α) (hb : B ∈ L ∨ B ∈ R) (hc : B.card = k) : sng g B = k := by
    rw [sng, ← hc, card_filter_eq_iff]
    intro a hab hgb
    have hs : B ∩ A = X := hb.elim (fun h => (mem_filter.mp h).2)
      (fun h => (mem_filter.mp h).2)
    have aux (b : α) (hba : b ∈ A) (hbb : b ∈ B) (hbg : g b ∈ B) : False := by
      have e := eq b (by rw [← hs]; exact mem_inter.mpr ⟨hbb,hba⟩)
      have hl := card_filter_le L (fun D => g b ∈ D)
      have hr := card_filter_le R (fun D => g b ∈ D)
      rcases hb with hl' | hr'
      · have : 0 < (L.filter (fun D => g b ∈ D)).card := card_pos.mpr
          ⟨B,mem_filter.mpr ⟨hl',hbg⟩⟩
        omega
      · have : 0 < (R.filter (fun D => g b ∈ D)).card := card_pos.mpr
          ⟨B,mem_filter.mpr ⟨hr',hbg⟩⟩
        omega
    by_cases hba : a ∈ A
    · exact aux a hba hab hgb
    · exact aux (g a) ((cross a).mpr hba) hgb (by rwa [inv])
  have hm : L.Nonempty ∨ R.Nonempty := by rw [← card_pos, ← card_pos]; omega
  rcases hm with ⟨B,hb⟩ | ⟨B,hb⟩
  · obtain ⟨hs,heq⟩ := mem_filter.mp hb
    have hu := (mem_sdiff.mp hs).1
    have : 0 < ((S.filter (fun B => sng g B = k)).filter (fun B => B ∩ A = X)).card :=
      card_pos.mpr ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,single B (.inl hb) (hS.1 B hu)⟩,heq⟩⟩
    omega
  · obtain ⟨hs,heq⟩ := mem_filter.mp hb
    have hu := (mem_sdiff.mp hs).1
    have : 0 < ((T.filter (fun B => sng g B = k)).filter (fun B => B ∩ A = X)).card :=
      card_pos.mpr ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,single B (.inr hb) (hT.1 B hu)⟩,heq⟩⟩
    omega

/-- A matching witnessing the finite distance inequality. -/
theorem distance_matching (hα : Fintype.card α = 2*k) (hS : IsSteiner S (k-1) k)
    (hT : IsSteiner T (k-1) k) (ha : A ∈ S) (hat : A ∉ T) :
    ∃ g : Equiv.Perm α, (∀ a, g (g a) = a) ∧ (∀ a, g a ≠ a) ∧
      3 * 2^k ≤ (S \ T).card + (T \ S).card +
        2 * ((S.filter (fun B => sng g B = k)).card + (T.filter (fun B => sng g B = k)).card) := by
  obtain ⟨g,inv,fpf,cross,hn⟩ := matching hα hT (hS.1 A ha) hat
  refine ⟨g,inv,fpf,?_⟩
  have aux (U : Finset (Finset α)) :
      ∑ X ∈ A.powerset, (U.filter (fun B => B ∩ A = X)).card = U.card := by
    rw [sum_card_fiberwise_eq_card_filter U A.powerset (fun B => B ∩ A)]
    exact congrArg Finset.card (filter_true_of_mem fun B _ => mem_powerset.mpr inter_subset_right)
  have hi := sum_le_sum (s := A.powerset) (fun X hX =>
    row hα hS hT ha hat inv cross hn (mem_powerset.mp hX))
  simp only [sum_const, smul_eq_mul, card_powerset, hS.1 A ha, sum_add_distrib,
    ← mul_sum, aux] at hi
  rwa [mul_comm 3]


private lemma cap (hk : 4 ≤ k) (hev : k % 2 = 0) (hα : Fintype.card α = 2*k)
    (hS : IsSteiner S (k-1) k) {g : Equiv.Perm α} (inv : ∀ a, g (g a) = a)
    (fpf : ∀ a, g a ≠ a) {u : ℕ}
    (hu : ∀ v : ℕ, v ≤ k.choose (k / 2) →
      ((-1 : ℚ) ^ (k / 2 - 1) * (2 ^ k : ℕ) + k.choose (k / 2) -
        ((k : ℚ) + 1) * v) * (-1 : ℚ) ^ (k / 2 - 1) ≤ ((k : ℚ) + 1) * u) :
    (S.filter (fun B => sng g B = k)).card ≤ u := by
  have hid := matching_identity inv fpf (by omega) hα hS _ (mweight k)
    (fun s hs h => mweight_spec_even hk hev s hs (by omega))
  have hh := (half_props inv (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => fpf z)).2
  rw [card_univ, hα] at hh
  have hh' : ((univ : Finset α).filter (fun z => z < g z)).card = k := by omega
  have ht := card_transversals inv (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => fpf z)
  rw [hh'] at ht
  have hi := card_unions_of_pairs inv (β := Finset.univ) (fun z _ => Finset.mem_univ _)
    (fun z _ => fpf z) (k / 2)
  rw [hh', show 2 * (k / 2) = k by omega] at hi
  have hsub : S ⊆ (univ : Finset α).powersetCard k :=
    fun B hb => mem_powersetCard.mpr ⟨subset_univ _, hS.1 B hb⟩
  have hle := card_le_card (filter_subset_filter (fun B => sng g B = 0) hsub)
  rw [hi] at hle
  specialize hu _ hle
  simp only [sum_add_distrib, ← mul_sum, sum_boole, ht, hi] at hid
  rw [← hid] at hu
  have hpos : (0 : ℚ) < k + 1 := by positivity
  apply Nat.cast_le (α := ℚ) |>.mp
  apply le_of_mul_le_mul_left _ hpos
  rcases Nat.even_or_odd (k / 2 - 1) with he | ho
  · rw [he.neg_one_pow] at hu
    linarith
  · rw [ho.neg_one_pow] at hu
    linarith

/-- A bound for the number removed from one design. The cap hypothesis
is solely an inequality in the numerical parameters. -/
theorem distance (hk : 4 ≤ k) (hev : k % 2 = 0) (hα : Fintype.card α = 2*k)
    (hS : IsSteiner S (k-1) k) (hT : IsSteiner T (k-1) k) (hne : S ≠ T)
    {u : ℕ} (hu : ∀ v : ℕ, v ≤ k.choose (k / 2) →
      ((-1 : ℚ) ^ (k / 2 - 1) * (2 ^ k : ℕ) + k.choose (k / 2) -
        ((k : ℚ) + 1) * v) * (-1 : ℚ) ^ (k / 2 - 1) ≤ ((k : ℚ) + 1) * u) :
    3 * 2^k ≤ 2 * (S \ T).card + 4*u := by
  have h := small hα hS hT (R := ∅) (by simp; omega)
  simp [delta] at h
  have hn : ¬ S ⊆ T := fun hs => hne (eq_of_subset_of_card_le hs (by omega))
  obtain ⟨A, ha, hat⟩ := not_subset.mp hn
  obtain ⟨g, inv, fpf, hd⟩ := distance_matching hα hS hT ha hat
  have hs := cap hk hev hα hS inv fpf hu
  have ht := cap hk hev hα hT inv fpf hu
  have hl := card_sdiff_add_card_inter S T
  have hr := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at hr
  omega

theorem distance16 (hα : Fintype.card α = 32)
    (hS : IsSteiner S 15 16) (hT : IsSteiner T 15 16) (hne : S ≠ T) :
    66368 ≤ (S \ T).card := by
  have h := distance (k := 16) (u := 15968) (by decide) (by decide) hα hS hT hne
  norm_num [show Nat.choose 16 8 = 12870 by decide +kernel] at h
  have aux : ∀ v : ℕ, v ≤ 12870 → (-65536 + 12870 - (17 : ℚ) * v) * -1 ≤ 17 * 15968 := by
    intro v hv
    have : (v : ℚ) ≤ 12870 := by exact_mod_cast hv
    linarith
  norm_num at aux
  specialize h aux
  omega

theorem distance18 (hα : Fintype.card α = 36)
    (hS : IsSteiner S 17 18) (hT : IsSteiner T 17 18) (hne : S ≠ T) :
    360504 ≤ (S \ T).card := by
  have h := distance (k := 18) (u := 16356) (by decide) (by decide) hα hS hT hne
  norm_num [show Nat.choose 18 9 = 48620 by decide +kernel] at h
  omega

end Erdos835.Trade

#print axioms Erdos835.Trade.distance_matching
#print axioms Erdos835.Trade.distance
#print axioms Erdos835.Trade.distance16
#print axioms Erdos835.Trade.distance18
