module

public import problems.erdos_0835.lean.projection

/-!
# Exceptional entries of integer Steiner systems

We prove the up/down quadratic identity and propagate exceptional columns
on the complement of an exceptional block. Projection.exponential then
counts them. All weights are arbitrary integers.
-/

@[expose] public section

namespace Erdos835.Exceptional
open Finset
variable {α : Type*} [DecidableEq α] {V A Y : Finset α} {k r : ℕ}

def up (w : Finset α → ℤ) (B : Finset α) := ∑ x ∈ B, w (B.erase x)

def down (V : Finset α) (w : Finset α → ℤ) (B : Finset α) :=
  ∑ x ∈ V \ B, w (insert x B)

private theorem transpose (V : Finset α) (r : ℕ) (f g : Finset α → ℤ) :
    ∑ B ∈ V.powersetCard r, f B * down V g B =
      ∑ C ∈ V.powersetCard (r+1), up f C * g C := by
  simp only [down,up,mul_sum,sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B,x⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h.2.1 h.1.1,
      (card_insert_of_notMem h.2.2).trans (congrArg (· + 1) h.1.2)⟩,mem_insert_self _ _⟩
  · rintro ⟨B,x⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans h.1.1,
      by rw [card_erase_of_mem h.2,h.1.2,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨h.1.1 h.2,notMem_erase _ _⟩⟩
  · rintro ⟨B,x⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨B,x⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨B,x⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [erase_insert h.2.2]

private lemma comm (w : Finset α → ℤ) (c : ℤ) (ha : A ⊆ V) :
    down V (fun B => up w B - c) A - up (fun B => down V w B - c) A =
      ((V.card : ℤ) - 2*A.card)*(w A-c) := by
  have hu (x) (hx : x ∈ V \ A) : up w (insert x A) - c =
      (w A-c) + ∑ y ∈ A, w (insert x (A.erase y)) := by
    have hn := (mem_sdiff.mp hx).2
    rw [up,sum_insert hn,erase_insert hn,add_sub_right_comm]
    congr 1
    exact sum_congr rfl fun y hy => by rw [erase_insert_of_ne (show x ≠ y from
      fun e => hn (e ▸ hy))]
  have hd (y) (hy : y ∈ A) : down V w (A.erase y) - c =
      (w A-c) + ∑ x ∈ V \ A, w (insert x (A.erase y)) := by
    rw [down,sdiff_erase (ha hy),sum_insert (by simp [hy]),insert_erase hy,add_sub_right_comm]
  change (∑ x ∈ V \ A, (up w (insert x A)-c)) -
    (∑ y ∈ A, (down V w (A.erase y)-c)) = _
  rw [sum_congr rfl hu,sum_congr rfl hd,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,card_sdiff_of_subset ha]
  simp only [nsmul_eq_mul,Nat.cast_sub (card_le_card ha)]
  rw [sum_comm (s := V \ A)]
  ring

def q (c u : ℤ) := u*(u-c)

theorem identity (V : Finset α) (r : ℕ) (w : Finset α → ℤ) (c : ℤ) :
    ∑ C ∈ V.powersetCard (r+1), q c (up w C) =
      (if r = 0 then 0 else ∑ B ∈ V.powersetCard (r-1), q c (down V w B)) +
      ((V.card : ℤ) - 2*r) * ∑ A ∈ V.powersetCard r, q c (w A) := by
  have hl := transpose V r w (fun C => up w C - c)
  have hr : (∑ A ∈ V.powersetCard r, w A * up (fun B => down V w B - c) A) =
      (if r = 0 then 0 else ∑ B ∈ V.powersetCard (r-1), q c (down V w B)) := by
    cases r with
    | zero => simp [up]
    | succ r =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      simp_rw [mul_comm (w _) (up _ _)]
      rw [← transpose]
      exact sum_congr rfl fun _ _ => mul_comm _ _
  unfold q at hr ⊢
  rw [← hl,← hr,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro B hb
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hb
  have e := comm w c sub
  rw [eq] at e
  rw [sub_eq_iff_eq_add.mp e]
  ring

private lemma qnonneg (a : ℤ) : 0 ≤ q 1 a := by
  unfold q
  rcases le_or_gt a 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- A bad integer entry forces a bad up sum whenever n > 2r. -/
theorem up_bad (w : Finset α → ℤ) (ha : A ⊆ V) (size : 2*A.card < V.card)
    (bad : w A ≠ 0 ∧ w A ≠ 1) :
    ∃ B ∈ V.powersetCard (A.card+1), up w B ≠ 0 ∧ up w B ≠ 1 := by
  have pos : 0 < ∑ B ∈ V.powersetCard A.card, q 1 (w B) := by
    refine sum_pos' (fun _ _ => qnonneg _) ⟨A,mem_powersetCard.mpr ⟨ha,rfl⟩,?_⟩
    exact lt_of_le_of_ne (qnonneg _) (Ne.symm (mul_ne_zero bad.1 (sub_ne_zero.mpr bad.2)))
  have hp := mul_pos (show 0 < (V.card : ℤ) - 2*A.card by omega) pos
  have h := identity V A.card w 1
  by_contra! no
  have hz : (∑ B ∈ V.powersetCard (A.card+1), q 1 (up w B)) = 0 := by
    apply sum_eq_zero
    intro B hb
    by_cases e : up w B = 0
    · simp [q,e]
    · simp [q,no _ hb e]
  have hl : 0 ≤ ∑ B ∈ V.powersetCard (A.card-1), q 1 (down V w B) :=
    sum_nonneg fun _ _ => qnonneg _
  split at h <;> omega

variable {z : Finset α → ℤ}

private theorem upper (hv : V.card = 2*k) (hk : 0 < k)
    (hz : ∀ F ⊆ V, F.card+1 = k → down V z F = 1)
    (ha : A ⊆ V) (size : A.card = k+1) : up z A = 1 := by
  let w (B : Finset α) := ((k : ℤ)+1)*z B - 1
  have hd : (∑ B ∈ V.powersetCard (k-1), q 0 (down V w B)) = 0 := by
    refine sum_eq_zero fun B hb => ?_
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hb
    have e := hz B sub (by omega)
    unfold down at e ⊢
    simp only [w,sum_sub_distrib,← mul_sum,e,sum_const,card_sdiff_of_subset sub,
      show V.card - B.card = k+1 by omega,nsmul_eq_mul,q]
    push_cast
    ring
  have e := identity V k w 0
  rw [hd,hv,ite_self] at e
  have hu : (∑ C ∈ V.powersetCard (k+1), q 0 (up w C)) = 0 := by
    rw [e]; push_cast; ring
  have e' := (sum_eq_zero_iff_of_nonneg (fun C _ =>
    show 0 ≤ q 0 (up w C) by simp only [q,sub_zero]; exact mul_self_nonneg _)).mp hu A
      (mem_powersetCard.mpr ⟨ha,size⟩)
  have he : up w A = 0 := by simpa [q] using e'
  unfold up at he ⊢
  simp only [w,sum_sub_distrib,← mul_sum,sum_const,size,nsmul_eq_mul] at he
  push_cast at he
  exact mul_left_cancel₀ (show (k : ℤ)+1 ≠ 0 by omega) (sub_eq_zero.mp he)

private lemma two {S : Finset α} {f : α → ℤ} (good : ∀ x ∈ S, f x = 0 ∨ f x = 1)
    (many : 2 ≤ ∑ x ∈ S, f x) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = 1 ∧ f y = 1 := by
  have he : ∃ x ∈ S, f x = 1 := by
    by_contra! h
    have hh := sum_eq_zero (s := S) (f := f) fun x hx => (good x hx).resolve_right (h x hx)
    omega
  obtain ⟨x,hx,eq⟩ := he
  have er := sum_erase_add S f hx
  by_contra! h
  have hh : ∑ y ∈ S.erase x, f y = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    exact (good y mem).resolve_right (h x hx y mem (Ne.symm ne) eq)
  omega

private lemma negative {S : Finset α} {f : α → ℤ}
    (one : ∑ x ∈ S, f x = 1) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) (ex : f x = 1) (ey : f y = 1) :
    ∃ u ∈ S, f u < 0 := by
  by_contra! h
  have e := sum_erase_add S f hx
  have e' := sum_erase_add (S.erase x) f (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  have pos : 0 ≤ ∑ u ∈ (S.erase x).erase y, f u :=
    sum_nonneg fun u hu => h _ (mem_of_mem_erase (mem_of_mem_erase hu))
  omega

def exceptions (V : Finset α) (k : ℕ) (z : Finset α → ℤ) :=
  (V.powersetCard k).filter (fun B => z B ≠ 0 ∧ z B ≠ 1)

private def marks (V A : Finset α) (k : ℕ) (z : Finset α → ℤ) :=
  (exceptions V k z).image (fun B => B \ A)

private lemma mark {B : Finset α} (hb : B ⊆ V) (size : B.card = k)
    (bad : z B ≠ 0 ∧ z B ≠ 1) : B \ A ∈ marks V A k z :=
  mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hb,size⟩,bad⟩,rfl⟩

private lemma escape (hz : ∀ F ⊆ V, F.card+1 = k → down V z F = 1)
    {C K : Finset α} (sub : C ⊆ V) (size : C.card = k+1)
    (miss : K ∉ marks V A k z)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) (xa : x ∈ A) (ya : y ∈ A)
    (ne : x ≠ y) (ex : z (C.erase x) = 1) (ey : z (C.erase y) = 1)
    (eq : C \ A = K) :
    ∃ u ∉ K, insert u K ∈ marks V A k z := by
  let R := (C.erase x).erase y
  have yx := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  have rs : R ⊆ V := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
  have rc : R.card + 1 = k := by
    unfold R
    rw [card_erase_of_mem yx,card_erase_of_mem hx]
    have := card_pos.mpr (show (C.erase x).Nonempty from ⟨y,yx⟩)
    rw [card_erase_of_mem hx] at this
    omega
  have rx : x ∈ V \ R := mem_sdiff.mpr ⟨sub hx,by simp [R]⟩
  have ry : y ∈ V \ R := mem_sdiff.mpr ⟨sub hy,by simp [R]⟩
  have xe : z (insert x R) = 1 := by
    unfold R
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ne,hx⟩),ey]
  have ye : z (insert y R) = 1 := by rw [show insert y R = C.erase x from insert_erase yx,ex]
  obtain ⟨u,hu,neg⟩ := negative (f := fun u => z (insert u R)) (hz R rs rc) rx ry ne xe ye
  have re : R \ A = K := by
    rw [← eq]
    ext i
    simp [R]
    grind
  obtain ⟨uv,ur⟩ := mem_sdiff.mp hu
  have mk := mark (A := A) (z := z) (insert_subset uv rs)
    ((card_insert_of_notMem ur).trans rc) (by omega)
  by_cases ua : u ∈ A
  · rw [insert_sdiff_of_mem _ ua,re] at mk
    exact (miss mk).elim
  rw [insert_sdiff_of_notMem _ ua,re] at mk
  exact ⟨u,fun mem => ur (mem_sdiff.mp (re.symm ▸ mem)).1,mk⟩

private lemma propagate (hv : V.card = 2*k) (hk : 0 < k)
    (hz : ∀ F ⊆ V, F.card+1 = k → down V z F = 1) (h : ℕ) (A : Finset α) :
    Projection.Propagates (V \ A) (marks V A k z) h := by
  intro J hj _ L hl inc size
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨hB,bad⟩ := mem_filter.mp hb
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hB
  let F := B ∩ A
  have fa : F ⊆ A := inter_subset_right
  have fv : F ⊆ V := inter_subset_left.trans sub
  have whole : F ∪ (B \ A) = B := by ext; simp [F]
  obtain ⟨K,km,bu⟩ := up_bad (V := L) (fun S => z (F ∪ S)) inc (by omega)
    (by simpa only [whole] using bad)
  obtain ⟨kl,ks⟩ := mem_powersetCard.mp km
  by_cases mk : K ∈ marks V A k z
  · exact ⟨K,mk,Or.inl ⟨ks,kl⟩⟩
  have kv : K ⊆ V \ A := kl.trans hl
  have dis : Disjoint F K := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (kv j)).2 (fa i)
  let C := F ∪ K
  have cv : C ⊆ V := union_subset fv (kv.trans sdiff_subset)
  have cs : C.card = k+1 := by
    rw [show C = F ∪ K from rfl,card_union_of_disjoint dis,ks,← add_assoc,
      show F.card + (B \ A).card = B.card from card_inter_add_card_sdiff _ _,eq]
  have ce : C \ A = K := by
    ext i
    simp only [C,mem_sdiff,mem_union]
    have a : i ∈ F → i ∈ A := fun u => fa u
    have b : i ∈ K → i ∉ A := fun u => (mem_sdiff.mp (kv u)).2
    tauto
  let f (x : α) := z (C.erase x)
  have good (x) (hx : x ∈ F) : f x = 0 ∨ f x = 1 := by
    by_contra! no
    have xc : x ∈ C := mem_union_left _ hx
    have mx := mark (A := A) (z := z) ((erase_subset x C).trans cv)
      (by rw [card_erase_of_mem xc,cs,Nat.add_sub_cancel]) no
    have he : C.erase x \ A = K := by
      rw [← ce]
      ext i
      simp only [mem_sdiff,mem_erase]
      have := fa hx
      grind
    exact mk (he ▸ mx)
  have limit := upper hv hk hz cv cs
  have sum : (∑ x ∈ F, f x) + up (fun S => z (F ∪ S)) K = 1 := by
    rw [← limit,up,up,show C = F ∪ K from rfl,sum_union dis]
    congr 1
    apply sum_congr rfl
    intro x hx
    have xn := disjoint_right.mp dis hx
    have he : (F ∪ K).erase x = F ∪ K.erase x := by ext; simp; grind
    rw [he]
  have many : 2 ≤ ∑ x ∈ F, f x := by
    have nonneg : 0 ≤ ∑ x ∈ F, f x := sum_nonneg fun x hx => by
      have := good x hx
      omega
    omega
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := two good many
  obtain ⟨u,un,um⟩ := escape hz cv cs mk (mem_union_left _ hx) (mem_union_left _ hy)
    (fa hx) (fa hy) ne ex ey ce
  refine ⟨_,um,Or.inr ⟨by rw [card_insert_of_notMem un,ks],?_⟩⟩
  have sl : insert u K \ L ⊆ {u} := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_singleton.mpr ((mem_insert.mp a).resolve_right (fun v => b (kl v)))
  exact (card_le_card sl).trans (by simp)

/-- A signed solution with an exceptional k-set has exponentially many
exceptional k-sets. No upper equations or bounds on the weights are assumed. -/
theorem exponential (hv : V.card = 2*k) (hk : 32 ≤ k)
    (hz : ∀ F ⊆ V, F.card+1 = k → down V z F = 1)
    (bad : (exceptions V k z).Nonempty) :
    2^(k/32) ≤ (exceptions V k z).card := by
  obtain ⟨A,ha⟩ := bad
  obtain ⟨av,ac⟩ := mem_powersetCard.mp (mem_filter.mp ha).1
  have sub (J) (hj : J ∈ marks V A k z) : J ⊆ V \ A := by
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hj
    exact sdiff_subset_sdiff (mem_powersetCard.mp (mem_filter.mp hb).1).1 (Subset.refl _)
  have start : ∅ ∈ marks V A k z := mem_image.mpr ⟨A,ha,by simp⟩
  have size : 32*(k/32) ≤ (V \ A).card := by rw [card_sdiff_of_subset av]; omega
  have low := Projection.exponential size sub start (propagate hv (by omega) hz _ A)
  exact low.trans ((card_filter_le _ _).trans card_image_le)


/-- The signed relaxation keeps both families of equations, allowing
arbitrary integer coefficients instead of indicator functions. -/
def Signed (k : ℕ) (w : Fin (k+1) → Finset (Fin (2*k)) → ℤ) :=
  (∀ i F, F.card+1 = k → down univ (w i) F = 1) ∧
  ∀ B : Finset (Fin (2*k)), B.card = k → ∑ i, w i B = 1

def negatives (k : ℕ) (w : Fin (k+1) → Finset (Fin (2*k)) → ℤ) :=
  (univ.powersetCard k).filter (fun B => ∃ i, w i B < 0)

/-- Fewer than the threshold number of vertices carrying a negative
coefficient in a signed coloring force the original Erdős property. -/
theorem signed_to_property (hk : 32 ≤ k) {w : Fin (k+1) → Finset (Fin (2*k)) → ℤ}
    (hw : Signed k w) (few : (negatives k w).card < 2^(k/32)) : Property k := by
  let V : Finset (Fin (2*k)) := univ
  have hv : V.card = 2*k := by simp [V]
  have binary (i) (B : Finset (Fin (2*k))) (size : B.card = k) :
      w i B = 0 ∨ w i B = 1 := by
    by_contra! no
    have nonempty : (exceptions V k (w i)).Nonempty :=
      ⟨B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,no⟩⟩
    have bound := exponential hv hk (fun F _ => hw.1 i F) nonempty
    apply (not_le_of_gt few)
    refine bound.trans (card_le_card ?_)
    intro C hc
    obtain ⟨mem,bad⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem,?_⟩
    by_contra! pos
    have h := hw.2 C (mem_powersetCard.mp mem).2
    have le := single_le_sum (f := fun j => w j C) (fun j _ => pos j) (mem_univ i)
    specialize pos i
    omega
  have ex (B : {s : Finset (Fin (2*k)) // s.card = k}) : ∃ i, w i B.val = 1 := by
    by_contra! no
    have h := hw.2 B.val B.property
    have hz : ∑ i, w i B.val = 0 :=
      sum_eq_zero fun i _ => (binary i B.val B.property).resolve_right (no i)
    omega
  choose c hc using ex
  refine ⟨c,fun A ha => eq_univ_of_forall fun i => ?_⟩
  have e := upper hv (by omega) (z := w i) (fun F _ => hw.1 i F) (subset_univ A) ha
  have pick : ∃ x ∈ A, w i (A.erase x) ≠ 0 := by
    by_contra! no
    have hz : up (w i) A = 0 := sum_eq_zero no
    omega
  obtain ⟨x,hx,nz⟩ := pick
  have size : (A.erase x).card = k := by rw [card_erase_of_mem hx,ha,Nat.add_sub_cancel]
  let B : {s : Finset (Fin (2*k)) // s.card = k} := ⟨A.erase x,size⟩
  refine mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,erase_ssubset hx⟩,?_⟩
  by_contra ne
  obtain ⟨j,_,neg⟩ := negative (f := fun j => w j B.val) (hw.2 _ size)
    (mem_univ _) (mem_univ _) ne (hc B) ((binary i _ size).resolve_left nz)
  have := binary j B.val B.property
  omega

end Erdos835.Exceptional

#print axioms Erdos835.Exceptional.identity
#print axioms Erdos835.Exceptional.up_bad
#print axioms Erdos835.Exceptional.exponential
#print axioms Erdos835.Exceptional.signed_to_property
