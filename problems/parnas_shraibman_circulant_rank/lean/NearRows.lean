module

public import problems.parnas_shraibman_circulant_rank.lean.PairBlocks

set_option warningAsError true
@[expose] public section

namespace ParnasRank

/-- Every row has a different row missing at most one of its ones.  The
condition is invariant under row and column permutations. -/
def NearRows {ι κ : Type*} (M : Matrix ι κ ℕ) : Prop :=
  ∀ r : ι, ∃ s : ι, s ≠ r ∧ ∃ c : κ, ∀ d : κ, M r d = 1 → M s d = 0 → d = c

theorem nearRows_reindex {ι κ ι' κ' : Type*} {M : Matrix ι κ ℕ}
    (hr : ι' ≃ ι) (hc : κ' ≃ κ) (hm : NearRows M) :
    NearRows (fun i j => M (hr i) (hc j) : Matrix ι' κ' ℕ) := by
  intro r
  obtain ⟨s, hs, c, h⟩ := hm (hr r)
  refine ⟨hr.symm s, ?_, hc.symm c, ?_⟩
  · intro he
    apply hs
    simpa using congrArg hr he
  · intro d hd hd'
    apply hc.injective
    simpa using h (hc d) hd (by simpa using hd')

private theorem neighbor_of_agree {h : ℕ} (S : Fin h → Fin h → Bool)
    (r s : Fin h × Bool) (k : Fin h)
    (ha : ∀ j, j ≠ k → chosen S r j = chosen S s j) :
    ∃ c : Fin h × Bool, ∀ d : Fin h × Bool,
      blockMat S r d = (1 : ℕ) → blockMat S s d = 0 → d = c := by
  refine ⟨(k, chosen S r k), ?_⟩
  rintro ⟨j, b⟩ h1 h0
  simp [blockMat] at h1 h0
  by_cases hj : j = k
  · subst j
    simp [h1]
  · exact False.elim (h0 (by rw [← ha j hj]; exact h1))

private theorem chosen_eq_of_sign_eq {h : ℕ} (S : Fin h → Fin h → Bool)
    (i j k : Fin h) (b : Bool) (he : S i k = S j k) :
    chosen S (i,b) k = chosen S (j,b) k := by
  simp only [chosen]
  rw [he]

private theorem adjacent {h : ℕ} (hh : 2 ≤ h) (i : Fin h) :
    ∃ j : Fin h, j.val + 1 = i.val ∨ i.val + 1 = j.val := by
  by_cases hi : i.val + 1 < h
  · exact ⟨⟨i.val + 1, hi⟩, Or.inr rfl⟩
  · have hip : 0 < i.val := by omega
    exact ⟨⟨i.val - 1, by omega⟩, Or.inl (by simp; omega)⟩

theorem nearRows_base {h : ℕ} (hh : 2 ≤ h) :
    NearRows (blockMat (baseSign : Fin h → Fin h → Bool)) := by
  rintro ⟨i,b⟩
  obtain ⟨j, hj⟩ := adjacent hh i
  have hne : (j,b) ≠ (i,b) := by
    intro he
    have := congrArg (fun r : Fin h × Bool => r.1.val) he
    simp at this
    omega
  refine ⟨(j,b), hne, ?_⟩
  rcases hj with hj | hj
  · apply neighbor_of_agree baseSign (i,b) (j,b) j
    intro k hk
    apply chosen_eq_of_sign_eq
    have hkv : k.val ≠ j.val := fun H => hk (Fin.ext H)
    unfold baseSign
    simp only [Fin.le_def]
    apply decide_eq_decide.mpr
    omega
  · apply neighbor_of_agree baseSign (i,b) (j,b) i
    intro k hk
    apply chosen_eq_of_sign_eq
    have hkv : k.val ≠ i.val := fun H => hk (Fin.ext H)
    unfold baseSign
    simp only [Fin.le_def]
    apply decide_eq_decide.mpr
    omega

theorem nearRows_base_transposed {h : ℕ} (hh : 2 ≤ h) :
    NearRows (blockMat (fun i j : Fin h => baseSign j i)) := by
  rintro ⟨i,b⟩
  obtain ⟨j, hj⟩ := adjacent hh i
  have hne : (j,b) ≠ (i,b) := by
    intro he
    have := congrArg (fun r : Fin h × Bool => r.1.val) he
    simp at this
    omega
  refine ⟨(j,b), hne, ?_⟩
  rcases hj with hj | hj
  · apply neighbor_of_agree (fun i j => baseSign j i) (i,b) (j,b) i
    intro k hk
    apply chosen_eq_of_sign_eq
    have hkv : k.val ≠ i.val := fun H => hk (Fin.ext H)
    unfold baseSign
    simp only [Fin.le_def]
    apply decide_eq_decide.mpr
    omega
  · apply neighbor_of_agree (fun i j => baseSign j i) (i,b) (j,b) j
    intro k hk
    apply chosen_eq_of_sign_eq
    have hkv : k.val ≠ j.val := fun H => hk (Fin.ext H)
    unfold baseSign
    simp only [Fin.le_def]
    apply decide_eq_decide.mpr
    omega

theorem transpose_blockMat_nat {h : ℕ} (S : Fin h → Fin h → Bool) :
    (blockMat S : Matrix (Fin h × Bool) (Fin h × Bool) ℕ).transpose =
      blockMat (fun i j => S j i) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases hs : S j i <;> cases b <;> cases c <;> simp [Matrix.transpose_apply, blockMat, chosen, hs]

/-- Two distinct groups at which the selected column differs defeat NearRows. -/
private theorem not_neighbor_of_two_groups {h : ℕ} (S : Fin h → Fin h → Bool)
    (r s : Fin h × Bool) (k l : Fin h) (hne : k ≠ l)
    (hk : chosen S r k ≠ chosen S s k) (hl : chosen S r l ≠ chosen S s l)
    (c : Fin h × Bool) (hc : ∀ d : Fin h × Bool,
        blockMat S r d = (1 : ℕ) → blockMat S s d = 0 → d = c) : False := by
  have hk' : (k, chosen S r k) = c := hc _ (by simp [blockMat]) (by simp [blockMat, hk])
  have hl' : (l, chosen S r l) = c := hc _ (by simp [blockMat]) (by simp [blockMat, hl])
  apply hne
  exact congrArg Prod.fst (hk'.trans hl'.symm)

private theorem flipSign_true_iff {h : ℕ} (i j : Fin h) :
    flipSign i j = true ↔
    let E := (i.val = h-3 ∧ j.val = h-1) ∨ (i.val = h-1 ∧ j.val = h-3)
    (E ∧ j.val < i.val) ∨ (¬ E ∧ i.val ≤ j.val) := by
  unfold flipSign baseSign
  simp only [Fin.le_def]
  split_ifs with he <;> simp [he]

private theorem flipSign_false_iff {h : ℕ} (i j : Fin h) :
    flipSign i j = false ↔
    let E := (i.val = h-3 ∧ j.val = h-1) ∨ (i.val = h-1 ∧ j.val = h-3)
    (E ∧ i.val ≤ j.val) ∨ (¬ E ∧ j.val < i.val) := by
  unfold flipSign baseSign
  simp only [Fin.le_def]
  split_ifs with he <;> simp [he]

/-- `flipSign` has a row lacking a near neighbor. -/
theorem not_nearRows_flip {h : ℕ} (hh : 4 ≤ h) :
    ¬ NearRows (blockMat (flipSign : Fin h → Fin h → Bool)) := by
  let p : Fin h := ⟨h-3, by omega⟩
  let t : Fin h := ⟨h-2, by omega⟩
  let q : Fin h := ⟨h-1, by omega⟩
  let z : Fin h := ⟨0, by omega⟩
  intro H
  obtain ⟨⟨i,b⟩, hne, c, hc⟩ := H (p,false)
  have hpq : flipSign p q = false := by
    rw [flipSign_false_iff]
    dsimp [p, t, q, z]
    omega
  have hpp : flipSign p p = true := by
    rw [flipSign_true_iff]
    dsimp [p, t, q, z]
    omega
  have hpt : flipSign p t = true := by
    rw [flipSign_true_iff]
    dsimp [p, t, q, z]
    omega
  have hpz : flipSign p z = false := by
    rw [flipSign_false_iff]
    dsimp [p, t, q, z]
    omega
  by_cases hip : i = p
  · subst i
    have hb : b = true := by cases b <;> simp_all
    subst b
    exact not_neighbor_of_two_groups flipSign (p,false) (p,true) p t
      (by intro he; have := congrArg Fin.val he; simp [p,t] at this; omega)
      (by simp [chosen,hpp]) (by simp [chosen,hpt]) c hc
  · have hiv : i.val ≠ p.val := fun E => hip (Fin.ext E)
    change i.val ≠ h-3 at hiv
    have hib := i.isLt
    by_cases hlt : i.val < p.val
    · change i.val < h-3 at hlt
      have hii : flipSign i i = true := by
        rw [flipSign_true_iff]
        dsimp [p, t, q, z]
        omega
      have hpi : flipSign p i = false := by
        rw [flipSign_false_iff]
        dsimp [p, t, q, z]
        omega
      have hiq : flipSign i q = true := by
        rw [flipSign_true_iff]
        dsimp [p, t, q, z]
        omega
      have hip' : flipSign i p = true := by
        rw [flipSign_true_iff]
        dsimp [p, t, q, z]
        omega
      have hit : flipSign i t = true := by
        rw [flipSign_true_iff]
        dsimp [p, t, q, z]
        omega
      cases b
      · exact not_neighbor_of_two_groups flipSign (p,false) (i,false) i q
          (by intro he; have := congrArg Fin.val he; simp [p,q] at *; omega)
          (by simp [chosen,hpi,hii]) (by simp [chosen,hpq,hiq]) c hc
      · exact not_neighbor_of_two_groups flipSign (p,false) (i,true) p t
          (by intro he; have := congrArg Fin.val he; simp [p,t] at this; omega)
          (by simp [chosen,hpp,hip']) (by simp [chosen,hpt,hit]) c hc
    · change ¬ i.val < h-3 at hlt
      have hitq : i = t ∨ i = q := by
        have hv : i.val = t.val ∨ i.val = q.val := by simp [p,t,q] at *; omega
        exact hv.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
      rcases hitq with e | e
      · subst i
        have htp : flipSign t p = false := by
          rw [flipSign_false_iff]
          dsimp [p, t, q, z]
          omega
        have htq : flipSign t q = true := by
          rw [flipSign_true_iff]
          dsimp [p, t, q, z]
          omega
        have htt : flipSign t t = true := by
          rw [flipSign_true_iff]
          dsimp [p, t, q, z]
          omega
        have htz : flipSign t z = false := by
          rw [flipSign_false_iff]
          dsimp [p, t, q, z]
          omega
        cases b
        · exact not_neighbor_of_two_groups flipSign (p,false) (t,false) p q
            (by intro he; have := congrArg Fin.val he; simp [p,q] at this; omega)
            (by simp [chosen,hpp,htp]) (by simp [chosen,hpq,htq]) c hc
        · exact not_neighbor_of_two_groups flipSign (p,false) (t,true) t z
            (by intro he; have := congrArg Fin.val he; simp [t,z] at this; omega)
            (by simp [chosen,hpt,htt]) (by simp [chosen,hpz,htz]) c hc
      · subst i
        have hqp : flipSign q p = true := by
          rw [flipSign_true_iff]
          dsimp [p, t, q, z]
          omega
        have hqq : flipSign q q = true := by
          rw [flipSign_true_iff]
          dsimp [p, t, q, z]
          omega
        have hqt : flipSign q t = false := by
          rw [flipSign_false_iff]
          dsimp [p, t, q, z]
          omega
        have hqz : flipSign q z = false := by
          rw [flipSign_false_iff]
          dsimp [p, t, q, z]
          omega
        cases b
        · exact not_neighbor_of_two_groups flipSign (p,false) (q,false) t q
            (by intro he; have := congrArg Fin.val he; simp [t,q] at this; omega)
            (by simp [chosen,hpt,hqt]) (by simp [chosen,hpq,hqq]) c hc
        · exact not_neighbor_of_two_groups flipSign (p,false) (q,true) p z
            (by intro he; have := congrArg Fin.val he; simp [p,z] at this; omega)
            (by simp [chosen,hpp,hqp]) (by simp [chosen,hpz,hqz]) c hc

end ParnasRank

namespace ParnasRank

/-- Put the `false` rows first, then the `true` rows. -/
def pairIndex (h : ℕ) : (Fin h × Bool) ≃ Fin (2*h) where
  toFun x := ⟨x.1.val + (if x.2 then h else 0), by
    have hb := x.1.isLt
    cases x.2 <;> simp <;> omega⟩
  invFun x := if hx : x.val < h then (⟨x.val, hx⟩, false)
    else (⟨x.val-h, by have := x.isLt; omega⟩, true)
  left_inv := by
    rintro ⟨i,b⟩
    have hi := i.isLt
    cases b
    · simp [hi]
    · have hnot : ¬ i.val + h < h := by omega
      simp [hnot]
  right_inv := by
    intro i
    by_cases hi : i.val < h
    · simp [hi]
    · simp [hi]
      apply Fin.ext
      simp
      omega

/-- Literal circulant with h consecutive ones, shifted right on each row.
The two disjuncts distinguish the non-wrapping and wrapping intervals. -/
def circleMat (h : ℕ) : Matrix (Fin (2*h)) (Fin (2*h)) ℕ := fun i j =>
  if (i.val ≤ j.val ∧ j.val < i.val+h) ∨ (j.val < i.val ∧ j.val+h < i.val) then 1 else 0

/-- Agreement with the standard modular description of the circulant. -/
theorem circleMat_mod (h : ℕ) (i j : Fin (2*h)) :
    circleMat h i j = if (j.val + 2*h - i.val) % (2*h) < h then 1 else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold circleMat
  by_cases hij : i.val ≤ j.val
  · have E : j.val + 2*h - i.val = (j.val-i.val) + 2*h := by omega
    rw [E, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - i.val < 2*h)]
    have hequiv : ((i.val ≤ j.val ∧ j.val < i.val+h) ∨ (j.val < i.val ∧ j.val+h < i.val)) ↔
        j.val - i.val < h := by omega
    simp only [hequiv]
  · have E : j.val + 2*h - i.val < 2*h := by omega
    rw [Nat.mod_eq_of_lt E]
    have hequiv : ((i.val ≤ j.val ∧ j.val < i.val+h) ∨ (j.val < i.val ∧ j.val+h < i.val)) ↔
        j.val + 2*h - i.val < h := by omega
    simp only [hequiv]

theorem base_is_circulant (h : ℕ) :
    (blockMat (baseSign : Fin h → Fin h → Bool) : Matrix _ _ ℕ) =
      (fun r c => circleMat h (pairIndex h r) (pairIndex h c)) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;> by_cases hij : i.val ≤ j.val <;>
    simp [blockMat, chosen, pairIndex, circleMat, baseSign, hij, Fin.le_def, -Fin.val_fin_le] <;> omega

theorem nearRows_circle {h : ℕ} (hh : 2 ≤ h) : NearRows (circleMat h) := by
  have H := nearRows_reindex (pairIndex h).symm (pairIndex h).symm (nearRows_base hh)
  have HE : (fun r c => blockMat baseSign ((pairIndex h).symm r) ((pairIndex h).symm c) : Matrix _ _ ℕ)
      = circleMat h := by
    ext r c
    rw [base_is_circulant]
    simp
  rw [← HE]
  exact H

theorem nearRows_circle_transpose {h : ℕ} (hh : 2 ≤ h) : NearRows (circleMat h).transpose := by
  have H := nearRows_reindex (pairIndex h).symm (pairIndex h).symm (nearRows_base_transposed hh)
  have HE : (fun r c => blockMat (fun i j => baseSign j i) ((pairIndex h).symm r) ((pairIndex h).symm c) : Matrix _ _ ℕ)
      = (circleMat h).transpose := by
    ext r c
    rw [← transpose_blockMat_nat, Matrix.transpose_apply, Matrix.transpose_apply, base_is_circulant]
    simp
  rw [← HE]
  exact H

/-- No row and column permutations of the literal circulant or of its
transpose yield the flipped matrix. -/
theorem flip_not_circulant {h : ℕ} (hh : 4 ≤ h)
    (er ec : Fin h × Bool ≃ Fin (2*h)) :
    (blockMat (flipSign : Fin h → Fin h → Bool) : Matrix _ _ ℕ) ≠
      (fun r c => circleMat h (er r) (ec c)) ∧
    (blockMat (flipSign : Fin h → Fin h → Bool) : Matrix _ _ ℕ) ≠
      (fun r c => (circleMat h).transpose (er r) (ec c)) := by
  constructor
  · intro E
    have H := nearRows_reindex er ec (nearRows_circle (by omega : 2 ≤ h))
    rw [← E] at H
    exact not_nearRows_flip hh H
  · intro E
    have H := nearRows_reindex er ec (nearRows_circle_transpose (by omega : 2 ≤ h))
    rw [← E] at H
    exact not_nearRows_flip hh H

end ParnasRank

