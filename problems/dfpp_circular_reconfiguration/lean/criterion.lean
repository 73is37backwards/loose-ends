module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Floor.Ring

/-! Rational orbit configurations reduce to single-coordinate recolouring paths. Includes the quantitative integer-stage construction and the frozen-core obstruction. -/

@[expose] public section


namespace PiecewiseRamsey

def Proper {α : Type*} (H : Finset (Finset α)) (w : α → Bool) : Prop :=
  ∀ E ∈ H, ∀ b : Bool, ∃ v ∈ E, w v ≠ b

def FrozenCore {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (w : α → Bool)
    (core : Finset α) : Prop :=
  core.Nonempty ∧ ∀ v ∈ core, ∃ E ∈ H, v ∈ E ∧ E ⊆ core ∧
    ∀ u ∈ E.erase v, w u ≠ w v

def Cube {α κ : Type*} (a b c : α → κ) : Prop :=
  ∀ i, c i = a i ∨ c i = b i

def Step {α κ : Type*} (R : (α → κ) → Prop) (a b : α → κ) : Prop :=
  R a ∧ R b ∧ ∃ i : α, ∀ j, j ≠ i → a j = b j

abbrev Reach {α κ : Type*} (R : (α → κ) → Prop) :=
  Relation.ReflTransGen (Step R)

theorem reach_cube {α κ : Type*} [Fintype α] (R : (α → κ) → Prop)
    (a b : α → κ) (h : ∀ c, Cube a b c → R c) : Reach R a b := by
  classical
  let z (s : Finset α) (j : α) := if j ∈ s then b j else a j
  have own (s : Finset α) : R (z s) := by
    apply h
    intro i
    by_cases hh : i ∈ s
    · exact Or.inr (by simp [z,hh])
    · exact Or.inl (by simp [z,hh])
  have path (s : Finset α) : Reach R a (z s) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [z] using (Relation.ReflTransGen.refl : Reach R a a)
    | @insert i t hi ih =>
      apply ih.tail
      refine ⟨own t,own _,i,?_⟩
      intro j hj
      simp [z,Finset.mem_insert,hj]
  simpa [z] using path Finset.univ

theorem cube_legal_of_step {α κ : Type*} (R : (α → κ) → Prop)
    {a b : α → κ} (h : Step R a b) {c : α → κ} (cube : Cube a b c) : R c := by
  obtain ⟨A,B,i,I⟩ := h
  have eq (j : α) (h : j ≠ i) : c j = a j ∧ c j = b j := by
    have e := I j h
    rcases cube j with ha|hb
    · exact ⟨ha,ha.trans e⟩
    · exact ⟨hb.trans e.symm,hb⟩
  classical
  rcases cube i with ha|hb
  · have E : c=a := funext (fun j => by
      by_cases h : j=i
      · subst j; exact ha
      · exact (eq j h).1)
    exact E.symm ▸ A
  · have E : c=b := funext (fun j => by
      by_cases h : j=i
      · subst j; exact hb
      · exact (eq j h).2)
    exact E.symm ▸ B

def WordAt {α κ : Type*} (pos : α → ℝ) (C : ℝ → κ) (t : ℝ) : α → κ :=
  fun i => C (t+pos i)

def PointwiseRobust {α κ : Type*} (pos : α → ℝ) (R : (α → κ) → Prop)
    (C : ℝ → κ) (ε : ℝ) : Prop :=
  ∀ t (e : α → ℝ), (∀ i, |e i| < ε) → R (fun i => C (t+pos i+e i))

theorem word_legal {α κ : Type*} {pos : α → ℝ} {R : (α → κ) → Prop}
    {C : ℝ → κ} {ε : ℝ} (pε : 0 < ε) (rob : PointwiseRobust pos R C ε) (t : ℝ) :
    R (WordAt pos C t) := by
  change R (fun i => C (t+pos i))
  simpa using rob t (fun _ => 0) (by intro i; simpa using pε)

private theorem cube_of_close_phases {α κ : Type*} {pos : α → ℝ} {R : (α → κ) → Prop}
    {C : ℝ → κ} {ε : ℝ} (pε : 0 < ε) (rob : PointwiseRobust pos R C ε)
    {t s : ℝ} (εst : |s-t| < ε) :
    ∀ w, Cube (WordAt pos C t) (WordAt pos C s) w → R w := by
  intro w wH
  classical
  let e (i : α) := if w i=WordAt pos C t i then 0 else s-t
  have lo (i : α) : |e i| < ε := by
    unfold e
    split
    · simpa using pε
    · exact εst
  have ww : (fun i => C (t+pos i+e i)) = w := by
    funext i
    unfold e
    split
    · rename_i h
      simpa [WordAt] using h.symm
    · rename_i h
      have W := (wH i).resolve_left h
      rw [show t+pos i+(s-t)=s+pos i by ring]
      exact W.symm
  have h := rob t e lo
  rwa [ww] at h

theorem all_phases_reachable {α κ : Type*} [Fintype α]
    {pos : α → ℝ} {R : (α → κ) → Prop} {C : ℝ → κ} {ε : ℝ}
    (pε : 0 < ε) (rob : PointwiseRobust pos R C ε) (s t : ℝ) :
    Reach R (WordAt pos C s) (WordAt pos C t) := by
  obtain ⟨N,Ngt⟩ := exists_nat_gt (|t-s|/ε)
  have N0 : 0 < (N:ℝ) := (div_nonneg (abs_nonneg _) pε.le).trans_lt Ngt
  let d := (t-s)/(N:ℝ)
  have dsmall : |d| < ε := by
    unfold d
    rw [abs_div,abs_of_pos N0]
    apply (div_lt_iff₀ N0).2
    simpa only [mul_comm] using (div_lt_iff₀ pε).1 Ngt
  have chain (k : ℕ) : Reach R (WordAt pos C s) (WordAt pos C (s+(k:ℝ)*d)) := by
    induction k with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ k ih =>
      apply ih.trans
      apply reach_cube
      apply cube_of_close_phases pε rob
      convert dsmall using 2
      push_cast
      ring
  have finish : s+(N:ℝ)*d=t := by
    unfold d
    rw [mul_comm (N:ℝ), div_mul_cancel₀ _ (ne_of_gt N0)]
    ring
  simpa only [finish] using chain N

theorem core_fixed_along_path {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    {w z : α → Bool} {core : Finset α} (frozen : FrozenCore H w core)
    (path : Reach (Proper H) w z) :
    ∀ v ∈ core, z v=w v := by
  induction path with
  | refl => intro v hv; rfl
  | @tail y z _ step ih =>
    obtain ⟨_,Z,i,I⟩ := step
    intro v hv
    by_cases h : v=i
    · subst v
      by_contra changed
      have changes : z i ≠ w i := changed
      obtain ⟨E,Ee,iE,C,O⟩ := frozen.2 i hv
      obtain ⟨u,uE,no⟩ := Z E Ee (z i)
      have ui : u ≠ i := by rintro rfl; exact no rfl
      have ou : w u≠w i := O u (Finset.mem_erase.mpr ⟨ui,uE⟩)
      have zu : z u=w u := (I u ui).symm.trans (ih u (C uE))
      exact no (zu.trans (by
        cases hh : w i <;> cases hu : w u <;> cases hi : z i <;> simp_all))
    · exact (I v h).symm.trans (ih v hv)

theorem not_robust_of_frozen {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (Hn : H.Nonempty)
    (cert : ∀ w : α → Bool, Proper H w → ∃ core, FrozenCore H w core)
    {pos : α → ℝ} {C : ℝ → Bool} {ε : ℝ} (pε : 0 < ε) :
    ¬PointwiseRobust pos (Proper H) C ε := by
  intro rob
  have at0 := word_legal pε rob 0
  obtain ⟨core,fr⟩ := cert _ at0
  obtain ⟨v,vm⟩ := fr.1
  have constant (x : ℝ) : C x = WordAt pos C 0 v := by
    have path := all_phases_reachable pε rob 0 (x-pos v)
    have E := core_fixed_along_path fr path v vm
    unfold WordAt at E
    rwa [sub_add_cancel] at E
  obtain ⟨e,he⟩ := Hn
  obtain ⟨u,_,N⟩ := at0 e he (WordAt pos C 0 v)
  exact N (constant _)

end PiecewiseRamsey


namespace PiecewiseRamsey

abbrev Word (q : ℕ) (κ : Type*) := Fin q → κ

noncomputable def gridPos {q : ℕ} (i : Fin q) : ℝ := (i.val:ℝ)/(q:ℝ)

def shiftIndex {q : ℕ} (qp : 0 < q) (z : ℤ) (i : Fin q) : Fin q :=
  ⟨(((i.val:ℤ)+z)%(q:ℤ)).toNat, by
    have Q : 0 < (q:ℤ) := by exact_mod_cast qp
    apply (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt Q))).mpr
    exact Int.emod_lt_of_pos _ Q⟩

def shift {q : ℕ} {κ : Type*} (qp : 0 < q) (z : ℤ) (w : Word q κ) : Word q κ :=
  fun i => w (shiftIndex qp z i)

theorem shiftIndex_coe {q : ℕ} (qp : 0 < q) (z : ℤ) (i : Fin q) :
    ((shiftIndex qp z i).val:ℤ)=((i.val:ℤ)+z)%(q:ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt qp))

theorem shiftIndex_add {q : ℕ} (qp : 0 < q) (z w : ℤ) (i : Fin q) :
    shiftIndex qp w (shiftIndex qp z i)=shiftIndex qp (z+w) i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [shiftIndex_coe,shiftIndex_coe,shiftIndex_coe]
  calc
    (((((i.val:ℤ)+z)%(q:ℤ))+w)%(q:ℤ)) =
        ((((i.val:ℤ)+z)%(q:ℤ)+w%(q:ℤ))%(q:ℤ)) := by
      conv_lhs => rw [Int.add_emod]
      rw [Int.emod_emod]
    _ = ((i.val:ℤ)+z+w)%(q:ℤ) := (Int.add_emod _ _ _).symm
    _ = _ := by rw [add_assoc]

theorem shiftIndex_zero {q : ℕ} (qp : 0 < q) (i : Fin q) : shiftIndex qp 0 i=i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [shiftIndex_coe,add_zero,Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le i.val)
    (by exact_mod_cast i.isLt)]

theorem shiftIndex_mult {q : ℕ} (qp : 0 < q) (z : ℤ) (i : Fin q) :
    shiftIndex qp ((q:ℤ)*z) i=i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [shiftIndex_coe, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le i.val) (by exact_mod_cast i.isLt)]

theorem shift_zero {q : ℕ} {κ : Type*} (qp : 0 < q) (w : Word q κ) : shift qp 0 w=w := by
  funext i
  simp only [shift,shiftIndex_zero]

theorem shift_mult {q : ℕ} {κ : Type*} (qp : 0 < q) (z : ℤ) (w : Word q κ) :
    shift qp ((q:ℤ)*z) w=w := by
  funext i
  simp only [shift,shiftIndex_mult]

theorem shift_add {q : ℕ} {κ : Type*} (qp : 0 < q) (z w : ℤ) (x : Word q κ) :
    shift qp z (shift qp w x)=shift qp (z+w) x := by
  funext i
  simp only [shift,shiftIndex_add]

def Invariant {q : ℕ} {κ : Type*} (qp : 0 < q) (R : Word q κ → Prop) : Prop :=
  ∀ z w, R w → R (shift qp z w)

theorem shift_step {q : ℕ} {κ : Type*} {qp : 0 < q} {R : Word q κ → Prop}
    (Inv : Invariant qp R) (z : ℤ) {a b : Word q κ} (h : Step R a b) :
    Step R (shift qp z a) (shift qp z b) := by
  obtain ⟨A,B,i,I⟩ := h
  refine ⟨Inv z _ A,Inv z _ B,shiftIndex qp (-z) i,?_⟩
  intro j J
  apply I
  intro e
  apply J
  have en := congrArg (shiftIndex qp (-z)) e
  rwa [shiftIndex_add,add_neg_cancel,shiftIndex_zero] at en

def PeriodOne {κ : Type*} (C : ℝ → κ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), C (t+k)=C t

theorem phase_shift {q : ℕ} {κ : Type*} {C : ℝ → κ} (qp : 0 < q)
    (per : PeriodOne C) (t : ℝ) (z : ℤ) :
    WordAt gridPos C (t+(z:ℝ)/q) = shift qp z (WordAt gridPos C t) := by
  funext i
  let j := shiftIndex qp z i
  let m := ((i.val:ℤ)+z)/(q:ℤ)
  have E : (j.val:ℤ)+(q:ℤ)*m=(i.val:ℤ)+z := by
    change ((shiftIndex qp z i).val:ℤ)+(q:ℤ)*m=(i.val:ℤ)+z
    rw [shiftIndex_coe]
    exact Int.emod_add_mul_ediv _ _
  have ER : (j.val:ℝ)+(q:ℝ)*m=(i.val:ℝ)+z := by exact_mod_cast E
  have q0 : (q:ℝ)≠0 := by exact_mod_cast ne_of_gt qp
  have X : t+(z:ℝ)/q+(i.val:ℝ)/q=t+(j.val:ℝ)/q+m := by
    field_simp
    linarith only [ER]
  change C (t+(z:ℝ)/q+(i.val:ℝ)/q)=C (t+(j.val:ℝ)/q)
  rw [X,per]

def HasCyclicPath {q : ℕ} {κ : Type*} (qp : 0 < q) (R : Word q κ → Prop) : Prop :=
  ∃ (L : ℕ) (u : ℕ → Word q κ), 0 < L ∧ u L = shift qp 1 (u 0) ∧
    ∀ k < L, Step R (u k) (u (k+1))

private theorem reach_to_word_list {α κ : Type*} {R : (α → κ) → Prop}
    {a b : α → κ} (h : Reach R a b) :
    ∃ (L : ℕ) (u : ℕ → α → κ), u 0=a ∧ u L=b ∧ ∀ k < L, Step R (u k) (u (k+1)) := by
  induction h with
  | refl =>
    exact ⟨0,fun _ => a,rfl,rfl,by omega⟩
  | @tail b c _ step ih =>
    obtain ⟨L,u,head,last,W⟩ := ih
    let u' (k : ℕ) : α → κ := if k ≤ L then u k else c
    refine ⟨L+1,u',by simp [u',head],by simp [u'],?_⟩
    intro k h
    by_cases small : k < L
    · simpa [u',small.le,show k+1 ≤ L by omega] using W k small
    · have eq : k=L := by omega
      subst k
      simpa [u',last] using step

theorem robust_gives_cyclic_path {q : ℕ} {κ : Type*} {qp : 0 < q}
    {R : Word q κ → Prop} {C : ℝ → κ} {ε : ℝ}
    (per : PeriodOne C) (pε : 0 < ε) (rob : PointwiseRobust gridPos R C ε) :
    HasCyclicPath qp R := by
  let w : Word q κ := WordAt gridPos C 0
  have r := all_phases_reachable pε rob 0 ((1:ℝ)/(q:ℝ))
  have endw : WordAt gridPos C ((1:ℝ)/(q:ℝ))=shift qp 1 w := by
    simpa [w] using phase_shift qp per 0 1
  rw [endw] at r
  obtain ⟨L,u,P,Q,F⟩ := reach_to_word_list r
  by_cases L0 : L=0
  · subst L
    have equality : w=shift qp 1 w := P.symm.trans Q
    have legal : R w := word_legal pε rob 0
    exact ⟨1,fun _ => w,by decide,equality,fun _ _ => ⟨legal,legal,⟨0,qp⟩,fun _ _ => rfl⟩⟩
  · exact ⟨L,u,Nat.pos_of_ne_zero L0,by rwa [P],F⟩

end PiecewiseRamsey


namespace PiecewiseRamsey

def stage {q : ℕ} {κ : Type*} (qp : 0 < q)
    (L : ℕ) (u : ℕ → Word q κ) (k : ℤ) : Word q κ :=
  shift qp (k/(L:ℤ)) (u ((k%(L:ℤ)).toNat))

theorem stage_translate {q : ℕ} {κ : Type*} (qp : 0 < q)
    {L : ℕ} (pL : 0 < L) (u : ℕ → Word q κ) (k z : ℤ) :
    stage qp L u (k+(L:ℤ)*z)=shift qp z (stage qp L u k) := by
  have L0 : (L:ℤ)≠0 := by exact_mod_cast ne_of_gt pL
  unfold stage
  rw [Int.add_mul_ediv_left _ _ L0,Int.add_mul_emod_self_left,shift_add,add_comm z]

theorem stage_base {q : ℕ} {κ : Type*} (qp : 0 < q)
    {L : ℕ} (u : ℕ → Word q κ) {k : ℤ} (k0 : 0 ≤ k) (kl : k < L) :
    stage qp L u k = u k.toNat := by
  unfold stage
  rw [Int.emod_eq_of_lt k0 kl,Int.ediv_eq_zero_of_lt k0 kl,shift_zero]

theorem stage_step {q : ℕ} {κ : Type*} {qp : 0 < q}
    {R : Word q κ → Prop} (Inv : Invariant qp R)
    {L : ℕ} (pL : 0 < L) (u : ℕ → Word q κ) (end_u : u L=shift qp 1 (u 0))
    (ok : ∀ k < L, Step R (u k) (u (k+1))) (k : ℤ) :
    Step R (stage qp L u k) (stage qp L u (k+1)) := by
  have Lpos : 0 < (L:ℤ) := by exact_mod_cast pL
  let r := k%(L:ℤ)
  let d := k/(L:ℤ)
  have r0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt Lpos)
  have rl : r < (L:ℤ) := Int.emod_lt_of_pos _ Lpos
  have decom : k=r+(L:ℤ)*d := (Int.emod_add_mul_ediv _ _).symm
  have eqk : stage qp L u k = shift qp d (u r.toNat) := rfl
  have eNext : stage qp L u (k+1)=shift qp d (stage qp L u (r+1)) := by
    rw [show k+1=(r+1)+(L:ℤ)*d by linarith only [decom],stage_translate qp pL]
  rw [eqk,eNext]
  apply shift_step Inv
  have rNat : r.toNat < L := (Int.toNat_lt r0).2 rl
  by_cases a : (r+1) < (L:ℤ)
  · rw [stage_base qp u (by omega) a]
    rw [show (r+1).toNat=r.toNat+1 by omega]
    exact ok _ rNat
  · have eq : r+1 = (L:ℤ) := by omega
    rw [eq,show (L:ℤ)=0+(L:ℤ)*1 by ring,stage_translate qp pL]
    rw [stage_base qp u (by omega) Lpos]
    change Step R (u r.toNat) (shift qp 1 (u 0))
    rw [←end_u, ←show r.toNat+1=L by omega]
    exact ok _ rNat

private theorem floor_shift_nat (x : ℝ) (i L : ℕ) :
    ⌊x+(i:ℝ)*(L:ℝ)⌋ = ⌊x⌋+(L:ℤ)*(i:ℤ) := by
  rw [show (i:ℝ)*(L:ℝ)=(((L:ℤ)*(i:ℤ):ℤ):ℝ) by push_cast; ring,Int.floor_add_intCast]

private theorem shift_at_zero {q : ℕ} {κ : Type*} (qp : 0 < q) (w : Word q κ) (i : Fin q) :
    shift qp (i.val:ℤ) w ⟨0,qp⟩=w i := by
  unfold shift
  congr 1
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [shiftIndex_coe]
  change ((0:ℤ)+(i.val:ℤ))%(q:ℤ)=(i.val:ℤ)
  rw [zero_add,Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le i.val) (by exact_mod_cast i.isLt)]

theorem cyclic_path_gives_robust {q : ℕ} {κ : Type*} {qp : 0 < q}
    {R : Word q κ → Prop} (Inv : Invariant qp R) (path : HasCyclicPath qp R) :
    ∃ (C : ℝ → κ) (ε : ℝ), PeriodOne C ∧ 0 < ε ∧ PointwiseRobust gridPos R C ε := by
  obtain ⟨L,u,L0,end_u,ok⟩ := path
  let W := stage qp L u
  let M := (q:ℝ)*(L:ℝ)
  let C (x : ℝ) := W ⌊M*x⌋ ⟨0,qp⟩
  let ε := 1/(4*M)
  have Qp : 0 < (q:ℝ) := by exact_mod_cast qp
  have Lp : 0 < (L:ℝ) := by exact_mod_cast L0
  have Mp : 0 < M := mul_pos Qp Lp
  have pe : 0 < ε := div_pos (by norm_num) (mul_pos (by norm_num) Mp)
  have Wmove (k z : ℤ) : W (k+(L:ℤ)*z)=shift qp z (W k) := stage_translate qp L0 u k z
  have Cper : PeriodOne C := by
    intro x h
    change W ⌊M*(x+(h:ℝ))⌋ ⟨0,qp⟩=W ⌊M*x⌋ ⟨0,qp⟩
    rw [show M*(x+(h:ℝ))=M*x+(((L:ℤ)*((q:ℤ)*h):ℤ):ℝ) by unfold M; push_cast; ring,
      Int.floor_add_intCast,Wmove,shift_mult]
  refine ⟨C,ε,Cper,pe,?_⟩
  intro t errors good
  let k := ⌊M*(t-ε)⌋
  have Q0 : (q:ℝ)≠0 := ne_of_gt Qp
  have extraction (i : Fin q) : C (t+gridPos i+errors i) = W ⌊M*(t+errors i)⌋ i := by
    unfold C gridPos
    have d : M*(t+(i.val:ℝ)/(q:ℝ)+errors i)=M*(t+errors i)+(i.val:ℝ)*(L:ℝ) := by
      unfold M
      field_simp
      ring
    rw [d,floor_shift_nat,Wmove,shift_at_zero]
  have bounded (i : Fin q) : k ≤ ⌊M*(t+errors i)⌋ ∧ ⌊M*(t+errors i)⌋ < k+2 := by
    have E := abs_lt.mp (good i)
    have sm : M*(t-ε) ≤ M*(t+errors i) :=
      mul_le_mul_of_nonneg_left (by linarith only [E.1]) Mp.le
    have exactWidth : 2*M*ε=(1:ℝ)/2 := by unfold ε; field_simp; norm_num
    have up : M*(t+errors i) < M*(t-ε)+1/2 := by
      have temp := mul_lt_mul_of_pos_left E.2 Mp
      linarith only [temp,exactWidth]
    have fu : M*(t-ε) < (k:ℝ)+1 := Int.lt_floor_add_one _
    refine ⟨Int.floor_mono sm,Int.floor_lt.mpr ?_⟩
    push_cast
    linarith only [up,fu]
  apply cube_legal_of_step R (stage_step Inv L0 u end_u ok k)
  intro i
  change C (t+gridPos i+errors i)=W k i ∨ C (t+gridPos i+errors i)=W (k+1) i
  rw [extraction]
  obtain ⟨lo,hi⟩ := bounded i
  have o : ⌊M*(t+errors i)⌋=k ∨ ⌊M*(t+errors i)⌋=k+1 := by omega
  rcases o with o|o
  · exact Or.inl (by rw [o])
  · exact Or.inr (by rw [o])

theorem rational_reconfiguration_criterion {q : ℕ} {κ : Type*} {qp : 0 < q}
    {R : Word q κ → Prop} (Inv : Invariant qp R) :
    (∃ (C : ℝ → κ) (ε : ℝ), PeriodOne C ∧ 0 < ε ∧ PointwiseRobust gridPos R C ε) ↔
      HasCyclicPath qp R := by
  constructor
  · rintro ⟨C,ε,per,pε,rob⟩
    exact robust_gives_cyclic_path per pε rob
  · exact cyclic_path_gives_robust Inv

end PiecewiseRamsey


namespace PiecewiseRamsey

def NearOrbit {q : ℕ} (H : Finset (Finset (Fin q))) : Prop :=
  ∀ C : ℝ → Bool, PeriodOne C → ∀ ε > 0,
    ∃ (t : ℝ) (e : Fin q → ℝ), (∀ i, |e i| < ε) ∧
      ∃ E ∈ H, ∃ b : Bool, ∀ i ∈ E, C (t+gridPos i+e i)=b

theorem proper_invariant {q : ℕ} {qp : 0 < q} {H : Finset (Finset (Fin q))}
    (orbit : ∀ (z : ℤ) (E : Finset (Fin q)), E ∈ H → E.image (shiftIndex qp z) ∈ H) :
    Invariant qp (Proper H) := by
  intro z w h E Eh b
  obtain ⟨v,vI,V⟩ := h (E.image (shiftIndex qp z)) (orbit z E Eh) b
  obtain ⟨i,iE,rfl⟩ := Finset.mem_image.mp vI
  exact ⟨i,iE,V⟩

private theorem monochrom_of_improper {α : Type*} {H : Finset (Finset α)} {w : α → Bool}
    (h : ¬ Proper H w) : ∃ E ∈ H, ∃ b : Bool, ∀ i ∈ E, w i=b := by
  classical
  by_contra! h'
  apply h
  intro E Ee b
  specialize h' E Ee b
  obtain ⟨i,iE,oo⟩ := h'
  exact ⟨i,iE,oo⟩

theorem nearly_rational_iff_no_cyclic_path {q : ℕ} {qp : 0 < q}
    {H : Finset (Finset (Fin q))}
    (orbit : ∀ (z : ℤ) (E : Finset (Fin q)), E ∈ H → E.image (shiftIndex qp z) ∈ H) :
    NearOrbit H ↔ ¬HasCyclicPath qp (Proper H) := by
  constructor
  · intro h path
    obtain ⟨C,ε,P,pe,W⟩ := cyclic_path_gives_robust (proper_invariant orbit) path
    obtain ⟨t,e,good,E,Ee,b,mono⟩ := h C P ε pe
    obtain ⟨i,iE,no⟩ := W t e good E Ee b
    exact no (mono i iE)
  · intro h C P ε pe
    classical
    by_contra no
    apply h
    apply robust_gives_cyclic_path P pe
    intro t e good
    by_contra h'
    exact no ⟨t,e,good,monochrom_of_improper h'⟩

end PiecewiseRamsey

namespace PiecewiseRamsey

theorem shiftIndex_mod {q : ℕ} (qp : 0 < q) (z : ℤ) (i : Fin q) :
    shiftIndex qp (z%(q:ℤ)) i=shiftIndex qp z i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [shiftIndex_coe,shiftIndex_coe]
  calc
    ((i.val:ℤ)+z%(q:ℤ))%(q:ℤ) =
      ((i.val:ℤ)%(q:ℤ)+z%(q:ℤ))%(q:ℤ) := by
      conv_lhs => rw [Int.add_emod]
      rw [Int.emod_emod]
    _ = _ := (Int.add_emod _ _ _).symm

/-- All grid translates of the specified finite rational patterns.
    A pattern is a finite set of vertices in the common denominator grid. -/
def orbitHull {q : ℕ} (qp : 0 < q) (S : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  Finset.univ.biUnion (fun i : Fin q => S.image (fun E => E.image (shiftIndex qp (i.val:ℤ))))

theorem orbitHull_invariant {q : ℕ} (qp : 0 < q) (S : Finset (Finset (Fin q)))
    (z : ℤ) (E : Finset (Fin q)) (Ee : E ∈ orbitHull qp S) :
    E.image (shiftIndex qp z) ∈ orbitHull qp S := by
  unfold orbitHull at Ee ⊢
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp Ee
  obtain ⟨F,Fm,rfl⟩ := Finset.mem_image.mp h
  let j := shiftIndex qp z i
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨F,Fm,?_⟩⟩
  rw [Finset.image_image]
  congr 1
  funext k
  change shiftIndex qp (j.val:ℤ) k = shiftIndex qp z (shiftIndex qp (i.val:ℤ) k)
  rw [shiftIndex_add]
  change shiftIndex qp ((shiftIndex qp z i).val:ℤ) k = _
  rw [shiftIndex_coe,shiftIndex_mod]

theorem rational_families_near_iff_no_cyclic_path {q : ℕ} (qp : 0 < q)
    (S : Finset (Finset (Fin q))) :
    NearOrbit (orbitHull qp S) ↔ ¬HasCyclicPath qp (Proper (orbitHull qp S)) :=
  nearly_rational_iff_no_cyclic_path (orbitHull_invariant qp S)

end PiecewiseRamsey
