module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite component profiles, potential minimization and the finite-period lower envelope. -/

@[expose] public section

open scoped BigOperators

namespace SparseProfiles

variable {α β : Type*} [Fintype β] [DecidableEq β]

def vCount (v : α → ℕ) (L : List α) := (L.map v).sum

def weight (v e : α → ℕ) (r : ℕ) (a : α) : ℤ :=
  (r : ℤ) * (e a : ℤ) - ((r : ℤ)-1) * (v a : ℤ)

def total (v e : α → ℕ) (r : ℕ) (L : List α) : ℤ := (L.map (weight v e r)).sum

def nColor (col : α → β) (L : List α) (b : β) : ℕ :=
  L.countP (fun a => decide (col a = b))

def profile (d : ℕ) (col : α → β) (L : List α) : β → ℕ :=
  fun b => min d (nColor col L b)

def Exact (d : ℕ) (col : α → β) (L : List α) (P : β → ℕ) :=
  ∀ b, profile d col L b = P b

theorem count_pred_decomp (col : α → β) (L : List α) (p : β → Bool) :
    L.countP (fun a => p (col a)) = ∑ b : β, if p b then nColor col L b else 0 := by
  classical
  induction L with
  | nil => simp [nColor]
  | cons a L ih =>
    have hh (b : β) : (if p b then nColor col (a::L) b else 0) =
        (if p b then nColor col L b else 0) + (if col a = b ∧ p b then 1 else 0) := by
      by_cases hp : p b <;> by_cases he : col a = b <;>
        simp [hp,he,nColor]
    rw [List.countP_cons,ih]
    simp_rw [hh]
    rw [Finset.sum_add_distrib]
    congr 1
    classical
    rw [Finset.sum_eq_single (col a)]
    · simp
    · intro b _ hneq
      simp [Ne.symm hneq]
    · simp

theorem capped_small_total (d : ℕ) (col : α → β) (L : List α) (P : β → ℕ)
    (h : Exact d col L P) :
    L.countP (fun a => decide (P (col a) < d)) ≤ d * Fintype.card β := by
  rw [count_pred_decomp col L (fun b => decide (P b < d))]
  calc
    _ ≤ ∑ _b : β, d := by
      apply Finset.sum_le_sum
      intro b _
      have hh := h b
      change min d (nColor col L b) = P b at hh
      split
      · have hb : P b < d := of_decide_eq_true ‹decide (P b < d) = true›
        omega
      · omega
    _ = _ := by simp [Nat.mul_comm]

theorem weight_identity (v e : α → ℕ) (r : ℕ) (L : List α) :
    total v e r L = (r : ℤ)*(vCount e L : ℤ)-((r : ℤ)-1)*(vCount v L : ℤ) := by
  induction L with
  | nil => simp [total,vCount]
  | cons a L ih =>
    change weight v e r a + total v e r L = _
    rw [ih]
    simp only [vCount,List.map_cons,List.sum_cons,Nat.cast_add,weight]
    ring

theorem bound_weight (v e : α → ℕ) (col : α → β) (r d : ℕ) (hr : 0 < r)
    (P : β → ℕ) (L : List α) (hP : Exact d col L P)
    (hbase : ∀ a, v a ≤ e a+1)
    (hmin : ∀ a, P (col a)=d → v a=e a+1 → r≤v a) :
    -(r : ℤ)*(d * Fintype.card β : ℕ) ≤ total v e r L := by
  let p (a : α) := decide (P (col a)<d)
  have hlim := capped_small_total d col L P hP
  have hd (a : α) (ha : a ∈ L) : P (col a) ≤ d := by
    have hh := hP (col a)
    change min d (nColor col L (col a)) = P (col a) at hh
    omega
  have hlocal (a : α) (ha : a ∈ L) : (if p a then -(r : ℤ) else 0) ≤ weight v e r a := by
    have hb := hbase a
    have hir : (1:ℤ) ≤ r := by omega
    have hB : (v a : ℤ) ≤ (e a : ℤ)+1 := by omega
    have hbd : (r:ℤ)*((v a : ℤ)-1) ≤ (r:ℤ)*(e a : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hsmall := hd a ha
    by_cases h : P (col a)<d
    · simp [p,h,weight]
      nlinarith
    · have hEq : P (col a)=d := by omega
      simp [p,h,weight]
      by_cases heq : v a=e a+1
      · have hh := hmin a hEq heq
        have hhz : (r:ℤ) ≤ v a := by omega
        nlinarith
      · have hh : (v a : ℤ) ≤ e a := by omega
        have hy : (r:ℤ)*(v a : ℤ) ≤ (r:ℤ)*(e a : ℤ) :=
          mul_le_mul_of_nonneg_left hh (by omega)
        nlinarith
  have hsum : -(r : ℤ) * (L.countP p : ℤ) ≤ total v e r L := by
    clear hP hlim hd
    induction L with
    | nil => simp [total]
    | cons a L ih =>
      have ha := hlocal a List.mem_cons_self
      have hh := ih (fun x hx => hlocal x (List.mem_cons_of_mem _ hx))
      rw [List.countP_cons]
      change _ ≤ weight v e r a + total v e r L
      by_cases he : p a <;> simpa [he,Nat.cast_add,left_distrib, add_comm, add_left_comm, add_assoc] using add_le_add ha hh
  have hh : (L.countP p : ℤ) ≤ (d * Fintype.card β : ℕ) := by exact_mod_cast hlim
  exact (mul_le_mul_of_nonpos_left hh (by omega)).trans hsum

omit [Fintype β] in
theorem append_replicate_exact (col : α → β) (d : ℕ) (P : β → ℕ) {L : List α}
    (h : Exact d col L P) (a : α) (ha : P (col a)=d) (n : ℕ) :
    Exact d col (L ++ List.replicate n a) P := by
  intro b
  have hb := h b
  unfold profile nColor at hb ⊢
  simp only [List.countP_append,List.countP_replicate]
  by_cases hc : col a=b
  · subst b
    rw [ha] at hb ⊢
    simp only [eq_self]
    omega
  · simpa [hc] using hb

theorem exact_profile_line (v e : α → ℕ) (col : α → β) (r d : ℕ) (hr : 0 < r)
    (P : β → ℕ) (c : ℕ)
    (hbase : ∀ a, v a ≤ e a+1)
    (hmin : ∀ a, P (col a)=d → v a=e a+1 → r≤v a)
    (htree : ∃ a : α, P (col a)=d ∧ v a=r ∧ v a=e a+1)
    (hreal : ∃ L, Exact d col L P ∧ vCount v L % r=c) :
    ∃ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, n % r=c →
      (∃ L, Exact d col L P ∧ vCount v L=n ∧ total v e r L=B) ∧
      (∀ L, Exact d col L P → vCount v L=n → B≤total v e r L) := by
  classical
  let R (z : ℤ) := ∃ L, Exact d col L P ∧ vCount v L % r=c ∧ total v e r L=z
  obtain ⟨L,hL,hc⟩ := hreal
  obtain ⟨B,⟨L₀,h₀,hc₀,hw₀⟩,hbest⟩ := Int.exists_least_of_bdd (P:=R)
    ⟨-(r:ℤ)*(d*Fintype.card β : ℕ),fun _ ⟨A,hA,_,hA'⟩ => hA' ▸ bound_weight v e col r d hr P A hA hbase hmin⟩
    ⟨total v e r L,⟨L,hL,hc,rfl⟩⟩
  obtain ⟨a,ha,haV,haE⟩ := htree
  refine ⟨B,vCount v L₀,fun n hn hnc => ⟨?_,?_⟩⟩
  · let k := n/r - vCount v L₀/r
    have hq : vCount v L₀/r ≤ n/r := Nat.div_le_div_right hn
    have hnum : vCount v L₀ + k*r = n := by
      have hN := Nat.mod_add_div n r
      have hP := Nat.mod_add_div (vCount v L₀) r
      rw [Nat.mul_comm r] at hN hP
      have hm : (n/r-vCount v L₀/r)*r = n/r*r-(vCount v L₀/r)*r := Nat.sub_mul ..
      have hn' := Nat.mul_le_mul_right r hq
      have hp : vCount v L₀ % r=n % r := hc₀.trans hnc.symm
      dsimp [k]
      omega
    have hw : weight v e r a = 0 := by
      unfold weight
      have hv : (v a : ℤ) = r := by exact_mod_cast haV
      have hE : (v a : ℤ)=(e a : ℤ)+1 := by omega
      nlinarith
    refine ⟨L₀ ++ List.replicate k a,append_replicate_exact col d P h₀ a ha k,?_,?_⟩
    · simpa [vCount,haV] using hnum
    · simpa [total,hw] using hw₀
  · intro A hA hAn
    apply hbest
    exact ⟨A,hA,by simpa [hAn] using hnc,rfl⟩

end SparseProfiles

namespace SparseProfiles

variable {α β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]

omit [Fintype β] in
theorem min_sum_min (d : ℕ) (s : Finset β) (f : β → ℕ) :
    min d (∑ b ∈ s, f b) = min d (∑ b ∈ s, min d (f b)) := by
  classical
  have hadd (a b : ℕ) : min d (a+b)=min d (min d a+min d b) := by omega
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    calc
      _ = min d (min d (f x) + min d (∑ b ∈ s, f b)) := hadd _ _
      _ = min d (min d (f x) + min d (∑ b ∈ s, min d (f b))) := by rw [ih]
      _ = _ := by symm; simpa using hadd (min d (f x)) (∑ b ∈ s, min d (f b))

theorem min_count_pred (d : ℕ) (col : α → β) (L : List α) (p : β → Bool) :
    min d (L.countP (fun a => p (col a))) =
      min d (∑ b : β, if p b then profile d col L b else 0) := by
  rw [count_pred_decomp, min_sum_min]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hp : p b <;> simp [hp,profile]

theorem mode_map (d : ℕ) (col : α → β) (f : β → γ) {L R : List α}
    (h : ∀ b, profile d col L b=profile d col R b) :
    ∀ c, profile d (fun a => f (col a)) L c = profile d (fun a => f (col a)) R c := by
  intro c
  unfold profile nColor
  let p : β → Bool := fun b => decide (f b=c)
  change min d (L.countP (fun a => p (col a))) = min d (R.countP (fun a => p (col a)))
  rw [min_count_pred, min_count_pred]
  simp_rw [h]

omit [Fintype β] in
theorem mode_remove (d : ℕ) (col : α → β)
    {G G' H H' : List α} {a b : α} (ha : col a=col b)
    (h : ∀ c, profile (d+1) col (G++a::G') c=profile (d+1) col (H++b::H') c) :
    ∀ c, profile d col (G++G') c=profile d col (H++H') c := by
  intro c
  have hc := h c
  simp only [profile,nColor,List.countP_append,List.countP_cons,ha] at hc ⊢
  have hb : (if decide (col b = c) = true then (1:ℕ) else 0) ≤ 1 := by split <;> decide
  omega

end SparseProfiles

namespace SparseProfiles

variable {α β : Type*} [Fintype β] [DecidableEq β]

def AffineOrder (v e : α → ℕ) (d : ℕ) (col : α → β) (P : β → ℕ)
    (r n : ℕ) (z : ℤ) : Prop :=
  (∃ L, Exact d col L P ∧ vCount v L=n ∧ total v e r L=z) ∧
  ∀ L, Exact d col L P → vCount v L=n → z≤total v e r L

def NotRealized (v : α → ℕ) (d : ℕ) (col : α → β) (P : β → ℕ)
    (r c : ℕ) : Prop :=
  ¬ ∃ L, Exact d col L P ∧ vCount v L % r=c

def AllLarge (v e : α → ℕ) (d : ℕ) (col : α → β) (P : β → ℕ) : Prop :=
  ∀ L, Exact d col L P → vCount v L ≤ vCount e L + d * Fintype.card β

theorem profile_dichotomy (v e : α → ℕ) (col : α → β) (d : ℕ) (P : β → ℕ)
    (hbase : ∀ a, v a ≤ e a+1) :
    AllLarge v e d col P ∨
      ∃ (r N : ℕ), 0 < r ∧ ∀ c : Fin r,
        NotRealized v d col P r c.1 ∨
          ∃ z, ∀ n ≥ N, n % r=c.1 → AffineOrder v e d col P r n z := by
  classical
  by_cases h : ∃ a : α, P (col a)=d ∧ v a=e a+1
  · have H : ∃ r : ℕ, ∃ a : α, P (col a)=d ∧ v a=r ∧ v a=e a+1 := by
      obtain ⟨a,ha,ha'⟩ := h
      exact ⟨v a,a,ha,rfl,ha'⟩
    let r := Nat.find H
    obtain ⟨a,hap,hav,hae⟩ := Nat.find_spec H
    have hr : 0 < r := by omega
    have hmin (a : α) (ha : P (col a)=d) (he : v a=e a+1) : r≤v a :=
      Nat.find_min' H ⟨a,ha,rfl,he⟩
    have one (c : Fin r) : ∃ (z : ℤ) (N : ℕ),
        NotRealized v d col P r c.1 ∨
          ∀ n ≥ N, n % r=c.1 → AffineOrder v e d col P r n z := by
      by_cases hc : NotRealized v d col P r c.1
      · exact ⟨0,0,.inl hc⟩
      · obtain ⟨z,N,hN⟩ := exact_profile_line v e col r d hr P c.1 hbase hmin ⟨a,hap,hav,hae⟩
          ((not_not.mp hc))
        exact ⟨z,N,.inr hN⟩
    choose z N hN using one
    refine .inr ⟨r, Finset.univ.sup N, hr, fun c => ?_⟩
    rcases hN c with h | h
    · exact .inl h
    · exact .inr ⟨z c,fun n hn hc => h n ((Finset.le_sup (f:=N) (Finset.mem_univ c)).trans hn) hc⟩
  · left
    intro L hP
    let p (a : α) := decide (P (col a)<d)
    have hlim := capped_small_total d col L P hP
    have hlocal (a : α) (ha : a ∈ L) : v a ≤ e a + if p a then 1 else 0 := by
      by_cases hc : P (col a)<d
      · simpa [p,hc] using hbase a
      · have hh := hP (col a)
        change min d (nColor col L (col a)) = P (col a) at hh
        have hdc : P (col a)=d := by omega
        have hne : v a ≠ e a+1 := fun he => h ⟨a,hdc,he⟩
        have hb := hbase a
        simp [p,hc]
        omega
    have hsum : vCount v L ≤ vCount e L + L.countP p := by
      clear hP hlim
      induction L with
      | nil => simp [vCount]
      | cons a L ih =>
        have ha := hlocal a List.mem_cons_self
        have hh := ih (fun x hx => hlocal x (List.mem_cons_of_mem _ hx))
        simp only [vCount,List.map_cons,List.sum_cons,List.countP_cons] at hh ⊢
        omega
    exact hsum.trans (Nat.add_le_add_left hlim _)

end SparseProfiles

namespace SparseProfiles

variable {α β : Type*} [Fintype β] [DecidableEq β]

abbrev Line := ℕ × ℕ × ℤ
def ReadyLine (r n : ℕ) (w : Line) := w.1=r ∧ n % w.1=w.2.1

theorem finite_plan_for_profile (v e : α → ℕ) (col : α → β) (d : ℕ) (P : β → ℕ)
    (hbase : ∀ a, v a ≤ e a+1) :
    ∃ (W : Finset Line) (N : ℕ),
      (∀ w ∈ W, 0 < w.1 ∧ ∀ n ≥ N, n % w.1=w.2.1 → AffineOrder v e d col P w.1 n w.2.2) ∧
      (∀ L : List α, Exact d col L P → N≤vCount v L → vCount e L + d * Fintype.card β < vCount v L →
          ∃ w ∈ W, vCount v L % w.1=w.2.1) := by
  classical
  rcases profile_dichotomy v e col d P hbase with hh | ⟨r,N,hr,hN⟩
  · exact ⟨∅,0,by simp,fun L hL _ h => (Nat.not_lt_of_ge (hh L hL) h).elim⟩
  · let good (c : Fin r) := ¬NotRealized v d col P r c.1
    let Z (c : Fin r) : ℤ := if h : good c then Classical.choose ((hN c).resolve_left h) else 0
    let W := (Finset.univ.filter good).image fun c : Fin r => (r,c.1,Z c)
    have hZ (c : Fin r) (hc : good c) : ∀ n ≥ N, n % r=c.1 →
        AffineOrder v e d col P r n (Z c) := by
      simpa only [Z,dite_eq_left hc] using Classical.choose_spec ((hN c).resolve_left hc)
    refine ⟨W,N,?_,?_⟩
    · intro w hw
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨hr,hZ c (Finset.mem_filter.mp hc).2⟩
    · intro L hL _ _
      let c : Fin r := ⟨vCount v L % r,Nat.mod_lt _ hr⟩
      have hc : good c := fun h => h ⟨L,hL,rfl⟩
      exact ⟨(r,c.1,Z c),Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩,rfl⟩

theorem finite_lower_envelope (v e : α → ℕ) (col : α → β)
    (d : ℕ) (A : List α → Prop)
    (hbase : ∀ a, v a ≤ e a+1)
    (hA : ∀ L R, (∀ b, profile d col L b=profile d col R b) → A L → A R) :
    ∃ (Ws : Finset Line) (N : ℕ),
      (∀ w ∈ Ws, 0 < w.1 ∧ ∀ n ≥ N, n%w.1=w.2.1 →
        ∃ L, A L ∧ vCount v L=n ∧ total v e w.1 L=w.2.2) ∧
      (∀ L, A L → N≤vCount v L → vCount e L+d*Fintype.card β<vCount v L →
        ∃ w ∈ Ws, vCount v L % w.1=w.2.1 ∧ w.2.2≤total v e w.1 L) := by
  classical
  let T := β → Fin (d+1)
  have one (p : T) := finite_plan_for_profile v e col d (fun b => (p b).1) hbase
  choose W N hW using one
  let S : Finset T := Finset.univ.filter fun p => ∃ L, A L ∧ Exact d col L (fun b => (p b).1)
  let Ws := S.biUnion W
  let M := (Finset.univ : Finset T).sup N
  refine ⟨Ws,M,?_,?_⟩
  · intro w hw
    obtain ⟨p,hp,hw'⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨J,hJ,hJ'⟩ := (Finset.mem_filter.mp hp).2
    have hh := (hW p).1 w hw'
    refine ⟨hh.1,fun n hn hc => ?_⟩
    obtain ⟨L,hL,hLn,hLt⟩ := (hh.2 n ((Finset.le_sup (f:=N) (Finset.mem_univ p)).trans hn) hc).1
    exact ⟨L,hA J L (fun b => (hJ' b).trans (hL b).symm) hJ,hLn,hLt⟩
  · intro L hL hN he
    let p : T := fun b => ⟨profile d col L b, by unfold profile; omega⟩
    have hp : Exact d col L (fun b => (p b).1) := fun _ => rfl
    have hp' : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,L,hL,hp⟩
    have hNb : N p ≤ vCount v L := (Finset.le_sup (f:=N) (Finset.mem_univ p)).trans hN
    obtain ⟨w,hw,hm⟩ := (hW p).2 L hp hNb he
    have hh := (hW p).1 w hw
    exact ⟨w,Finset.mem_biUnion.mpr ⟨p,hp',hw⟩,hm,(hh.2 _ hNb hm).2 L hp rfl⟩

end SparseProfiles

namespace SparseProfiles

private theorem compare_charge (n a b r s : ℕ) (z w : ℤ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (hSame : r=s → z≤w)
    (hCross : (s:ℤ)*z-(r:ℤ)*w ≤ n)
    (hA : (r:ℤ)*a-((r:ℤ)-1)*n=z)
    (hB : w≤(s:ℤ)*b-((s:ℤ)-1)*n) : a ≤ b := by
  have hr' : (0:ℤ)<r := by omega
  have hs' : (0:ℤ)<s := by omega
  have huv : (s:ℤ)*z-(r:ℤ)*w ≤ ((s:ℤ)-(r:ℤ))*n := by
    by_cases h : r=s
    · subst s
      have hh := mul_le_mul_of_nonneg_left (hSame rfl) hr'.le
      simpa using sub_nonpos.mpr hh
    · have hpos : (1:ℤ) ≤ (s:ℤ)-r := by omega
      exact hCross.trans (by
        simpa using mul_le_mul_of_nonneg_right hpos (Int.natCast_nonneg n))
  have hap := congrArg (fun x : ℤ => (s:ℤ)*x) hA
  have hbp := mul_le_mul_of_nonneg_left hB hr'.le
  have hz : ((r:ℤ)*(s:ℤ))*(a:ℤ) ≤ ((r:ℤ)*(s:ℤ))*(b:ℤ) := by
    nlinarith
  exact_mod_cast (le_of_mul_le_mul_left hz (mul_pos hr' hs'))

theorem periodic_from_envelope {α : Type*} (v e : α → ℕ) (A : List α → Prop)
    (Ws : Finset Line) (N B : ℕ)
    (hw : ∀ w ∈ Ws, 0 < w.1 ∧ ∀ n ≥ N, n % w.1=w.2.1 →
        ∃ L, A L ∧ vCount v L=n ∧ total v e w.1 L=w.2.2)
    (hl : ∀ L, A L → N ≤ vCount v L → vCount e L+B < vCount v L →
      ∃ w ∈ Ws, vCount v L % w.1=w.2.1 ∧ w.2.2≤total v e w.1 L) :
    ∃ (M N' : ℕ), 0 < M ∧ ∀ c : Fin M,
      (∀ L, A L → N' ≤ vCount v L → vCount v L % M=c.1 → vCount v L≤vCount e L+B) ∨
      ∃ (r : ℕ) (z : ℤ), 0 < r ∧ ∀ n ≥ N', n % M=c.1 →
        ∃ L, A L ∧ vCount v L=n ∧ total v e r L=z ∧ vCount e L+B<n ∧
          ∀ L', A L' → vCount v L'=n → vCount e L≤vCount e L' := by
  classical
  let M := ∏ w ∈ Ws, w.1
  let Small := Ws.sup fun w => w.2.2.natAbs + w.1*(B+1)
  let Cross := (Ws.product Ws).sup fun w =>
    ((w.2.1:ℤ)*w.1.2.2 - (w.1.1:ℤ)*w.2.2.2).natAbs
  let N' := max N (max Small Cross)
  have hprod (S : Finset Line) (hS : ∀ w ∈ S, 0<w.1) : 0 < ∏ w ∈ S, w.1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert u U hu ih =>
      rw [Finset.prod_insert hu]
      exact Nat.mul_pos (hS u (Finset.mem_insert_self _ _))
        (ih fun w hw => hS w (Finset.mem_insert_of_mem hw))
  have hM : 0 < M := hprod Ws fun w hmem => (hw w hmem).1
  have hdvd (w : Line) (hmem : w ∈ Ws) : w.1 ∣ M := Finset.dvd_prod_of_mem Prod.fst hmem
  have hmod (w : Line) (hmem : w ∈ Ws) {n : ℕ} {a : Fin M} (h : n%M=a.1) :
      a.1 % w.1 = n % w.1 := by rw [← h, Nat.mod_mod_of_dvd _ (hdvd w hmem)]
  refine ⟨M,N',hM,fun c => ?_⟩
  let S := Ws.filter fun w => c.1 % w.1 = w.2.1
  by_cases hS : S.Nonempty
  · have hh (w : Line) (h : w ∈ S) : w ∈ Ws ∧ c.1 % w.1=w.2.1 := Finset.mem_filter.mp h
    obtain ⟨u,hu,hu'⟩ := Finset.exists_min_image S Prod.fst hS
    let T := S.filter fun w => w.1=u.1
    have hT : T.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
    obtain ⟨w,hwT,hw_z⟩ := Finset.exists_min_image T (fun x => x.2.2) hT
    obtain ⟨hwS,hw_u⟩ := Finset.mem_filter.mp hwT
    obtain ⟨hwM,hw_c⟩ := hh w hwS
    have hwpos := (hw w hwM).1
    refine .inr ⟨w.1,w.2.2,hwpos,fun n hn hnc => ?_⟩
    have hnbase : N≤n := by omega
    obtain ⟨L,hL,hLn,hLt⟩ := (hw w hwM).2 n hnbase ((hmod w hwM hnc).symm.trans hw_c)
    have hboundN : w.2.2.natAbs+w.1*(B+1) ≤ n :=
      (Finset.le_sup (f:=fun a => a.2.2.natAbs+a.1*(B+1)) hwM).trans (by omega)
    have hsmall : vCount e L + B < n := by
      have hxb : (w.2.2.natAbs : ℤ)+(w.1:ℤ)*((B:ℤ)+1)≤n := by exact_mod_cast hboundN
      have hformula := (weight_identity v e w.1 L).symm.trans hLt
      rw [hLn] at hformula
      have hab : w.2.2≤(w.2.2.natAbs:ℤ) := Int.le_natAbs
      have hh' : (w.1:ℤ)*((vCount e L : ℤ)+B+1)≤(w.1:ℤ)*n := by nlinarith
      have hh'' := le_of_mul_le_mul_left hh' (show (0:ℤ)<(w.1:ℤ) by exact_mod_cast hwpos)
      omega
    refine ⟨L,hL,hLn,hLt,hsmall,fun J hJ hJn => ?_⟩
    by_cases hcheap : vCount e J+B<vCount v J
    · obtain ⟨a,ha,ha_mod,ha_tot⟩ := hl J hJ (by omega) hcheap
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, (hmod a ha hnc).trans (hJn ▸ ha_mod)⟩
      have hCross : (a.1:ℤ)*w.2.2-(w.1:ℤ)*a.2.2 ≤ n := by
        have hNcross : Cross≤n := by omega
        have hm : (w,a) ∈ Ws.product Ws := Finset.mem_product.mpr ⟨hwM,ha⟩
        have hh' := Finset.le_sup
          (f:=fun a : Line × Line => ((a.2.1:ℤ)*a.1.2.2-(a.1.1:ℤ)*a.2.2.2).natAbs) hm
        have hhc := hh'.trans hNcross
        exact Int.le_natAbs.trans (by exact_mod_cast hhc)
      have hEq : (w.1:ℤ)*(vCount e L : ℤ)-((w.1:ℤ)-1)*n=w.2.2 := by
        simpa only [weight_identity,hLn] using hLt
      have hJ' : a.2.2≤(a.1:ℤ)*(vCount e J : ℤ)-((a.1:ℤ)-1)*n := by
        simpa only [weight_identity,hJn] using ha_tot
      exact compare_charge n _ _ w.1 a.1 _ _ hwpos (hw a ha).1
        (hw_u ▸ hu' a haS) (fun he => hw_z a (Finset.mem_filter.mpr ⟨haS, he.symm.trans hw_u⟩))
        hCross hEq hJ'
    · omega
  · left
    intro L hL hn hnmod
    by_contra! hcheap
    obtain ⟨w,hw',hm,_⟩ := hl L hL (by omega) hcheap
    exact hS ⟨w,Finset.mem_filter.mpr ⟨hw',(hmod w hw' hnmod).trans hm⟩⟩

end SparseProfiles
