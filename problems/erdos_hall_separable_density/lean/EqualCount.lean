module

public import problems.erdos_hall_separable_density.lean.Alternation
public import Mathlib.Data.Fin.Rev

@[expose] public section
open Finset Function
namespace ErdosHall
noncomputable section

/-- On equal-size increasing lists beginning at 1, strict interlocking and
no subsequent common point force a consistent alternating orientation. -/
theorem oriented_lists {k:ℕ} (hk:4 ≤ k) (f g:Fin k→ℕ)
    (hf:StrictMono f) (hg:StrictMono g) (hf0:f ⟨0,by omega⟩=1) (hg0:g ⟨0,by omega⟩=1)
    (hd:∀ i j : Fin k,0 < i.val → 0 < j.val → f i≠g j)
    (hfg:∀ i j:Fin k,0 < i.val → i < j → ∃ l:Fin k, f i < g l ∧ g l < f j)
    (hgf:∀ i j:Fin k,0 < i.val → i < j → ∃ l:Fin k, g i < f l ∧ f l < g j)
    (hfirst:f ⟨1,by omega⟩ < g ⟨1,by omega⟩) :
    (∀ i:Fin k,0 < i.val → f i < g i) ∧
    (∀ i j:Fin k,0 < i.val → i.val+1=j.val → g i < f j) := by
  have hpos : ∀ i:Fin k, 0 < i.val → f i < g i := by
    have H : ∀ t:ℕ,∀ ht:t < k,0 < t → f ⟨t,ht⟩ < g ⟨t,ht⟩ := by
      intro t
      induction t with
      | zero => intro ht h; omega
      | succ t ih =>
        intro ht hpos
        by_cases ht0 : t=0
        · subst t; exact hfirst
        let i:Fin k:=⟨t,by omega⟩
        let j:Fin k:=⟨t+1,ht⟩
        have hprev : f i < g i := ih _ (by omega)
        change f j < g j
        by_contra hn
        have hglt : g j < f j := lt_of_le_of_ne (by omega) (Ne.symm (hd j j (by dsimp [j];omega) (by dsimp [j];omega)))
        obtain ⟨l,h1,h2⟩ := hgf i j (by dsimp [i];omega) (by change t < t+1;omega)
        have hi : i < l := hf.lt_iff_lt.mp (hprev.trans h1)
        have hj : l < j := hf.lt_iff_lt.mp (h2.trans hglt)
        change t < l.val at hi
        change l.val < t+1 at hj
        omega
    intro i hi; exact H i.val i.isLt hi
  have hcross : ∀ t:ℕ,∀ ht:t+1 < k,0 < t → g ⟨t,by omega⟩ < f ⟨t+1,ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht ht0
      let i:Fin k:=⟨t,by omega⟩
      let j:Fin k:=⟨t+1,ht⟩
      obtain ⟨l,h1,h2⟩ := hfg i j ht0 (by change t < t+1;omega)
      change g i < f j
      by_cases hil:i ≤ l
      · exact (hg.monotone hil).trans_lt h2
      · have hil' : l.val < t := by change ¬t ≤ l.val at hil; omega
        by_cases hl0:l.val=0
        · have hl : l=⟨0,by omega⟩ := Fin.ext hl0
          have hf1 : 1 ≤ f i := by rw [←hf0]; exact hf.monotone (by change 0 ≤ t;omega)
          rw [hl,hg0] at h1
          omega
        · have hl1 : l.val+1 < k := by omega
          have hp := ih l.val hil' hl1 (by omega)
          have hli : (⟨l.val+1,hl1⟩:Fin k) ≤ i := by change l.val+1 ≤ t;omega
          exact ((not_lt_of_ge ((hp.trans_le (hf.monotone hli)).le)) h1).elim
  refine ⟨hpos,?_⟩
  intro i j hi hij
  have hj : j=⟨i.val+1,by omega⟩ := Fin.ext hij.symm
  rw [hj]
  exact hcross i.val (by omega) hi

/-- Enumerate every positive divisor, including 1. -/
def divEnum (n k:ℕ) (h:tau n=k) : Fin k ↪o ℕ := n.divisors.orderEmbOfFin h

theorem enum_mem {n k:ℕ} (h:tau n=k) (i:Fin k) : divEnum n k h i∈n.divisors := orderEmbOfFin_mem _ h i

theorem enum_dvd {n k:ℕ} (h:tau n=k) (i:Fin k) : divEnum n k h i∣n := Nat.dvd_of_mem_divisors (enum_mem h i)

theorem enum_pos {n k:ℕ} (h:tau n=k) (i:Fin k) : 0 < divEnum n k h i := Nat.pos_of_mem_divisors (enum_mem h i)

theorem enum_first {n k:ℕ} (hn:0 < n) (h:tau n=k) (hk:0 < k) : divEnum n k h ⟨0,hk⟩=1 := by
  unfold divEnum
  rw [orderEmbOfFin_zero h hk]
  apply le_antisymm
  · exact min'_le _ 1 (Nat.one_mem_divisors.mpr (ne_of_gt hn))
  · exact Nat.pos_of_mem_divisors (min'_mem _ _)

theorem enum_last {n k:ℕ} (hn:0 < n) (h:tau n=k) (hk:0 < k) : divEnum n k h ⟨k-1,by omega⟩=n := by
  unfold divEnum
  rw [orderEmbOfFin_last h hk]
  apply le_antisymm
  · exact Nat.divisor_le (max'_mem _ _)
  · exact le_max' _ n (Nat.mem_divisors_self n (ne_of_gt hn))

/-- Complementary ranks multiply to n. -/
theorem enum_complement {n k:ℕ} (hn:0 < n) (h:tau n=k) (i:Fin k) :
    divEnum n k h i * divEnum n k h i.rev=n := by
  let E:=divEnum n k h
  let F : Fin k→ℕ := fun j=>n/E j.rev
  have hF (j:Fin k) : F j∈n.divisors := by
    have hdiv := enum_dvd h j.rev
    have he := Nat.mul_div_cancel' hdiv
    apply Nat.mem_divisors.mpr
    exact ⟨⟨E j.rev,by rw [mul_comm];exact he.symm⟩,ne_of_gt hn⟩
  have hmono : StrictMono F := by
    intro a b hab
    have hrev : b.rev < a.rev := by rw [Fin.rev_lt_rev];exact hab
    have hab' := E.strictMono hrev
    have ha := Nat.mul_div_cancel' (enum_dvd h a.rev)
    have hb := Nat.mul_div_cancel' (enum_dvd h b.rev)
    change E a.rev*F a=n at ha
    change E b.rev*F b=n at hb
    have hp : 0 < F a := Nat.pos_of_mem_divisors (hF a)
    by_contra hle
    have h1 := Nat.mul_lt_mul_of_pos_right hab' hp
    have h2 := Nat.mul_le_mul_left (E b.rev) (show F b ≤ F a by omega)
    omega
  have eqF : F=E := orderEmbOfFin_unique h hF hmono
  have H := congrFun eqF i.rev
  change n/E i.rev.rev=E i.rev at H
  rw [Fin.rev_rev] at H
  rw [←H]
  exact Nat.mul_div_cancel' (enum_dvd h i)

/-- Quantitative comparison of total sizes from distinct first nontrivial
entries, using complementary ranks. -/
theorem total_ratio {a b c d N M P:ℕ} (ha:0 < a) (hc:0 < c) (hab:a < b) (hcd:c < d)
    (hN:a*c=N) (hM:b*d=M) (haP:a ≤ P) : (P+1)*N < P*M := by
  have h1 : N*b < M*a := by
    rw [←hN,←hM]
    calc
      a*c*b = a*b*c := by ring
      _ < a*b*d := Nat.mul_lt_mul_of_pos_left hcd (Nat.mul_pos ha (ha.trans hab))
      _ = b*d*a := by ring
  have h2 : N*(a+1) ≤ N*b := Nat.mul_le_mul_left N (by omega)
  have h3 : N*(a+1) < M*a := h2.trans_lt h1
  have hMN : N < M := by
    rw [←hN,←hM]
    exact (Nat.mul_lt_mul_of_pos_right hab hc).trans (Nat.mul_lt_mul_of_pos_left hcd (ha.trans hab))
  have h3' : (N:ℤ)*((a:ℤ)+1) < (M:ℤ)*a := by exact_mod_cast h3
  have hMN' : (N:ℤ) < M := by exact_mod_cast hMN
  have haP' : (a:ℤ) ≤ P := by exact_mod_cast haP
  have h4 := mul_le_mul_of_nonneg_right haP' (sub_nonneg.mpr hMN'.le)
  have h5 : ((P:ℤ)+1)*N < (P:ℤ)*M := by nlinarith
  exact_mod_cast h5


/-- Divisor ranks satisfy the generic strict alternation in the appropriate orientation. -/
theorem enum_oriented {n m k:ℕ} (hn:0 < n) (hm:0 < m) (hk:4 ≤ k)
    (hnk:tau n=k) (hmk:tau m=k) (h:Interlock m n)
    (hfirst:divEnum n k hnk ⟨1,by omega⟩ < divEnum m k hmk ⟨1,by omega⟩) :
    let f:=divEnum n k hnk
    let g:=divEnum m k hmk
    (∀ i:Fin k,0 < i.val → f i < g i) ∧
    (∀ i j:Fin k,0 < i.val → i.val+1=j.val → g i < f j) := by
  let f:=divEnum n k hnk
  let g:=divEnum m k hmk
  have hf0 := enum_first hn hnk (by omega)
  have hg0 := enum_first hm hmk (by omega)
  have hf1 (i:Fin k) (hi:0 < i.val) : 1 < f i := by rw [←hf0]; exact f.strictMono (by change 0 < i.val;exact hi)
  have hg1 (i:Fin k) (hi:0 < i.val) : 1 < g i := by rw [←hg0]; exact g.strictMono (by change 0 < i.val;exact hi)
  have hd (i j:Fin k) (hi:0 < i.val) (_hj:0 < j.val) : f i≠g j := by
    intro eq
    have H := common_divisor_one hm hn h (by omega : 4 ≤ tau n) (by rw [eq]; exact enum_dvd hmk j) (enum_dvd hnk i)
    exact (ne_of_gt (hf1 i hi)) H
  have hfg (i j:Fin k) (hi:0 < i.val) (hij:i < j) : ∃ l:Fin k,f i < g l ∧ g l < f j := by
    obtain ⟨d,hd,hid,hdj⟩ := h.1 (f i) (f j) (hf1 i hi) ((hf1 i hi).trans (f.strictMono hij)) (enum_dvd hnk i) (enum_dvd hnk j) (f.strictMono hij)
    have he : d∈Set.range g := by
      change d∈Set.range (m.divisors.orderEmbOfFin hmk)
      exact (range_orderEmbOfFin m.divisors (show m.divisors.card=k from hmk)).symm ▸ (Nat.mem_divisors.mpr ⟨hd,ne_of_gt hm⟩)
    obtain ⟨l,rfl⟩ := he
    exact ⟨l,hid,hdj⟩
  have hgf (i j:Fin k) (hi:0 < i.val) (hij:i < j) : ∃ l:Fin k,g i < f l ∧ f l < g j := by
    obtain ⟨d,hd,hid,hdj⟩ := h.2 (g i) (g j) (hg1 i hi) ((hg1 i hi).trans (g.strictMono hij)) (enum_dvd hmk i) (enum_dvd hmk j) (g.strictMono hij)
    have he : d∈Set.range f := by
      change d∈Set.range (n.divisors.orderEmbOfFin hnk)
      exact (range_orderEmbOfFin n.divisors (show n.divisors.card=k from hnk)).symm ▸ (Nat.mem_divisors.mpr ⟨hd,ne_of_gt hn⟩)
    obtain ⟨l,rfl⟩ := he
    exact ⟨l,hid,hdj⟩
  exact oriented_lists hk f g f.strictMono g.strictMono hf0 hg0 hd hfg hgf hfirst


/-- Combine two ratio inequalities by cancellation of the positive total. -/
theorem combine_ratio {N M P a c:ℕ} (hP:0 < P) (ha:0 < a)
    (hr:(P+1)*N < P*M) (hs:M*a < N*c) : (P+1)*a < P*c := by
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  calc
    N*((P+1)*a) = ((P+1)*N)*a := by ring
    _ < (P*M)*a := Nat.mul_lt_mul_of_pos_right hr ha
    _ = P*(M*a) := by ring
    _ < P*(N*c) := Nat.mul_lt_mul_of_pos_left hs hP
    _ = N*(P*c) := by ring

/-- A fixed upper bound on the smallest nontrivial divisor prevents three
nontrivial divisors from lying in a multiplicative interval of ratio 1+1/P. -/
theorem equal_tau_cluster {m n P a b c:ℕ} (hm:0 < m) (hn:0 < n)
    (h:Interlock m n) (hτ:4 ≤ tau n) (heq:tau m=tau n)
    (hprime:∃ p:ℕ,Nat.Prime p ∧ p∣n ∧ p ≤ P)
    (ha:a∣n) (hb:b∣n) (hc:c∣n) (ha1:1 < a) (hab:a < b) (hbc:b < c) :
    (P+1)*a < P*c := by
  let k:=tau n
  have hk:4 ≤ k:=hτ
  let f:=divEnum n k rfl
  let g:=divEnum m k heq
  have hfr : Set.range f = (n.divisors:Set ℕ) := range_orderEmbOfFin n.divisors rfl
  have first : f ⟨0,by omega⟩=1 := enum_first hn rfl (by omega)
  have firstg : g ⟨0,by omega⟩=1 := enum_first hm heq (by omega)
  have posf (i:Fin k) : 0 < f i := enum_pos rfl i
  have posg (i:Fin k) : 0 < g i := enum_pos heq i
  have compf (i:Fin k) : f i*f i.rev=n := enum_complement hn rfl i
  have compg (i:Fin k) : g i*g i.rev=m := enum_complement hm heq i
  have hindex (d:ℕ) (hd:d∣n) : ∃ i:Fin k,f i=d := by
    have H : d∈Set.range f := hfr.symm ▸ (Nat.mem_divisors.mpr ⟨hd,ne_of_gt hn⟩)
    exact H
  obtain ⟨ia,hia⟩ := hindex a ha
  obtain ⟨i,hi⟩ := hindex b hb
  obtain ⟨ic,hic⟩ := hindex c hc
  have hai : ia < i := f.strictMono.lt_iff_lt.mp (by simpa [hia,hi] using hab)
  have hic' : i < ic := f.strictMono.lt_iff_lt.mp (by simpa [hi,hic] using hbc)
  have hai0 : 0 < ia.val := by
    by_contra hn0
    have H : ia=⟨0,by omega⟩ := Fin.ext (by change ia.val=0; omega)
    rw [H,first] at hia
    omega
  have hi2 : 2 ≤ i.val := by have H : ia.val < i.val := hai;omega
  have hik : i.val+1 < k := by have H : i.val < ic.val := hic'; have H' := ic.isLt; omega
  let j:Fin k:=⟨i.val-1,by omega⟩
  let l:Fin k:=⟨i.val+1,hik⟩
  have hj1 : 0 < j.val := by dsimp [j];omega
  have hi1 : 0 < i.val := by omega
  have hj : j.val+1=i.val := by dsimp [j];omega
  have hl : i.val+1=l.val := rfl
  have hja : a ≤ f j := by rw [←hia]; exact f.monotone (by change ia.val ≤ i.val-1; have H : ia.val < i.val:=hai;omega)
  have hlc : f l ≤ c := by rw [←hic]; exact f.monotone (by change i.val+1 ≤ ic.val; have H:i.val < ic.val:=hic';omega)
  obtain ⟨p,hp,hpn,hpP⟩ := hprime
  obtain ⟨ip,hip⟩ := hindex p hpn
  have hip1 : 1 ≤ ip.val := by
    by_contra hn0
    have H : ip=⟨0,by omega⟩ := Fin.ext (by change ip.val=0; omega)
    rw [H,first] at hip
    exact hp.ne_one hip.symm
  let o : Fin k := ⟨1,by omega⟩
  have ho : f o ≤ P := (f.monotone (show o ≤ ip from hip1)).trans (hip ▸ hpP)
  have hP : 0 < P := (posf o).trans_le ho
  have hneq : f o≠g o := by
    intro eq
    have hgm : f o∣m := by rw [eq]; exact enum_dvd heq o
    have H := common_divisor_one hm hn h hτ hgm (enum_dvd rfl o)
    have hp1 : 1 < f o := by rw [←first]; exact f.strictMono (by change 0<1; omega)
    omega
  have hor : 0 < o.rev.val := by simp [Fin.val_rev,o]; omega
  have hir : 0 < i.rev.val := by simp [Fin.val_rev];omega
  have hrevJ : i.rev.val+1=j.rev.val := by simp [Fin.val_rev,j];omega
  have hrevL : l.rev.val+1=i.rev.val := by simp [Fin.val_rev,l];omega
  have Hspan : (P+1)*f j < P*f l := by
    rcases lt_or_gt_of_ne hneq with hstart|hstart
    · obtain ⟨hpos,hcross⟩ := enum_oriented hn hm hk rfl heq h hstart
      have hr := total_ratio (posf o) (posf o.rev) hstart (hpos o.rev hor) (compf o) (compg o) ho
      have hp1 := hcross i l hi1 hl
      have hp2 := hcross i.rev j.rev hir hrevJ
      have Hprod : m < f l*f j.rev := by
        rw [←compg i]
        exact (Nat.mul_lt_mul_of_pos_right hp1 (posg i.rev)).trans (Nat.mul_lt_mul_of_pos_left hp2 (posf l))
      have Hspan : m*f j < n*f l := calc
        _ < (f l*f j.rev)*f j := Nat.mul_lt_mul_of_pos_right Hprod (posf j)
        _ = f l*(f j*f j.rev) := by ring
        _ = _ := by rw [compf j];ring
      exact combine_ratio hP (posf j) hr Hspan
    · have hsymm : Interlock n m := ⟨h.2,h.1⟩
      obtain ⟨hpos,hcross⟩ := enum_oriented hm hn hk heq rfl hsymm hstart
      have hr := total_ratio (posg o) (posg o.rev) hstart (hpos o.rev hor) (compg o) (compf o) (hstart.le.trans ho)
      have hp1 := hcross j i hj1 hj
      have hp2 : f l.rev < g i.rev := by
        by_cases hzero:l.rev.val=0
        · have hz : l.rev=⟨0,by omega⟩ := Fin.ext hzero
          rw [hz,first,←firstg]
          exact g.strictMono (by change 0 < i.rev.val;exact hir)
        · exact hcross l.rev i.rev (by omega) hrevL
      have Hprod : f j*f l.rev < m := by
        rw [←compg i]
        exact (Nat.mul_lt_mul_of_pos_right hp1 (posf l.rev)).trans (Nat.mul_lt_mul_of_pos_left hp2 (posg i))
      have Hspan : n*f j < m*f l := calc
        _ = (f j*f l.rev)*f l := by rw [←compf l];ring
        _ < _ := Nat.mul_lt_mul_of_pos_right Hprod (posf l)
      exact combine_ratio hP (posf j) hr Hspan
  exact ((Nat.mul_le_mul_left (P+1) hja).trans_lt Hspan).trans_le (Nat.mul_le_mul_left P hlc)


#print axioms oriented_lists
#print axioms enum_complement
#print axioms equal_tau_cluster
end
end ErdosHall
