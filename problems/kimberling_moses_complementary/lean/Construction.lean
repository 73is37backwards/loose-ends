module

public import Mathlib

@[expose] public section

namespace KMComplement

def offset (p q n : ℕ) : ℕ :=
  if (p+q)/(Nat.gcd p q) ∣ n then 2 else 3

def A (p q n : ℕ) : ℕ := (p+q+1)*n + offset p q n

def B (p q j : ℕ) : ℕ :=
  let u := j/(p+q)
  let r := j%(p+q)
  (p+q+1)*u+r+1+(if offset p q u ≤ r+1 then 1 else 0)

theorem offset_bounds (p q n : ℕ) : 2 ≤ offset p q n ∧ offset p q n ≤ 3 := by
  unfold offset
  split <;> omega

theorem A_pos (p q n : ℕ) : 0 < A p q n := by
  unfold A
  have hh := offset_bounds p q n
  omega

theorem B_pos (p q j : ℕ) : 0 < B p q j := by
  simp only [B]
  omega

theorem B_zero (p q : ℕ) : B p q 0 = 1 := by
  simp [B, offset]

theorem A_strictMono (p q : ℕ) (hp : 0<p) (hq : 0<q) : StrictMono (A p q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold A
  rw [Nat.mul_add,Nat.mul_one]
  have h₁ := offset_bounds p q n
  have h₂ := offset_bounds p q (n+1)
  omega

/-- Position in a complement block: enumerate all positions except c. -/
def position (c r : ℕ) : ℕ := r+1+(if c≤r+1 then 1 else 0)

private theorem position_bounds (c r H : ℕ) (hr : r<H) :
    1 ≤ position c r ∧ position c r ≤ H+1 := by
  unfold position
  split <;> omega

private theorem position_ne (c r : ℕ) : position c r ≠ c := by
  unfold position
  split <;> omega

private theorem position_step (c r : ℕ) : position c r < position c (r+1) := by
  unfold position
  split <;> split <;> omega

private theorem position_zero (c : ℕ) (hc : 2≤c) : position c 0=1 := by
  unfold position
  simp [show ¬c≤1 by omega]

/-- Evaluate B at a specified block and offset. -/
theorem B_block (p q u r : ℕ) (hH : 0<p+q) (hr : r<p+q) :
    B p q ((p+q)*u+r) = (p+q+1)*u+position (offset p q u) r := by
  have hdiv : ((p+q)*u+r)/(p+q)=u := by
    rw [Nat.add_comm ((p+q)*u) r, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hr, zero_add]
  have hmod : ((p+q)*u+r)%(p+q)=r := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  simp [B, position, hdiv, hmod, Nat.add_assoc]

theorem B_strictMono (p q : ℕ) (hp : 0<p) (hq : 0<q) : StrictMono (B p q) := by
  apply strictMono_nat_of_lt_succ
  intro j
  let H := p+q
  let L := H+1
  let u := j/H
  let r := j%H
  have hH : 0<H := by dsimp [H]; omega
  have hr : r<H := Nat.mod_lt _ hH
  have hj : H*u+r=j := Nat.div_add_mod _ _
  have hb : B p q j=L*u+position (offset p q u) r := by
    rw [← hj]
    exact B_block p q u r hH hr
  by_cases hn : r+1<H
  · have hj1 : j+1=H*u+(r+1) := by omega
    rw [hb,hj1]
    have hb' := B_block p q u (r+1) hH hn
    change B p q (H*u+(r+1)) = L*u+position (offset p q u) (r+1) at hb'
    rw [hb']
    exact Nat.add_lt_add_left (position_step _ _) _
  · have hlast : r+1=H := by omega
    have hj1 : j+1=H*(u+1)+0 := by
      rw [Nat.mul_add,Nat.mul_one,add_zero]
      omega
    rw [hb,hj1]
    have hb' := B_block p q (u+1) 0 hH hH
    change B p q (H*(u+1)+0) = L*(u+1)+position (offset p q (u+1)) 0 at hb'
    rw [hb', position_zero _ (offset_bounds p q (u+1)).1, Nat.mul_add,Nat.mul_one]
    have hpos := (position_bounds (offset p q u) r H hr).2
    omega

/-- Blocks of L consecutive positive integers are disjoint. -/
private theorem block_unique {L u v t w : ℕ} (hL : 0<L)
    (ht1 : 1≤t) (htL : t≤L) (hw1 : 1≤w) (hwL : w≤L)
    (heq : L*u+t=L*v+w) : u=v ∧ t=w := by
  have h₁ : (L*u+t-1)/L=u := by
    rw [show L*u+t-1=(t-1)+L*u by omega,
      Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega : t-1<L), zero_add]
  have h₂ : (L*v+w-1)/L=v := by
    rw [show L*v+w-1=(w-1)+L*v by omega,
      Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega : w-1<L), zero_add]
  have huv : u=v := by rw [heq,h₂] at h₁; exact h₁.symm
  subst v
  exact ⟨rfl, by omega⟩

/-- Every nonexcluded position of a block has a complement index. -/
private theorem position_surj {H c t : ℕ} (ht1 : 1≤t) (htH : t≤H+1)
    (hc1 : 2≤c) (hcH : c≤H+1) (hne : t≠c) :
    ∃ r : ℕ, r<H ∧ position c r=t := by
  by_cases hl : t<c
  · refine ⟨t-1, ?_, ?_⟩
    · omega
    · unfold position
      have hh : ¬ c≤t-1+1 := by omega
      rw [ite_eq_right hh]
      omega
  · refine ⟨t-2, ?_, ?_⟩
    · omega
    · unfold position
      have hh : c≤t-2+1 := by omega
      rw [ite_eq_left hh]
      omega

theorem complementary (p q z : ℕ) (hp : 0<p) (hq : 0<q)
    (hz : 0<z) :
    (∃ i : ℕ, A p q i=z) ↔ ¬ (∃ j : ℕ, B p q j=z) := by
  let H := p+q
  let L := H+1
  have hH : 0<H := by dsimp [H]; omega
  have hL : 0<L := by dsimp [L]; omega
  constructor
  · rintro ⟨i,hi⟩ ⟨j,hj⟩
    let u := j/H
    let r := j%H
    have hr : r<H := Nat.mod_lt _ hH
    have he : H*u+r=j := Nat.div_add_mod _ _
    have hb : B p q j=L*u+position (offset p q u) r := by
      rw [← he]
      exact B_block p q u r hH hr
    change L*i+offset p q i=z at hi
    rw [hb] at hj
    have hc := offset_bounds p q i
    have hpos := position_bounds (offset p q u) r H hr
    have hh := block_unique hL (show 1≤offset p q i by omega)
      (show offset p q i≤L by dsimp [L,H]; omega) hpos.1 hpos.2 (hi.trans hj.symm)
    rcases hh with ⟨heq,hval⟩
    subst i
    exact position_ne _ _ hval.symm
  · intro hn
    let u := (z-1)/L
    let t := (z-1)%L+1
    have ht1 : 1≤t := by dsimp [t]; omega
    have htL : t≤L := by
      have h := Nat.mod_lt (z-1) hL
      dsimp [t]; omega
    have hz' : L*u+t=z := by
      have h := Nat.div_add_mod (z-1) L
      dsimp [u,t]; omega
    by_cases hc : t=offset p q u
    · refine ⟨u, ?_⟩
      change L*u+offset p q u=z
      rw [← hc]
      exact hz'
    · obtain ⟨r,hr,hpos⟩ := position_surj ht1 htL (offset_bounds p q u).1 (by have hh := (offset_bounds p q u).2; dsimp [L,H]; omega) hc
      exfalso
      apply hn
      refine ⟨H*u+r, ?_⟩
      rw [B_block p q u r hH hr, hpos]
      exact hz'

/-- The arithmetic condition D|n is exactly (p+q)|pn. -/
theorem period_dvd_iff (p q n : ℕ) (hp : 0<p) (hq : 0<q) :
    (p+q)/(Nat.gcd p q) ∣ n ↔ (p+q)∣p*n := by
  let H := p+q
  let d := Nat.gcd p q
  let D := H/d
  let P := p/d
  have hH : 0<H := by dsimp [H]; omega
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hp
  have hdp : d∣p := Nat.gcd_dvd_left _ _
  have hdq : d∣q := Nat.gcd_dvd_right _ _
  have hdH : d∣H := Nat.dvd_add hdp hdq
  have hP : d*P=p := Nat.mul_div_cancel' hdp
  have hD : d*D=H := Nat.mul_div_cancel' hdH
  have hg : Nat.gcd H p=d := by
    dsimp [H,d]
    rw [Nat.gcd_comm (p+q),Nat.gcd_self_add_right]
  have hc : Nat.Coprime D P := by
    change Nat.gcd (H/d) (p/d)=1
    rw [← hg]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_left hH
  change D∣n ↔ H∣p*n
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨P*j,?_⟩
    rw [← hP,← hD]
    ring
  · rintro ⟨j,hj⟩
    have hmul : d*(P*n)=d*(D*j) := by rw [← Nat.mul_assoc, hP, ← Nat.mul_assoc, hD,hj]
    exact hc.dvd_of_dvd_mul_left ⟨j,Nat.mul_left_cancel hd hmul⟩

/-- For p,q>0 with gcd at least 2, the displayed complementary sequences
satisfy A_n=B_(pn)+B_(qn) for every n. -/
theorem equation (p q n : ℕ) (hp : 0<p) (hq : 0<q) (hd : 2≤Nat.gcd p q) :
    A p q n = B p q (p*n)+B p q (q*n) := by
  let H := p+q
  let L := H+1
  let d := Nat.gcd p q
  let u := p*n/H
  let v := q*n/H
  let r := p*n%H
  let t := q*n%H
  have hH : 0<H := by dsimp [H]; omega
  have hr : r<H := Nat.mod_lt _ hH
  have ht : t<H := Nat.mod_lt _ hH
  have hdp : H*u+r=p*n := Nat.div_add_mod _ _
  have hdq : H*v+t=q*n := Nat.div_add_mod _ _
  have hs : H*(u+v)+(r+t)=H*n := by
    calc
      _ = (H*u+r)+(H*v+t) := by ring
      _ = _ := by rw [hdp,hdq]; dsimp [H];ring
  have hdH : H∣r+t := by
    have hs' : r+t=H*n-H*(u+v) := by omega
    rw [hs']
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hc : r+t=0 ∨ r+t=H := by
    obtain ⟨a,ha⟩ := hdH
    have hle : a≤1 := by
      by_contra hn
      have hh := Nat.mul_le_mul_left H (show 2≤a by omega)
      omega
    have hh : a=0 ∨ a=1 := by omega
    rcases hh with rfl|rfl <;> simp_all
  have hb₁ : B p q (p*n)=L*u+position (offset p q u) r := by
    rw [← hdp]
    exact B_block p q u r hH hr
  have hb₂ : B p q (q*n)=L*v+position (offset p q v) t := by
    rw [← hdq]
    exact B_block p q v t hH ht
  change L*n+offset p q n = B p q (p*n)+B p q (q*n)
  rw [hb₁,hb₂]
  rcases hc with h0|h1
  · have hr0 : r=0 := by omega
    have ht0 : t=0 := by omega
    have hsum : u+v=n := by
      have hh : H*(u+v)=H*n := by omega
      exact Nat.mul_left_cancel hH hh
    have hdiv : (p+q)/(Nat.gcd p q) ∣ n := (period_dvd_iff p q n hp hq).mpr
      (Nat.dvd_of_mod_eq_zero hr0)
    rw [hr0,ht0,position_zero _ (offset_bounds p q u).1,
      position_zero _ (offset_bounds p q v).1,offset,ite_eq_left hdiv]
    calc
      L*n+2=L*(u+v)+2 := by rw [hsum]
      _ = _ := by ring
  · have hrpos : 0<r := by omega
    have htpos : 0<t := by omega
    have hdH' : d∣H := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hdr : d∣r := (Nat.dvd_mod_iff hdH').mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) n)
    have hdt : d∣t := (Nat.dvd_mod_iff hdH').mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) n)
    have hr2 : 2≤r := le_trans hd (Nat.le_of_dvd hrpos hdr)
    have ht2 : 2≤t := le_trans hd (Nat.le_of_dvd htpos hdt)
    have hsum : u+v+1=n := by
      apply Nat.mul_left_cancel hH
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hndiv : ¬ (p+q)/(Nat.gcd p q) ∣ n := by
      intro hh
      have hh' := Nat.mod_eq_zero_of_dvd ((period_dvd_iff p q n hp hq).mp hh)
      exact (Nat.ne_of_gt hrpos) hh'
    have hpos₁ : position (offset p q u) r = r+2 := by
      unfold position
      have hh : offset p q u≤r+1 := by
        have h := (offset_bounds p q u).2
        omega
      rw [ite_eq_left hh]
    have hpos₂ : position (offset p q v) t = t+2 := by
      unfold position
      have hh : offset p q v≤t+1 := by
        have h := (offset_bounds p q v).2
        omega
      rw [ite_eq_left hh]
    rw [offset,ite_eq_right hndiv,hpos₁,hpos₂]
    calc
      L*n+3=L*(u+v+1)+3 := by rw [hsum]
      _ = L*(u+v)+H+4 := by dsimp [L];ring
      _ = L*(u+v)+(r+t)+4 := by rw [h1]
      _ = _ := by ring

/-- The gap pattern of A has the index period D=(p+q)/gcd(p,q). -/
theorem offset_period (p q n : ℕ) :
    offset p q (n+(p+q)/(Nat.gcd p q))=offset p q n := by
  let D := (p+q)/(Nat.gcd p q)
  have he : D∣n+D ↔ D∣n := (Nat.dvd_add_iff_left (dvd_refl D)).symm
  simp only [offset]
  change (if D∣n+D then 2 else 3)=(if D∣n then 2 else 3)
  simp only [he]

theorem A_period (p q n : ℕ) :
    A p q (n+(p+q)/(Nat.gcd p q)) =
      A p q n + (p+q+1)*((p+q)/(Nat.gcd p q)) := by
  unfold A
  rw [offset_period]
  ring

theorem B_period (p q j : ℕ) (hp : 0<p) (hq : 0<q) :
    B p q (j+(p+q)*((p+q)/(Nat.gcd p q))) =
      B p q j + (p+q+1)*((p+q)/(Nat.gcd p q)) := by
  let H := p+q
  let D := H/(Nat.gcd p q)
  have hH : 0<H := by dsimp [H]; omega
  simp only [B]
  change (H+1)*((j+H*D)/H)+(j+H*D)%H+1+
    (if offset p q ((j+H*D)/H)≤(j+H*D)%H+1 then 1 else 0) =
    (H+1)*(j/H)+j%H+1+(if offset p q (j/H)≤j%H+1 then 1 else 0)+(H+1)*D
  rw [Nat.add_mul_div_left _ _ hH,Nat.add_mul_mod_self_left,offset_period]
  ring

theorem A_recurrence (p q n : ℕ) :
    A p q (n+(p+q)/(Nat.gcd p q)+1)+A p q n =
      A p q (n+(p+q)/(Nat.gcd p q))+A p q (n+1) := by
  rw [show n+(p+q)/(Nat.gcd p q)+1=n+1+(p+q)/(Nat.gcd p q) by omega,
    A_period,A_period]
  omega

theorem B_recurrence (p q j : ℕ) (hp : 0<p) (hq : 0<q) :
    B p q (j+(p+q)*((p+q)/(Nat.gcd p q))+1)+B p q j =
      B p q (j+(p+q)*((p+q)/(Nat.gcd p q)))+B p q (j+1) := by
  rw [show j+(p+q)*((p+q)/(Nat.gcd p q))+1=j+1+(p+q)*((p+q)/(Nat.gcd p q)) by omega,
    B_period _ _ _ hp hq,B_period _ _ _ hp hq]
  omega

theorem A_decomposition (p q u r : ℕ) :
    A p q (((p+q)/(Nat.gcd p q))*u+r) =
      (p+q+1)*((p+q)/(Nat.gcd p q))*u+A p q r := by
  let D := (p+q)/(Nat.gcd p q)
  have he : D∣D*u+r ↔ D∣r := (Nat.dvd_add_iff_right (dvd_mul_right D u)).symm
  simp only [A,offset]
  change (p+q+1)*(D*u+r)+(if D∣D*u+r then 2 else 3) =
     (p+q+1)*D*u+((p+q+1)*r+(if D∣r then 2 else 3))
  simp only [he]
  ring

/-- The numeric period and all residues of the A sequence. -/
theorem A_residues (p q z : ℕ) (hp : 0<p) (hq : 0<q)
    (hd : 2≤Nat.gcd p q) (hz : 0<z) :
    (∃ i : ℕ, A p q i=z) ↔
      ∃ r : ℕ, r<(p+q)/(Nat.gcd p q) ∧
        z%((p+q+1)*((p+q)/(Nat.gcd p q))) =
        A p q r%((p+q+1)*((p+q)/(Nat.gcd p q))) := by
  let H := p+q
  let L := H+1
  let d := Nat.gcd p q
  let D := H/d
  let P := L*D
  have hdpos : 0<d := by dsimp [d]; omega
  have hH : 0<H := by dsimp [H]; omega
  have hdH : d∣H := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hD : 0<D := Nat.div_pos (Nat.le_of_dvd hH hdH) hdpos
  have hL : 3<L := by
    have hh₁ := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
    have hh₂ := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
    dsimp [L,H]; omega
  have hP : 0<P := Nat.mul_pos (by omega) hD
  have hAr (r : ℕ) (hr : r<D) : A p q r<P := by
    have hh := Nat.mul_le_mul_left L (show r+1≤D by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    have ho := (offset_bounds p q r).2
    change L*r+offset p q r<L*D
    omega
  change (∃ i : ℕ,A p q i=z) ↔ ∃ r : ℕ, r<D ∧ z%P=A p q r%P
  constructor
  · rintro ⟨i,rfl⟩
    let u := i/D
    let r := i%D
    have hr : r<D := Nat.mod_lt _ hD
    have hi : D*u+r=i := Nat.div_add_mod _ _
    have hdce : A p q i=P*u+A p q r := by
      rw [← hi]; exact A_decomposition p q u r
    refine ⟨r, hr, ?_⟩
    rw [hdce,Nat.mul_add_mod_self_left]
  · rintro ⟨r,hr,hmod⟩
    rw [Nat.mod_eq_of_lt (hAr r hr)] at hmod
    refine ⟨D*(z/P)+r, ?_⟩
    have hdc : A p q (D*(z/P)+r)=P*(z/P)+A p q r := A_decomposition p q (z/P) r
    rw [hdc,← hmod,Nat.div_add_mod]

/-- At p=h and q=kh the gcd is h and the index period is k+1. -/
theorem original_period_index (h k : ℕ) (hh : 0<h) :
    (h+k*h)/(Nat.gcd h (k*h))=k+1 := by
  rw [Nat.gcd_mul_left_right,show h+k*h=(k+1)*h by ring,Nat.mul_div_cancel _ hh]

/-- Kimberling–Moses' original sequence A, now an exact formula. -/
theorem original_formula (h k n : ℕ) (hh : 0<h) :
    A h (k*h) n = (h*(k+1)+1)*n+(if n%(k+1)=0 then 2 else 3) := by
  unfold A offset
  rw [original_period_index h k hh,show h+k*h+1=h*(k+1)+1 by ring]
  simp only [Nat.dvd_iff_mod_eq_zero]

theorem original_equation (h k n : ℕ) (hh : 2≤h) (hk : 2≤k) :
    A h (k*h) n=B h (k*h) (h*n)+B h (k*h) (k*h*n) :=
  equation h (k*h) n (by omega) (Nat.mul_pos (by omega) (by omega))
    (by simpa only [Nat.gcd_mul_left_right] using hh)

theorem original_initial_zero (h k : ℕ) (hh : 0<h) : A h (k*h) 0=2 := by
  rw [original_formula h k 0 hh]
  simp

theorem original_initial (h k n : ℕ) (hh : 0<h) (hn : 1≤n) (hnk : n≤k) :
    A h (k*h) n=n*h*(k+1)+n+3 := by
  rw [original_formula h k n hh, Nat.mod_eq_of_lt (by omega : n<k+1),
    ite_eq_right (by omega : n≠0)]
  ring

theorem original_A_recurrence (h k n : ℕ) (hh : 0<h) :
    A h (k*h) (n+k+1+1)+A h (k*h) n =
      A h (k*h) (n+k+1)+A h (k*h) (n+1) := by
  have hr := A_recurrence h (k*h) n
  rw [original_period_index h k hh] at hr
  simpa only [Nat.add_assoc] using hr

theorem original_A_residues (h k z : ℕ) (hh : 2≤h) (hk : 2≤k) (hz : 0<z) :
    (∃ i : ℕ, A h (k*h) i=z) ↔
      ∃ r : ℕ, r≤k ∧ z%((h*(k+1)+1)*(k+1))=A h (k*h) r%((h*(k+1)+1)*(k+1)) := by
  have hr := A_residues h (k*h) z (by omega) (Nat.mul_pos (by omega) (by omega))
    (by simpa only [Nat.gcd_mul_left_right] using hh) hz
  rw [original_period_index h k (by omega),show h+k*h+1=h*(k+1)+1 by ring] at hr
  simpa only [Nat.lt_succ_iff] using hr

/-- The corrected recurrence index for B is h(k+1)^2. -/
theorem original_B_recurrence (h k n : ℕ) (hh : 2≤h) (hk : 2≤k) :
    B h (k*h) (n+h*(k+1)^2+1)+B h (k*h) n =
      B h (k*h) (n+h*(k+1)^2)+B h (k*h) (n+1) := by
  have hr := B_recurrence h (k*h) n (by omega) (Nat.mul_pos (by omega) (by omega))
  rw [original_period_index h k (by omega),show (h+k*h)*(k+1)=h*(k+1)^2 by ring] at hr
  exact hr

/-- The printed modulus is false already at h=3,k=2. -/
theorem printed_A_modulus_counterexample :
    A 3 6 3=32 ∧ A 3 6 0=2 ∧ A 3 6 1=13 ∧ A 3 6 2=23 ∧
    32%24≠2%24 ∧ 32%24≠13%24 ∧ 32%24≠23%24 := by decide

/-- The printed recurrence is false at h=k=2, with m=13 and n=19. -/
theorem printed_B_recurrence_counterexample :
    B 2 4 19=24 ∧ B 2 4 5=7 ∧ B 2 4 18=22 ∧ B 2 4 6=8 ∧
    B 2 4 19+B 2 4 5 ≠ B 2 4 18+B 2 4 6 := by decide

#print axioms KMComplement.A_residues
#print axioms KMComplement.A_recurrence
#print axioms KMComplement.B_recurrence
#print axioms KMComplement.original_initial_zero
#print axioms KMComplement.original_initial
#print axioms KMComplement.original_A_recurrence
#print axioms KMComplement.original_A_residues
#print axioms KMComplement.original_formula
#print axioms KMComplement.original_equation
#print axioms KMComplement.original_B_recurrence
#print axioms KMComplement.printed_A_modulus_counterexample
#print axioms KMComplement.printed_B_recurrence_counterexample
#print axioms KMComplement.complementary
#print axioms KMComplement.A_strictMono
#print axioms KMComplement.B_strictMono
#print axioms KMComplement.equation

end KMComplement
