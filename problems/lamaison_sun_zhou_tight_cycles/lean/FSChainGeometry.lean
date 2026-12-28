module
public import Mathlib
@[expose] public section
namespace LSZTightCycles.ShortCycle

def fsPhys (d N c q : ℕ) : ℕ := d*(q%N)+c
def fsChain (d N K c a t : ℕ) : ℕ := fsPhys d N c (a+t*K)
def fsInWindow (n k i v : ℕ) : Prop := (v+n-i)%n<k
instance (n k i v : ℕ) : Decidable (fsInWindow n k i v) :=
  inferInstanceAs (Decidable ((v+n-i)%n<k))

theorem fsPhys_lt {d N c q : ℕ} (hN : 0<N) (hc : c<d) :
    fsPhys d N c q<d*N := by
  unfold fsPhys
  have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (Nat.mod_lt q hN))
  rw [Nat.mul_succ] at H
  omega

theorem fsPhys_mod {d N c q : ℕ} (hc : c<d) : fsPhys d N c q%d=c := by
  simp [fsPhys,Nat.mod_eq_of_lt hc]

theorem fsPhys_div {d N c q : ℕ} (hc : c<d) : fsPhys d N c q/d=q%N := by
  rw [fsPhys,Nat.mul_add_div (by omega : 0<d),Nat.div_eq_of_lt hc,Nat.add_zero]

theorem fsPhys_unpair {d N v : ℕ} (hd : 0<d) (hv : v<d*N) :
    fsPhys d N (v%d) (v/d)=v := by
  have hvd : v/d<N := (Nat.div_lt_iff_lt_mul hd).2 (by simpa [mul_comm] using hv)
  unfold fsPhys
  rw [Nat.mod_eq_of_lt hvd,Nat.div_add_mod]

theorem fsChain_lt {d N K c a t : ℕ} (hN : 0<N) (hc : c<d) :
    fsChain d N K c a t<d*N := fsPhys_lt hN hc

theorem fsChain_mod {d N K c a t : ℕ} (hc : c<d) :
    fsChain d N K c a t%d=c := fsPhys_mod hc

theorem fs_mul_mod_add {d N A B : ℕ} (hN : 0<N) (hB : B<d) :
    (d*A+B)%(d*N)=d*(A%N)+B := by
  have h : d*(A%N)+B<d*N := fsPhys_lt hN hB
  have H : d*A+B=(d*N)*(A/N)+(d*(A%N)+B) := by
    conv_lhs => rw [← Nat.div_add_mod A N]
    ring
  rw [H,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem fsChain_succ {d N K c a t : ℕ} (hN : 0<N) (hc : c<d) :
    fsChain d N K c a (t+1)=(fsChain d N K c a t+d*K)%(d*N) := by
  unfold fsChain fsPhys
  rw [Nat.succ_mul,←add_assoc]
  have H : d*((a+t*K)%N)+c+d*K=d*(((a+t*K)%N)+K)+c := by ring
  rw [H,fs_mul_mod_add hN hc,Nat.mod_add_mod]

theorem fsChain_injective {d N K c a s t : ℕ} (hK : Nat.Coprime K N)
    (hc : c<d) (hs : s<N) (ht : t<N)
    (he : fsChain d N K c a s=fsChain d N K c a t) : s=t := by
  have hN : 0<N := by omega
  let : NeZero N := ⟨by omega⟩
  have hh := congrArg (· /d) he
  rw [fsChain,fsPhys_div hc,fsChain,fsPhys_div hc] at hh
  have hz : (a : ZMod N)+(s : ZMod N)*(K : ZMod N)=(a : ZMod N)+(t : ZMod N)*(K : ZMod N) := by
    have H := congrArg (fun x : ℕ => (x : ZMod N)) hh
    simpa [ZMod.natCast_mod, Nat.cast_add,Nat.cast_mul] using H
  have hz' := add_left_cancel hz
  have H := congrArg (· * (K : ZMod N)⁻¹) hz'
  rw [mul_assoc,mul_assoc,ZMod.coe_mul_inv_eq_one K hK,mul_one,mul_one] at H
  have hval := congrArg ZMod.val H
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht] using hval

theorem fsChain_period {d N K c a t : ℕ} :
    fsChain d N K c a (t+N)=fsChain d N K c a t := by
  unfold fsChain fsPhys
  rw [Nat.add_mul,←add_assoc,Nat.add_mul_mod_self_left]

/-- Row at which a window starts within a residue class. -/
def fsStart (q b c : ℕ) := q+if c<b then 1 else 0

theorem fs_window_row {d N K b c q s : ℕ} (hN : 0<N) (hb : b<d) (hc : c<d)
    (hq : q<N) (_hs : s<N) :
    fsInWindow (d*N) (d*K) (d*q+b) (d*s+c) ↔
      (s+N-fsStart q b c)%N<K := by
  have hd : 0<d := by omega
  have hqN := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at hqN
  have H (A B : ℕ) (hB : B<d) : d*A+B<d*K ↔ A<K := by
    constructor
    · intro H
      by_contra! h
      have := Nat.mul_le_mul_left d h
      omega
    · intro H
      have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt H)
      rw [Nat.mul_succ] at this
      omega
  by_cases h : c<b
  · have hB : d+c-b<d := by omega
    have he : d*s+c+d*N-(d*q+b)=d*(s+N-(q+1))+(d+c-b) := by
      have hsum : q+1+(s+N-(q+1))=s+N := by omega
      have hprod := congrArg (d*·) hsum
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_add] at hprod
      omega
    rw [fsInWindow,he,fs_mul_mod_add hN hB,H _ _ hB,fsStart,ite_eq_left h]
  · have hB : c-b<d := by omega
    have he : d*s+c+d*N-(d*q+b)=d*(s+N-q)+(c-b) := by
      have hsum : q+(s+N-q)=s+N := by omega
      have hprod := congrArg (d*·) hsum
      rw [Nat.mul_add,Nat.mul_add] at hprod
      omega
    rw [fsInWindow,he,fs_mul_mod_add hN hB,H _ _ hB,fsStart,ite_eq_right h,Nat.add_zero]

/-- Same membership with arbitrary chain phase and window start. -/
theorem fs_window_chain {d N K c a t i : ℕ} (hN : 0<N) (hc : c<d) (hi : i<d*N) :
    fsInWindow (d*N) (d*K) i (fsChain d N K c a t) ↔
      ((a+t*K)%N+N-fsStart (i/d) (i%d) c)%N<K := by
  have hd : 0<d := by omega
  have hb := Nat.mod_lt i hd
  have hq : i/d<N := (Nat.div_lt_iff_lt_mul hd).2 (by simpa [mul_comm] using hi)
  have he := fs_window_row (d:=d) (K:=K) (c:=c) (b:=i%d) (q:=i/d)
      (s:=(a+t*K)%N) hN hb hc hq (Nat.mod_lt _ hN)
  rwa [Nat.div_add_mod] at he

end LSZTightCycles.ShortCycle
