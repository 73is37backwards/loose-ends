module
public import Std
@[expose] public section
namespace Lew.Bits

abbrev Config (n : Nat) := Fin n → Bool

def flip {α : Type} [DecidableEq α] (i : α) (x : α → Bool) : α → Bool :=
  fun j => if j = i then !x j else x j

def comp {α : Type} (x : α → Bool) : α → Bool := fun j => !x j

@[simp] theorem flip_at {α} [DecidableEq α] (i : α) (x : α → Bool) :
    flip i x i = !x i := by simp [flip]
@[simp] theorem flip_off {α} [DecidableEq α] {i j : α} (x : α → Bool) (h : j ≠ i) :
    flip i x j = x j := by simp [flip,h]
@[simp] theorem flip_twice {α} [DecidableEq α] (i : α) (x : α → Bool) :
    flip i (flip i x) = x := by funext j; by_cases h : j=i <;> simp [flip,h]
theorem flip_comm {α} [DecidableEq α] (i j : α) (x : α → Bool) :
    flip i (flip j x) = flip j (flip i x) := by
  funext k; by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [flip]
@[simp] theorem comp_twice {α} (x : α → Bool) : comp (comp x) = x := by
  funext j; simp [comp]
theorem comp_flip {α} [DecidableEq α] (i : α) (x : α → Bool) :
    comp (flip i x) = flip i (comp x) := by
  funext j; by_cases h : j=i <;> simp [flip,comp,h]

def par (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | r+1 => Bool.xor (par x r) (x r)

def oddBit : Nat → Bool
  | 0 => false
  | r+1 => !oddBit r

theorem par_congr {x y : Nat → Bool} {r : Nat} (h : ∀ j, j < r → x j = y j) :
    par x r = par y r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [par, ih (fun j hj => h j (by omega)), h r (by omega)]

theorem par_flip (x : Nat → Bool) (i r : Nat) :
    par (flip i x) r = Bool.xor (par x r) (decide (i < r)) := by
  induction r with
  | zero => simp [par]
  | succ r ih =>
    simp only [par, ih]
    by_cases h : i < r
    · have h' : i < r+1 := by omega
      have h'' : r ≠ i := by omega
      simp only [h,h',decide_true,flip_off _ h'']
      cases par x r <;> cases x r <;> rfl
    · by_cases he : i=r
      · subst i
        simp only [Nat.lt_irrefl,decide_false,Nat.lt_succ_self,decide_true,flip_at]
        cases par x r <;> cases x r <;> rfl
      · have h' : ¬ i < r+1 := by omega
        simp [h,h',flip_off _ (Ne.symm he)]

theorem par_comp (x : Nat → Bool) (r : Nat) :
    par (comp x) r = Bool.xor (par x r) (oddBit r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [par,oddBit,ih,comp]
    cases par x r <;> cases oddBit r <;> cases x r <;> rfl

def ext {n : Nat} (x : Config n) : Nat → Bool :=
  fun j => if h : j<n then x ⟨j,h⟩ else false

def signBit {n : Nat} (i : Fin n) (x : Config n) := par (ext x) i.val
def gaugeBit {n : Nat} (x : Config n) := par (fun j => ext x j && oddBit j) n

theorem ext_flip {n} (i : Fin n) (x : Config n) :
    ext (flip i x) = flip i.val (ext x) := by
  funext j; by_cases hj : j<n
  · by_cases hij : j=i.val
    · subst j; simp [ext,flip,i.isLt]
    · have hn : (⟨j,hj⟩ : Fin n) ≠ i := fun e => hij (congrArg Fin.val e)
      simp [ext,flip,hj,hij,hn]
  · have hn : j ≠ i.val := by intro e; subst j; exact hj i.isLt
    simp [ext,flip,hj,hn]

theorem signBit_flip {n} (i j : Fin n) (x : Config n) :
    signBit i (flip j x) = Bool.xor (signBit i x) (decide (j < i)) := by
  simp only [signBit,ext_flip,par_flip]; rfl

theorem signBit_comp {n} (i : Fin n) (x : Config n) :
    signBit i (comp x) = Bool.xor (signBit i x) (oddBit i.val) := by
  unfold signBit
  rw [← par_comp]
  apply par_congr
  intro j hj
  have hn : j < n := Nat.lt_trans hj i.isLt
  simp [ext,comp,hn]

theorem gaugeBit_flip {n} (i : Fin n) (x : Config n) :
    gaugeBit (flip i x) = Bool.xor (gaugeBit x) (oddBit i.val) := by
  unfold gaugeBit
  rw [ext_flip]
  by_cases hb : oddBit i.val = true
  · have eq : (fun j => flip i.val (ext x) j && oddBit j) =
        flip i.val (fun j => ext x j && oddBit j) := by
      funext j; by_cases he : j=i.val <;> simp [flip,he,hb]
    rw [eq, par_flip]
    simp [hb,i.isLt]
  · have eq : (fun j => flip i.val (ext x) j && oddBit j) =
        (fun j => ext x j && oddBit j) := by
      funext j; by_cases he : j=i.val <;> simp_all [flip]
    rw [eq]
    simp_all

/-- Parity of occupied coordinates in the *open* interval (i,j). -/
def betweenNat (x : Nat → Bool) (i j : Nat) := par (fun r => decide (i < r) && x r) j

theorem par_false (r : Nat) : par (fun _ => false) r = false := by
  induction r with | zero => rfl | succ r ih => simp [par,ih]

theorem between_at (x : Nat → Bool) (i : Nat) : betweenNat x i (i+1) = false := by
  rw [← par_false (i+1)]
  apply par_congr
  intro j hj
  have h : ¬ i<j := by omega
  simp [h]

theorem prefix_between (x : Nat → Bool) {i j : Nat} (h : i < j) :
    par x j = Bool.xor (par x i) (Bool.xor (x i) (betweenNat x i j)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst j; rw [between_at]; simp [par]
    · have h' : i<j := by omega
      have hb : betweenNat x i (j+1) = Bool.xor (betweenNat x i j) (x j) := by
        simp [betweenNat,par,h']
      rw [par,ih h',hb]
      cases par x i <;> cases x i <;> cases betweenNat x i j <;> cases x j <;> rfl

def betweenBit {n} (i j : Fin n) (x : Config n) :=
  if i<j then betweenNat (ext x) i.val j.val else betweenNat (ext x) j.val i.val

/-- Prefix-product sign of a swap, with occupied i and unoccupied j, is Lew (2.1). -/
theorem hop_sign {n} {i j : Fin n} (h : i ≠ j) (x : Config n)
    (hi : x i = true) (hj : x j = false) :
    Bool.xor (signBit i x) (signBit j (flip i x)) = betweenBit i j x := by
  rw [signBit_flip]
  by_cases hlt : i<j
  · have H := prefix_between (ext x) (i:=i.val) (j:=j.val) hlt
    simp only [ext,i.isLt,↓reduceDIte,hi] at H
    unfold signBit betweenBit
    have H' : par (ext x) j.val = Bool.xor (par (ext x) i.val)
        (Bool.xor true (betweenNat (ext x) i.val j.val)) := H
    simp only [hlt,ite_true,decide_true,H']
    cases par (ext x) i.val <;> cases betweenNat (ext x) i.val j.val <;> rfl
  · have hh : j.val < i.val := by
      have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      change ¬i.val<j.val at hlt
      omega
    have H := prefix_between (ext x) (i:=j.val) (j:=i.val) hh
    simp only [ext,j.isLt,↓reduceDIte,hj] at H
    unfold signBit betweenBit
    have H' : par (ext x) i.val = Bool.xor (par (ext x) j.val)
        (Bool.xor false (betweenNat (ext x) j.val i.val)) := H
    simp only [hlt,ite_false,decide_false,H']
    cases par (ext x) j.val <;> cases betweenNat (ext x) j.val i.val <;> rfl

end Lew.Bits
