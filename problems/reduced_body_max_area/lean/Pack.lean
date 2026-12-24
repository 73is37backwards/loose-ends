module

public import Mathlib.Data.Int.Basic

@[expose] public section

/-! Packed Bernstein test: positivity of an integer polynomial in three variables on many
small boxes, tested by a few operations on large natural numbers. -/

namespace ReducedBody.Pack

abbrev P1 := List Int
abbrev P2 := List P1
abbrev P3 := List P2

/-- `force x k` is `k x`, written so that the kernel evaluates `x` before it is copied. -/
def forceN {β : Type} (x : Nat) (k : Nat → β) : β := 
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

def forceI {β : Type} (x : Int) (k : Int → β) : β :=
  match x with
  | .ofNat n => forceN n fun m => k (.ofNat m)
  | .negSucc n => forceN n fun m => k (.negSucc m)

def forceL {α β : Type} (fa : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | c :: s, k => fa c fun c' => forceL fa s fun s' => k (c' :: s')

/-- `(v + (v + 1) Y) ^ k (D (1 + Y)) ^ (d - k)`. -/
def mono (D v d k Y : Nat) : Nat := (v + (v + 1) * Y) ^ k * (D * (1 + Y)) ^ (d - k)

/-- The same for `n` consecutive cells, side by side. -/
def strip (D v d k Y E : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => strip D v d k Y E n + mono D (v + n) d k Y * E ^ n

/-- `[f 0, …, f (n - 1)]`, starting at `i`. -/
def tab {α : Type} (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, i => f i :: tab f n (i + 1)

def dot : List Int → List Nat → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | .ofNat 0 :: s, _ :: t => dot s t
  | c :: s, x :: t => Int.add (Int.mul c (.ofNat x)) (dot s t)

/-- `A` with the bits of `A >>> (s i)` removed, `i ≤ n`. -/
def fold (s A : Nat) : Nat → Nat
  | 0 => A
  | n + 1 => Nat.land (fold s A n) (Nat.shiftRight A (s * (n + 1)))

def foldF (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => Nat.land (foldF f n) (f (n + 1))

/-- bits `s i + c`, `i < n` of copies of `A`. -/
def rep (s A : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.lor (rep s A n) (Nat.shiftLeft A (s * n))

/-- A polynomial of degree at most `da, db, dz`, to be tested for `≥ 0` or (`e = 1`) `> 0`. -/
structure T where
  p : P3
  da : Nat
  db : Nat
  dz : Nat
  e : Nat

structure Box where
  Da : Nat
  u : Nat
  na : Nat
  Db : Nat
  v : Nat
  nb : Nat
  Dz : Nat
  t : Nat
  nz : Nat

/-- Digit size, digits per cell in the two packed variables, digit size for the first variable. -/
structure Lay where
  w : Nat
  eb : Nat
  ez : Nat
  wa : Nat

def Lay.sz (L : Lay) (B : Box) : Nat := B.nz * L.ez
def Lay.ones (L : Lay) (B : Box) : Nat :=
  Nat.div (2 ^ (L.w * (L.sz B * (B.nb * L.eb))) - 1) (2 ^ L.w - 1)
def Lay.full (L : Lay) (B : Box) : Nat :=
  rep (L.w * (L.sz B * L.eb)) (rep (L.w * L.ez) (2 ^ (L.w - 1)) B.nz) B.nb

def dot2 (q : P2) (Bs Zs : List Nat) : Int :=
  match q, Bs with
  | [], _ => 0
  | _ :: _, [] => 0
  | [] :: s, _ :: t => dot2 s t Zs
  | r :: s, x :: t => Int.add (Int.mul (dot r Zs) (.ofNat x)) (dot2 s t Zs)

/-- Packed coefficients of the powers of the first variable. -/
def T.pack (L : Lay) (B : Box) (q : T) : List Int :=
  forceL forceN (tab (fun k => strip B.Dz B.t q.dz k (2 ^ L.w) (2 ^ (L.w * L.ez)) B.nz)
    (q.dz + 1) 0) fun Zs =>
  forceL forceN (tab (fun k => strip B.Db B.v q.db k (2 ^ (L.w * L.sz B))
    (2 ^ (L.w * (L.sz B * L.eb))) B.nb) (q.db + 1) 0) fun Bs =>
  q.p.map fun r => dot2 r Bs Zs

/-- the dot product with the coefficients of index `i` of `mono`. -/
def idot (ms : List Nat) (wa i : Nat) : List Int → Int
  | [] => 0
  | x :: s => match ms with
    | [] => 0
    | m :: ms => Int.add (Int.mul x (.ofNat (Nat.mod (Nat.shiftRight m (wa * i)) (2 ^ wa))))
        (idot ms wa i s)

def T.flags (L : Lay) (B : Box) (O : Nat) (u : Nat) (q : T) (W : List Int) : Nat :=
  forceL forceN (tab (fun k => mono B.Da u q.da k (2 ^ L.wa)) (q.da + 1) 0) fun ms =>
  forceN (foldF (fun i => (Int.add (idot ms L.wa i W)
    (.ofNat ((2 ^ (L.w - 1) - q.e) * O))).toNat) q.da) fun F =>
  forceN (fold L.w F q.dz) fun F => fold (L.w * L.sz B) F q.db

abbrev T2 := List (T × List Int)

def andT (L : Lay) (B : Box) (O : Nat) (u : Nat) : T2 → Nat → Nat
  | [], F => F
  | q :: s, F => Nat.land (q.1.flags L B O u q.2) (andT L B O u s F)

def orT (L : Lay) (B : Box) (O F : Nat) (u : Nat) : List T2 → Nat → Bool
  | [], _ => false
  | t :: s, U => forceN (Nat.lor U (andT L B O u t F)) fun U =>
    if Nat.beq (Nat.land U F) F then true else orT L B O F u s U

def T.packed (L : Lay) (B : Box) (q : T) : T × List Int := (q, q.pack L B)

def forceT2 {β : Type} : T2 → (T2 → β) → β :=
  forceL fun q k => forceL forceI q.2 fun W => k (q.1, W)

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allN f n

/-- The packed test without the bounds. -/
def core (L : Lay) (ts : List (List T)) (B : Box) : Bool :=
  forceN (L.ones B) fun O => forceN (L.full B) fun F =>
  forceL forceT2 (ts.map fun t => t.map (T.packed L B)) fun ts =>
  allN (fun u => orT L B O F (B.u + u) ts 0) B.na

end ReducedBody.Pack
