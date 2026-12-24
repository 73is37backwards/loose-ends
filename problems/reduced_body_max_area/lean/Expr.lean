module

public import problems.reduced_body_max_area.lean.PackMain

@[expose] public section

/-! Polynomial expressions and their coefficient lists. -/

namespace ReducedBody.Pack

def addL {α : Type} (f : α → α → α) : List α → List α → List α
  | [], l => l
  | a :: s, [] => a :: s
  | a :: s, b :: t => f a b :: addL f s t

def add1 : P1 → P1 → P1 := addL Int.add
def add2 : P2 → P2 → P2 := addL add1
def add3 : P3 → P3 → P3 := addL add2

def mulL {α : Type} (z : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: s, q => addL add (q.map (mul a)) (z :: mulL z add mul s q)

def mul1 : P1 → P1 → P1 := mulL 0 Int.add Int.mul
def mul2 : P2 → P2 → P2 := mulL [] add1 mul1
def mul3 : P3 → P3 → P3 := mulL [] add2 mul2

theorem ev1_add (p q : P1) (z : ℝ) : ev1 (add1 p q) z = ev1 p z + ev1 q z := by
  unfold add1
  induction p generalizing q with
  | nil => simp [addL, ev1]
  | cons c s ih => cases q with
    | nil => simp [addL, ev1]
    | cons d t =>
      rw [addL, ev1, ih, ev1, ev1, show Int.add c d = c + d from rfl]; push_cast; ring

theorem ev2_add (p q : P2) (b z : ℝ) : ev2 (add2 p q) b z = ev2 p b z + ev2 q b z := by
  unfold add2
  induction p generalizing q with
  | nil => simp [addL, ev2]
  | cons c s ih => cases q with
    | nil => simp [addL, ev2]
    | cons d t => rw [addL, ev2, ih, ev2, ev2, ev1_add]; ring

theorem ev3_add (p q : P3) (a b z : ℝ) : ev3 (add3 p q) a b z = ev3 p a b z + ev3 q a b z := by
  unfold add3
  induction p generalizing q with
  | nil => simp [addL, ev3]
  | cons c s ih => cases q with
    | nil => simp [addL, ev3]
    | cons d t => rw [addL, ev3, ih, ev3, ev3, ev2_add]; ring

theorem ev1_mul (p q : P1) (z : ℝ) : ev1 (mul1 p q) z = ev1 p z * ev1 q z := by
  unfold mul1
  induction p with
  | nil => simp [mulL, ev1]
  | cons c s ih =>
    have h : ∀ q : P1, ev1 (q.map (Int.mul c)) z = c * ev1 q z := by
      intro q
      induction q with
      | nil => simp [ev1]
      | cons d t ih' =>
        rw [List.map, ev1, ih', ev1, show Int.mul c d = c * d from rfl]; push_cast; ring
    rw [mulL, show addL Int.add = add1 from rfl, ev1_add, h, ev1, ih, ev1]; push_cast; ring

theorem ev2_mul (p q : P2) (b z : ℝ) : ev2 (mul2 p q) b z = ev2 p b z * ev2 q b z := by
  unfold mul2
  induction p with
  | nil => simp [mulL, ev2]
  | cons c s ih =>
    have h : ∀ q : P2, ev2 (q.map (mul1 c)) b z = ev1 c z * ev2 q b z := by
      intro q
      induction q with
      | nil => simp [ev2]
      | cons d t ih' => rw [List.map, ev2, ih', ev2, ev1_mul]; ring
    rw [mulL, show addL add1 = add2 from rfl, ev2_add, h, ev2, ih, ev2, ev1]; ring

theorem ev3_mul (p q : P3) (a b z : ℝ) : ev3 (mul3 p q) a b z = ev3 p a b z * ev3 q a b z := by
  unfold mul3
  induction p with
  | nil => simp [mulL, ev3]
  | cons c s ih =>
    have h : ∀ q : P3, ev3 (q.map (mul2 c)) a b z = ev2 c b z * ev3 q a b z := by
      intro q
      induction q with
      | nil => simp [ev3]
      | cons d t ih' => rw [List.map, ev3, ih', ev3, ev2_mul]; ring
    rw [mulL, show addL add2 = add3 from rfl, ev3_add, h, ev3, ih, ev3, ev2]; ring

/-- Expressions in three variables; the third one is shifted by `1`. -/
inductive E
  | c (n : Int) | a | b | z | add (p q : E) | mul (p q : E)

def E.poly : E → P3
  | .c n => [[[n]]]
  | .a => [[], [[1]]]
  | .b => [[[], [1]]]
  | .z => [[[-1, 1]]]
  | .add p q => add3 p.poly q.poly
  | .mul p q => mul3 p.poly q.poly

noncomputable def E.ev : E → ℝ → ℝ → ℝ → ℝ
  | .c n, _, _, _ => n
  | .a, x, _, _ => x
  | .b, _, y, _ => y
  | .z, _, _, w => w
  | .add p q, x, y, w => p.ev x y w + q.ev x y w
  | .mul p q, x, y, w => p.ev x y w * q.ev x y w

theorem E.sound (e : E) (a b z : ℝ) : ev3 e.poly a b (z + 1) = e.ev a b z := by
  induction e with
  | add p q hp hq => rw [E.poly, ev3_add, hp, hq, E.ev]
  | mul p q hp hq => rw [E.poly, ev3_mul, hp, hq, E.ev]
  | _ => simp [E.poly, E.ev, ev3, ev2, ev1]

def z1 (p : P1) : Bool := p.all (· == 0)
def z2 (p : P2) : Bool := p.all z1
def z3 (p : P3) : Bool := p.all z2

def eq1 : P1 → P1 → Bool
  | [], q => z1 q
  | c :: s, q => match q with
    | [] => c == 0 && eq1 s []
    | d :: t => c == d && eq1 s t
def eq2 : P2 → P2 → Bool
  | [], q => z2 q
  | c :: s, q => match q with
    | [] => z1 c && eq2 s []
    | d :: t => eq1 c d && eq2 s t
def eq3 : P3 → P3 → Bool
  | [], q => z3 q
  | c :: s, q => match q with
    | [] => z2 c && eq3 s []
    | d :: t => eq2 c d && eq3 s t

theorem z1_ev (p : P1) (h : z1 p = true) (z : ℝ) : ev1 p z = 0 := by
  induction p with
  | nil => rfl
  | cons c s ih =>
    simp only [z1, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [ev1, h.1, ih h.2]
theorem z2_ev (p : P2) (h : z2 p = true) (b z : ℝ) : ev2 p b z = 0 := by
  induction p with
  | nil => rfl
  | cons c s ih =>
    simp only [z2, List.all_cons, Bool.and_eq_true] at h
    simp [ev2, z1_ev _ h.1, ih h.2]
theorem z3_ev (p : P3) (h : z3 p = true) (a b z : ℝ) : ev3 p a b z = 0 := by
  induction p with
  | nil => rfl
  | cons c s ih =>
    simp only [z3, List.all_cons, Bool.and_eq_true] at h
    simp [ev3, z2_ev _ h.1, ih h.2]

theorem eq1_ev (p q : P1) (h : eq1 p q = true) (z : ℝ) : ev1 p z = ev1 q z := by
  induction p generalizing q with
  | nil => rw [z1_ev q h]; rfl
  | cons c s ih => cases q with
    | nil => simp only [eq1, Bool.and_eq_true, beq_iff_eq] at h
             simp [ev1, ih _ h.2, h.1]
    | cons d t => simp only [eq1, Bool.and_eq_true, beq_iff_eq] at h
                  rw [ev1, ih _ h.2, h.1, ev1]
theorem eq2_ev (p q : P2) (h : eq2 p q = true) (b z : ℝ) : ev2 p b z = ev2 q b z := by
  induction p generalizing q with
  | nil => rw [z2_ev q h]; rfl
  | cons c s ih => cases q with
    | nil => simp only [eq2, Bool.and_eq_true] at h
             simp [ev2, ih _ h.2, z1_ev _ h.1]
    | cons d t => simp only [eq2, Bool.and_eq_true] at h
                  rw [ev2, ih _ h.2, eq1_ev _ _ h.1, ev2]
theorem eq3_ev (p q : P3) (h : eq3 p q = true) (a b z : ℝ) : ev3 p a b z = ev3 q a b z := by
  induction p generalizing q with
  | nil => rw [z3_ev q h]; rfl
  | cons c s ih => cases q with
    | nil => simp only [eq3, Bool.and_eq_true] at h
             simp [ev3, ih _ h.2, z2_ev _ h.1]
    | cons d t => simp only [eq3, Bool.and_eq_true] at h
                  rw [ev3, ih _ h.2, eq2_ev _ _ h.1, ev3]

end ReducedBody.Pack
