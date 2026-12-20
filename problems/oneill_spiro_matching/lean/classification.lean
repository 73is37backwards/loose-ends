module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Image

/-! Classification of saturated families by odd cyclic windows. -/

@[expose] public section

namespace ConvexMatching
/-- Clockwise distance in the vertex cycle. -/
def cw {n : Nat} (a b : Fin n) : Nat :=
  if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

theorem cw_lt {n : Nat} (a b : Fin n) : cw a b < n := by
  unfold cw
  split <;> omega

theorem cw_eq_zero {n : Nat} (a b : Fin n) : cw a b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    unfold cw at h
    split at h <;> omega
  · rintro rfl
    simp [cw]

theorem cw_reverse {n : Nat} (a b : Fin n) (h : a ≠ b) : cw a b + cw b a = n := by
  have hn : a.val ≠ b.val := fun he => h (Fin.ext he)
  unfold cw
  split <;> split <;> omega

/-- A strictly intermediate vertex splits a clockwise arc additively. -/
theorem cw_add_of_inside {n : Nat} (a b c : Fin n) (h : cw a b ≤ cw a c) :
    cw a b + cw b c = cw a c := by
  unfold cw at *
  split at h <;> split at h <;> repeat' first | omega | split

/-- The arithmetic obstruction at the end of the odd-core argument.
Two adjacent core-window starts have intersection of size at most one. -/
theorem width_one_of_adjacent_overlap (m j : Nat) (hstrict : 2*j < m)
    (overlap : ∀ a b : Nat, j ≤ a → a ≤ m-j → j+1 ≤ a → a ≤ m-j+1 →
      j ≤ b → b ≤ m-j → j+1 ≤ b → b ≤ m-j+1 → a = b) :
    m = 2*j+1 := by
  by_cases hn : m = 2*j+1
  · exact hn
  · have hh := overlap (j+1) (j+2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    omega

/-- A monotone lift preserving congruence with the successor is forced to coincide. -/
theorem lift_eq_of_bounds (i n r l : Int) (hr₁ : i+1 ≤ r) (hr₂ : r ≤ i+n)
    (hl₁ : i+1 ≤ l) (hl₂ : l ≤ i+n) (hcong : r % n = l % n) : r = l := by
  have h : 0 < n := by omega
  have hmod : (r-l) % n = 0 := by
    rw [Int.sub_emod, hcong, Int.sub_self, Int.zero_emod]
  by_cases hlt : r < l
  · have hh : 0 < (r-l)+n := by omega
    have hh₂ : (r-l)+n < n := by omega
    have hz : ((r-l)+n) % n = 0 := by simp [hmod]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ r-l+n) hh₂] at hz
    omega
  · rw [Int.emod_eq_of_lt (by omega : 0 ≤ r-l) (by omega : r-l < n)] at hmod
    omega
/-- A strictly increasing, onto self-map of the integer orbit indices
has no skipped index. -/
theorem lifted_step (F : Int → Int)
    (mono : ∀ a b, a < b → F a < F b)
    (onto : ∀ y, ∃ x, F x = y) (i : Int) :
    F (i+1) = F i + 1 := by
  have hn := mono i (i+1) (by omega)
  obtain ⟨x, hx⟩ := onto (F i + 1)
  have hlo : i < x := by
    by_cases hlt : x < i
    · have h := mono x i hlt
      omega
    · by_cases eq : x = i
      · subst x
        omega
      · omega
  by_cases hh : i+1 < x
  · have h : F (i+1) < F i + 1 := hx ▸ mono (i+1) x hh
    omega
  · have he : x = i+1 := by omega
    rwa [he] at hx

/-- Hence on a sorted lift of an orbit, an orientation-preserving permutation
is a single rotation, independently of the size of the orbit. -/
theorem lifted_translation (F : Int → Int)
    (mono : ∀ a b, a < b → F a < F b)
    (onto : ∀ y, ∃ x, F x = y) (i : Int) :
    F i = F 0 + i := by
  have step := lifted_step F mono onto
  cases i with
  | ofNat a =>
    induction a with
    | zero => change F 0 = F 0 + 0; simp
    | succ a ih =>
      change F ((a : Int)+1) = F 0 + ((a : Int)+1)
      change F (a : Int) = F 0 + (a : Int) at ih
      rw [step, ih]
      omega
  | negSucc a =>
    induction a with
    | zero =>
      have h := step (-1)
      change F 0 = F (-1) + 1 at h
      change F (-1) = F 0 + (-1)
      omega
    | succ a ih =>
      have h := step (Int.negSucc (a+1))
      have he : Int.negSucc (a+1) + 1 = Int.negSucc a := by omega
      rw [he] at h
      omega
theorem lifted_orbit_rotation (E R : Int → Int) (m : Int)
    (emb : ∀ a b, a < b → E a < E b)
    (rMono : ∀ a b, a ≤ b → R a ≤ R b)
    (rInj : ∀ a b, R (E a) = R (E b) → a = b)
    (rStable : ∀ a, ∃ b, R (E a) = E b)
    (rOnto : ∀ b, ∃ a, R (E a) = E b)
    (adv : E 0 < R (E 0) ∧ R (E 0) < E m) :
    ∃ j : Int, 0 < j ∧ j < m ∧ ∀ i, R (E i) = E (i+j) := by
  let F : Int → Int := fun a => Classical.choose (rStable a)
  have fEq : ∀ a, R (E a) = E (F a) :=
    fun a => Classical.choose_spec (rStable a)
  have embInj : ∀ a b, E a = E b → a = b := by
    intro a b h
    by_cases hab : a < b
    · have hlt := emb a b hab
      omega
    · by_cases hba : b < a
      · have hlt := emb b a hba
        omega
      · omega
  have fMono : ∀ a b, a < b → F a < F b := by
    intro a b h
    have h₁ := emb a b h
    have h₂ := rMono (E a) (E b) (by omega)
    rw [fEq a, fEq b] at h₂
    by_cases h₃ : F b < F a
    · have hx := emb (F b) (F a) h₃
      omega
    · by_cases h₄ : F a = F b
      · have he : R (E a) = R (E b) := by rw [fEq a, fEq b, h₄]
        have := rInj a b he
        omega
      · omega
  have fOnto : ∀ b, ∃ a, F a = b := by
    intro b
    obtain ⟨a, ha⟩ := rOnto b
    rw [fEq a] at ha
    exact ⟨a, embInj (F a) b ha⟩
  have adv' := adv
  rw [fEq 0] at adv'
  refine ⟨F 0, ?_, ?_, ?_⟩
  · by_cases h : F 0 < 0
    · have h' := emb (F 0) 0 h
      have := adv'.1
      omega
    · by_cases h₀ : F 0 = 0
      · rw [h₀] at adv'
        have := adv'.1
        omega
      · omega
  · by_cases h : m < F 0
    · have h' := emb m (F 0) h
      have := adv'.2
      omega
    · by_cases he : F 0 = m
      · rw [he] at adv'
        have := adv'.2
        omega
      · omega
  · intro i
    have hf := lifted_translation F fMono fOnto i
    rw [fEq i, hf, Int.add_comm]
theorem step_nondecreasing (R : Int → Int) (step : ∀ i, R i ≤ R (i+1)) :
    ∀ a b, a ≤ b → R a ≤ R b := by
  intro a b hab
  have hd : 0 ≤ b-a := by omega
  have hk : (Int.toNat (b-a) : Int) = b-a := Int.toNat_of_nonneg hd
  have he : b = a + (Int.toNat (b-a) : Int) := by omega
  rw [he]
  generalize Int.toNat (b-a) = z
  induction z with
  | zero => simp
  | succ z ih =>
    have h := step (a + (z : Int))
    change R a ≤ R (a+((z : Int)+1))
    have ea : a+((z : Int)+1) = a+(z : Int)+1 := by omega
    rw [ea]
    omega

/-- An abstract version of the monotone-lift and strict-vertex reduction.
The two lifts are determined by the common residue and the shared n-point interval. -/
theorem lifts_nondecreasing_and_strict (n : Int) (hn : 0 < n) (R L : Int → Int)
    (boundsR : ∀ i, i+1 ≤ R i ∧ R i < i+n)
    (boundsL : ∀ i, i+1 ≤ L i ∧ L i < i+n)
    (shift : ∀ i, R (i+1) % n = L i % n)
    (order : ∀ i, R i ≤ L i)
    (period : ∀ i, R (i+n) = R i+n) :
    (∀ a b, a ≤ b → R a ≤ R b) ∧ (∃ i, R i < L i) := by
  have hstep : ∀ i, R (i+1) = L i := by
    intro i
    have hr := boundsR (i+1)
    have hl := boundsL i
    exact lift_eq_of_bounds i n (R (i+1)) (L i) (by omega) (by omega) (by omega) (by omega)
      (shift i)
  refine ⟨step_nondecreasing R (fun i => (hstep i).symm ▸ order i), ?_⟩
  apply Classical.byContradiction
  intro h
  have he : ∀ i, R (i+1) = R i := by
    intro i
    have hp : ¬ R i < L i := fun hi => h ⟨i, hi⟩
    have hle := order i
    have hh := hstep i
    omega
  have hr : ∀ k : Nat, R (k : Int) = R 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change R ((k : Int)+1) = R 0
      rw [he, ih]
  have hpn := period 0
  have hnk : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
  have hc := hr n.toNat
  rw [hnk] at hc
  simp only [Int.zero_add] at hpn
  omega
/-- Terminal classification from the two lift identities and at-most-one overlap.
Indices 0 and 1 already suffice for the overlap contradiction. -/
theorem lifted_odd_core (E R L : Int → Int) (m : Int)
    (emb : ∀ a b, a < b → E a < E b)
    (rMono : ∀ a b, a ≤ b → R a ≤ R b)
    (rInj : ∀ a b, R (E a) = R (E b) → a = b)
    (rStable : ∀ a, ∃ b, R (E a) = E b)
    (rOnto : ∀ b, ∃ a, R (E a) = E b)
    (lStable : ∀ a, ∃ b, L (E a) = E b)
    (inverse : ∀ a, R (L (E a)) = E (a+m))
    (bounds : E 0 < R (E 0) ∧ R (E 0) < E m)
    (strict : R (E 0) < L (E 0))
    (overlap : ∀ x y, R (E 0) ≤ x → x ≤ L (E 0) →
      R (E 1) ≤ x → x ≤ L (E 1) →
      R (E 0) ≤ y → y ≤ L (E 0) →
      R (E 1) ≤ y → y ≤ L (E 1) → x = y) :
    ∃ j : Int, 0 < j ∧ m = 2*j+1 ∧
      (∀ i, R (E i) = E (i+j)) ∧ (∀ i, L (E i) = E (i+j+1)) := by
  obtain ⟨j, hj, hjm, rEq⟩ :=
    lifted_orbit_rotation E R m emb rMono rInj rStable rOnto bounds
  have embInj : ∀ a b, E a = E b → a = b := by
    intro a b h
    by_cases hab : a < b
    · have hlt := emb a b hab
      omega
    · by_cases hba : b < a
      · have hlt := emb b a hba
        omega
      · omega
  have lEq : ∀ i, L (E i) = E (i+m-j) := by
    intro i
    obtain ⟨k, hk⟩ := lStable i
    have hh := inverse i
    rw [hk, rEq k] at hh
    have h := embInj (k+j) (i+m) hh
    have he : k = i+m-j := by omega
    rw [hk, he]
  have s : E j < E (m-j) := by simpa [rEq, lEq] using strict
  have hj₂ : 2*j < m := by
    by_cases hab : m-j < j
    · have h := emb (m-j) j hab
      omega
    · by_cases he : j = m-j
      · rw [← he] at s
        omega
      · omega
  have hj₃ : m = 2*j+1 := by
    by_cases h : m = 2*j+1
    · exact h
    · have hmj : j+2 ≤ m-j := by omega
      have wl : ∀ a b, a ≤ b → E a ≤ E b := by
        intro a b hab
        by_cases he : a = b
        · simp [he]
        · have hs := emb a b (by omega)
          omega
      have hh := overlap (E (j+1)) (E (j+2))
      simp only [rEq, lEq, Int.zero_add] at hh
      have h₁ : E j ≤ E (j+1) := wl _ _ (by omega)
      have h₂ : E (j+1) ≤ E (m-j) := wl _ _ (by omega)
      have h₃ : E (1+j) ≤ E (j+1) := wl _ _ (by omega)
      have h₄ : E (j+1) ≤ E (1+m-j) := wl _ _ (by omega)
      have h₅ : E j ≤ E (j+2) := wl _ _ (by omega)
      have h₆ : E (j+2) ≤ E (m-j) := wl _ _ (by omega)
      have h₇ : E (1+j) ≤ E (j+2) := wl _ _ (by omega)
      have h₈ : E (j+2) ≤ E (1+m-j) := wl _ _ (by omega)
      have hz := embInj _ _ (hh h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
      omega
  refine ⟨j, hj, hj₃, rEq, ?_⟩
  intro i
  rw [lEq]
  congr 1
  omega
/-- Residue of an integer coordinate in a positive finite ambient cycle. -/
def zvertex {n : Nat} (hn : 0 < n) (i : Int) : Fin n :=
  ⟨(i % (n : Int)).toNat, by
    have hz : 0 < (n : Int) := by omega
    have h₁ := Int.emod_nonneg i (by omega : (n : Int) ≠ 0)
    have h₂ := Int.emod_lt_of_pos i hz
    omega⟩

theorem zvertex_period {n : Nat} (hn : 0 < n) (i : Int) :
    zvertex hn (i+n) = zvertex hn i := by
  apply Fin.ext
  change ((i + (n : Int)) % (n : Int)).toNat = (i % (n : Int)).toNat
  simp

theorem zvertex_val_cast {n : Nat} (hn : 0 < n) (i : Int) :
    ((zvertex hn i).val : Int) = i % (n : Int) := by
  change (Int.toNat (i % (n : Int)) : Int) = i % (n : Int)
  exact Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))

theorem zvertex_of_val {n : Nat} (hn : 0 < n) (a : Fin n) :
    zvertex hn (a.val : Int) = a := by
  apply Fin.ext
  change ((a.val : Int) % (n : Int)).toNat = a.val
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (a.val : Int)) (by omega : (a.val : Int) < (n : Int))]
  simp

theorem zvertex_inject_mod {n : Nat} (hn : 0 < n) {i j : Int}
    (h : zvertex hn i = zvertex hn j) : i % (n : Int) = j % (n : Int) := by
  rw [← zvertex_val_cast hn i, ← zvertex_val_cast hn j, h]

theorem zvertex_advance {n : Nat} (hn : 0 < n) (i : Int) (b : Fin n) :
    zvertex hn (i + cw (zvertex hn i) b) = b := by
  let a := zvertex hn i
  have ha : (a.val : Int) = i % (n : Int) := zvertex_val_cast hn i
  have hb : (b.val : Int) % (n : Int) = b.val := Int.emod_eq_of_lt (by omega) (by omega)
  apply Fin.ext
  change ((i+(cw a b : Int)) % (n : Int)).toNat = b.val
  have he : (i + (cw a b : Int)) % (n : Int) =
      ((a.val : Int) + (cw a b : Int)) % (n : Int) := by
    rw [Int.add_emod i, ← ha,
      Int.emod_eq_of_lt (by omega : 0 ≤ (cw a b : Int)) (by have := cw_lt a b; omega)]
  rw [he]
  by_cases hab : a.val ≤ b.val
  · have hh : (a.val : Int) + (cw a b : Int) = b.val := by simp [cw, hab]
    rw [hh, hb]
    simp
  · have hh : (a.val : Int) + (cw a b : Int) = (b.val : Int)+n := by simp [cw, hab]; omega
    rw [hh]
    simp [hb]

def liftEndpoint {n : Nat} (hn : 0 < n) (r : Fin n → Fin n) (i : Int) : Int :=
  i + cw (zvertex hn i) (r (zvertex hn i))

theorem liftEndpoint_mod {n : Nat} (hn : 0 < n) (r : Fin n → Fin n) (i : Int) :
    zvertex hn (liftEndpoint hn r i) = r (zvertex hn i) :=
  zvertex_advance hn i _

theorem liftEndpoint_period {n : Nat} (hn : 0 < n) (r : Fin n → Fin n) (i : Int) :
    liftEndpoint hn r (i+n) = liftEndpoint hn r i+n := by
  simp only [liftEndpoint, zvertex_period]
  omega

theorem liftEndpoint_bounds {n : Nat} (hn : 0 < n) (r : Fin n → Fin n)
    (noLoop : ∀ a, r a ≠ a) (i : Int) :
    i+1 ≤ liftEndpoint hn r i ∧ liftEndpoint hn r i < i+n := by
  let d := cw (zvertex hn i) (r (zvertex hn i))
  have hd := cw_lt (zvertex hn i) (r (zvertex hn i))
  have hp : d ≠ 0 := by
    intro hz
    exact noLoop _ ((cw_eq_zero _ _).mp hz).symm
  unfold liftEndpoint
  change i+1 ≤ i+d ∧ i+d < i+n
  change d < n at hd
  omega
def nextVertex {n : Nat} (hn : 0 < n) (a : Fin n) : Fin n :=
  zvertex hn ((a.val : Int)+1)

theorem zvertex_next {n : Nat} (hn : 0 < n) (i : Int) :
    zvertex hn (i+1) = nextVertex hn (zvertex hn i) := by
  apply Fin.ext
  change ((i+1) % (n : Int)).toNat =
      ((((zvertex hn i).val : Int)+1) % (n : Int)).toNat
  have hi : ((i % (n : Int)) + 1) % (n : Int) = (i+1) % (n : Int) := by
    rw [Int.add_emod (i % (n : Int)), Int.emod_emod, ← Int.add_emod]
  rw [zvertex_val_cast, hi]

theorem endpointLift_mono_strict {n : Nat} (hn : 0 < n) (ρ lam : Fin n → Fin n)
    (ρNoLoop : ∀ a, ρ a ≠ a) (lamNoLoop : ∀ a, lam a ≠ a)
    (shift : ∀ a, ρ (nextVertex hn a) = lam a)
    (order : ∀ a, cw a (ρ a) ≤ cw a (lam a)) :
    (∀ a b, a ≤ b → liftEndpoint hn ρ a ≤ liftEndpoint hn ρ b) ∧
    (∃ i : Fin n, ρ i ≠ lam i) := by
  have shift' : ∀ i, liftEndpoint hn ρ (i+1) % (n : Int) =
      liftEndpoint hn lam i % (n : Int) := by
    intro i
    apply zvertex_inject_mod hn
    rw [liftEndpoint_mod, liftEndpoint_mod, zvertex_next, shift]
  have order' : ∀ i, liftEndpoint hn ρ i ≤ liftEndpoint hn lam i := by
    intro i
    have := order (zvertex hn i)
    unfold liftEndpoint
    omega
  obtain ⟨rm, ⟨i, hi⟩⟩ := lifts_nondecreasing_and_strict (n : Int) (by omega)
    (liftEndpoint hn ρ) (liftEndpoint hn lam)
    (liftEndpoint_bounds hn ρ ρNoLoop) (liftEndpoint_bounds hn lam lamNoLoop)
    shift' order' (liftEndpoint_period hn ρ)
  refine ⟨rm, ⟨zvertex hn i, ?_⟩⟩
  intro he
  unfold liftEndpoint at hi
  rw [he] at hi
  omega
theorem congr_one_turn (n d : Int) (_hn : 0 < n) (hd : 0 < d ∧ d < 2*n)
    (hmod : d % n = 0) : d = n := by
  by_cases h : d < n
  · rw [Int.emod_eq_of_lt (by omega : 0 ≤ d) h] at hmod
    omega
  · have he : (d-n) % n = d % n := by
      rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ d-n) (by omega : d-n < n), hmod] at he
    omega

theorem endpointLift_one_turn {n : Nat} (hn : 0 < n) (ρ lam : Fin n → Fin n)
    (ρNoLoop : ∀ a, ρ a ≠ a) (lamNoLoop : ∀ a, lam a ≠ a)
    (i : Int) (hinv : ρ (lam (zvertex hn i)) = zvertex hn i) :
    liftEndpoint hn ρ (liftEndpoint hn lam i) = i+n := by
  let y := liftEndpoint hn ρ (liftEndpoint hn lam i)
  have hy : zvertex hn y = zvertex hn i := by
    unfold y
    rwa [liftEndpoint_mod, liftEndpoint_mod]
  have hmod := zvertex_inject_mod hn hy
  have hd : (y-i) % (n : Int) = 0 := by
    rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  have b1 := liftEndpoint_bounds hn lam lamNoLoop i
  have b2 := liftEndpoint_bounds hn ρ ρNoLoop (liftEndpoint hn lam i)
  have b3 : 0 < y-i ∧ y-i < 2*(n : Int) := by
    unfold y
    omega
  have := congr_one_turn (n : Int) (y-i) (by omega) b3 hd
  change y = i+n
  omega
def liftOrderedCore {m n : Nat} (hm : 0 < m) (e : Fin m → Fin n) (i : Int) : Int :=
  ((e (zvertex hm i)).val : Int) + (i / (m : Int))*(n : Int)

theorem liftOrderedCore_mod {m n : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m → Fin n) (i : Int) :
    zvertex hn (liftOrderedCore hm e i) = e (zvertex hm i) := by
  apply Fin.ext
  change ((((e (zvertex hm i)).val : Int) + (i / (m : Int))*(n : Int)) % (n : Int)).toNat
    = (e (zvertex hm i)).val
  simp [Int.emod_eq_of_lt (by omega : 0 ≤ ((e (zvertex hm i)).val : Int))
    (by omega : ((e (zvertex hm i)).val : Int) < (n : Int))]

theorem liftOrderedCore_period {m n : Nat} (hm : 0 < m) (e : Fin m → Fin n) (i : Int) :
    liftOrderedCore hm e (i+m) = liftOrderedCore hm e i+n := by
  unfold liftOrderedCore
  rw [zvertex_period, Int.add_ediv_of_dvd_right (Int.dvd_refl _), Int.ediv_self (by omega),
    Int.add_mul, Int.one_mul]
  omega

theorem liftOrderedCore_mono {m n : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m → Fin n)
    (emb : ∀ a b, a.val < b.val → (e a).val < (e b).val) :
    ∀ a b, a < b → liftOrderedCore hm e a < liftOrderedCore hm e b := by
  intro a b hab
  have pq := Int.ediv_le_ediv (by omega : 0 < (m : Int)) (by omega : a ≤ b)
  by_cases h : a/(m : Int) = b/(m : Int)
  · have de := Int.ediv_mul_add_emod a (m : Int)
    have df := Int.ediv_mul_add_emod b (m : Int)
    rw [h] at de
    have hh : a % (m : Int) < b % (m : Int) := by omega
    rw [← zvertex_val_cast hm a, ← zvertex_val_cast hm b] at hh
    have hlt := emb (zvertex hm a) (zvertex hm b) (by omega)
    simp only [liftOrderedCore, h]
    omega
  · have hp : a/(m : Int)+1 ≤ b/(m : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hp (by omega : 0 ≤ (n : Int))
    rw [Int.add_mul, Int.one_mul] at hmul
    unfold liftOrderedCore
    have ha := (e (zvertex hm a)).isLt
    have hb := (e (zvertex hm b)).isLt
    omega

theorem liftOrderedCore_range {m n : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m → Fin n) (x : Int) :
    (∃ i : Int, liftOrderedCore hm e i = x) ↔ ∃ b : Fin m, e b = zvertex hn x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨zvertex hm i, (liftOrderedCore_mod hm hn e i).symm⟩
  · rintro ⟨b, hb⟩
    let i := (b.val : Int) + (m : Int)*(x/(n : Int))
    refine ⟨i, ?_⟩
    have hi : i / (m : Int) = x / (n : Int) ∧ i % (m : Int) = b.val :=
      (Int.ediv_emod_unique (by omega : 0 < (m : Int))).2 ⟨rfl, by omega, by omega⟩
    have hv : zvertex hm i = b := by
      apply Fin.ext
      change (i % (m : Int)).toNat = b.val
      rw [hi.2]
      simp
    rw [liftOrderedCore, hv, hb, hi.1, zvertex_val_cast]
    have := Int.ediv_mul_add_emod x (n : Int)
    omega
theorem zvertex_clockwise_coord {n : Nat} (hn : 0 < n) (i x : Int)
    (lo : i ≤ x) (hi : x < i+n) :
    i + cw (zvertex hn i) (zvertex hn x) = x := by
  let d := cw (zvertex hn i) (zvertex hn x)
  have hd := cw_lt (zvertex hn i) (zvertex hn x)
  have hr := zvertex_inject_mod hn (zvertex_advance hn i (zvertex hn x))
  exact lift_eq_of_bounds (i-1) (n : Int) (i+d) x (by omega)
    (by change d < n at hd; omega) (by omega) (by omega) hr

/-- The order type of a sorted strict orbit of the endpoint maps, using only
the local hypotheses of Propositions 3.4 and 3.5. -/
theorem finite_endpoint_orbit_odd {m n : Nat} (hm : 1 < m) (hn : 0 < n)
    (e : Fin m → Fin n) (emb : ∀ a b, a.val < b.val → (e a).val < (e b).val)
    (ρ lam : Fin n → Fin n)
    (ρNoLoop : ∀ a, ρ a ≠ a) (lamNoLoop : ∀ a, lam a ≠ a)
    (shift : ∀ a, ρ (nextVertex hn a) = lam a)
    (order : ∀ a, cw a (ρ a) ≤ cw a (lam a))
    (strict : ∀ b, cw (e b) (ρ (e b)) < cw (e b) (lam (e b)))
    (ρStable : ∀ b, ∃ c, ρ (e b) = e c)
    (lamStable : ∀ b, ∃ c, lam (e b) = e c)
    (ρlam : ∀ b, ρ (lam (e b)) = e b)
    (lamρ : ∀ b, lam (ρ (e b)) = e b)
    (atMostOne : ∀ a b x y : Fin n, a ≠ b →
      cw a (ρ a) ≤ cw a x → cw a x ≤ cw a (lam a) →
      cw b (ρ b) ≤ cw b x → cw b x ≤ cw b (lam b) →
      cw a (ρ a) ≤ cw a y → cw a y ≤ cw a (lam a) →
      cw b (ρ b) ≤ cw b y → cw b y ≤ cw b (lam b) → x = y) :
    ∃ j : Int, 0 < j ∧ (m : Int) = 2*j+1 ∧
      (∀ b : Fin m, ρ (e b) = e (zvertex (by omega : 0 < m) ((b.val : Int)+j))) ∧
      (∀ b : Fin m, lam (e b) = e (zvertex (by omega : 0 < m) ((b.val : Int)+j+1))) := by
  have hm0 : 0 < m := by omega
  let E := liftOrderedCore hm0 e
  let R := liftEndpoint hn ρ
  let L := liftEndpoint hn lam
  have eMono : ∀ a b, a < b → E a < E b := liftOrderedCore_mono hm0 hn e emb
  have eInj : ∀ a b, E a = E b → a = b := by
    intro a b h
    by_cases hab : a < b
    · have hlt := eMono a b hab
      omega
    · by_cases hba : b < a
      · have hlt := eMono b a hba
        omega
      · omega
  have eMod : ∀ i, zvertex hn (E i) = e (zvertex hm0 i) :=
    liftOrderedCore_mod hm0 hn e
  have ePeriod : ∀ i, E (i+m) = E i+n := liftOrderedCore_period hm0 e
  have eRange : ∀ x, (∃ i : Int, E i = x) ↔ ∃ b : Fin m, e b = zvertex hn x :=
    liftOrderedCore_range hm0 hn e
  have rMod : ∀ i, zvertex hn (R i) = ρ (zvertex hn i) := liftEndpoint_mod hn ρ
  have lMod : ∀ i, zvertex hn (L i) = lam (zvertex hn i) := liftEndpoint_mod hn lam
  have rMono := (endpointLift_mono_strict hn ρ lam ρNoLoop lamNoLoop shift order).1
  have rInj : ∀ a b, R (E a) = R (E b) → a = b := by
    intro a b h
    apply eInj
    have hr : ρ (e (zvertex hm0 a)) = ρ (e (zvertex hm0 b)) := by
      rw [← eMod a, ← eMod b, ← rMod, ← rMod, h]
    have hb : e (zvertex hm0 a) = e (zvertex hm0 b) := by
      rw [← lamρ (zvertex hm0 a), ← lamρ (zvertex hm0 b), hr]
    change E a + cw (zvertex hn (E a)) (ρ (zvertex hn (E a))) =
      E b + cw (zvertex hn (E b)) (ρ (zvertex hn (E b))) at h
    rw [eMod, eMod, hb] at h
    omega
  have rStable : ∀ a, ∃ b, R (E a) = E b := by
    intro a
    obtain ⟨b, hb⟩ := ρStable (zvertex hm0 a)
    have h : e b = zvertex hn (R (E a)) := by rw [rMod, eMod, hb]
    obtain ⟨c, hc⟩ := (eRange _).2 ⟨b, h⟩
    exact ⟨c, hc.symm⟩
  have lStable : ∀ a, ∃ b, L (E a) = E b := by
    intro a
    obtain ⟨b, hb⟩ := lamStable (zvertex hm0 a)
    have h : e b = zvertex hn (L (E a)) := by rw [lMod, eMod, hb]
    obtain ⟨c, hc⟩ := (eRange _).2 ⟨b, h⟩
    exact ⟨c, hc.symm⟩
  have inv : ∀ a, R (L (E a)) = E (a+m) := by
    intro a
    rw [ePeriod]
    apply endpointLift_one_turn hn ρ lam ρNoLoop lamNoLoop
    rw [eMod, ρlam]
  have rOnto : ∀ b, ∃ a, R (E a) = E b := by
    intro b
    obtain ⟨a, ha⟩ := lStable (b-m)
    refine ⟨a, ?_⟩
    have hh := inv (b-m)
    rw [ha] at hh
    have he : b - (m : Int) + (m : Int) = b := by omega
    rwa [he] at hh
  have rBound : ∀ i, i+1 ≤ R i ∧ R i < i+n := liftEndpoint_bounds hn ρ ρNoLoop
  have lBound : ∀ i, i+1 ≤ L i ∧ L i < i+n := liftEndpoint_bounds hn lam lamNoLoop
  have bounds : E 0 < R (E 0) ∧ R (E 0) < E m := by
    have h := rBound (E 0)
    have hp := ePeriod 0
    simp only [Int.zero_add] at hp
    omega
  have strict' : R (E 0) < L (E 0) := by
    have h := strict (zvertex hm0 0)
    change E 0 + cw (zvertex hn (E 0)) (ρ (zvertex hn (E 0))) <
      E 0 + cw (zvertex hn (E 0)) (lam (zvertex hn (E 0)))
    rw [eMod]
    omega
  have distinct : zvertex hn (E 0) ≠ zvertex hn (E 1) := by
    rw [eMod, eMod]
    have hz : (zvertex hm0 0).val = 0 := by simp [zvertex]
    have h1 : (zvertex hm0 1).val = 1 := by
      change ((1 : Int) % (m : Int)).toNat = 1
      rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < (m : Int))]
      rfl
    have h := emb (zvertex hm0 0) (zvertex hm0 1) (by omega)
    intro he
    rw [he] at h
    omega
  have point : ∀ i x, R i ≤ x → x ≤ L i →
      cw (zvertex hn i) (ρ (zvertex hn i)) ≤ cw (zvertex hn i) (zvertex hn x) ∧
      cw (zvertex hn i) (zvertex hn x) ≤ cw (zvertex hn i) (lam (zvertex hn i)) := by
    intro i x lo hi
    have h1 := rBound i
    have h2 := lBound i
    have h := zvertex_clockwise_coord hn i x (by omega) (by omega)
    change i + cw (zvertex hn i) (ρ (zvertex hn i)) ≤ x at lo
    change x ≤ i + cw (zvertex hn i) (lam (zvertex hn i)) at hi
    omega
  have overlap : ∀ x y, R (E 0) ≤ x → x ≤ L (E 0) →
      R (E 1) ≤ x → x ≤ L (E 1) →
      R (E 0) ≤ y → y ≤ L (E 0) →
      R (E 1) ≤ y → y ≤ L (E 1) → x = y := by
    intro x y hx₀ hx₁ hx₂ hx₃ hy₀ hy₁ hy₂ hy₃
    have hxa := point (E 0) x hx₀ hx₁
    have hxb := point (E 1) x hx₂ hx₃
    have hya := point (E 0) y hy₀ hy₁
    have hyb := point (E 1) y hy₂ hy₃
    have hh := atMostOne _ _ _ _ distinct hxa.1 hxa.2 hxb.1 hxb.2 hya.1 hya.2 hyb.1 hyb.2
    have hb₀ := rBound (E 0)
    have hb₁ := lBound (E 0)
    exact lift_eq_of_bounds (E 0) (n : Int) x y (by omega) (by omega) (by omega) (by omega)
      (zvertex_inject_mod hn hh)
  obtain ⟨j, hj, hjm, rEq, lEq⟩ :=
    lifted_odd_core E R L (m : Int) eMono rMono rInj rStable rOnto lStable inv bounds strict' overlap
  refine ⟨j, hj, hjm, ?_, ?_⟩
  · intro b
    have h := congrArg (zvertex hn) (rEq (b.val : Int))
    rw [rMod, eMod, eMod, zvertex_of_val] at h
    exact h
  · intro b
    have h := congrArg (zvertex hn) (lEq (b.val : Int))
    rw [lMod, eMod, eMod, zvertex_of_val] at h
    exact h
open Finset
def arcCC {n : Nat} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => cw a x ≤ cw a b

def arcOO {n : Nat} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => 0 < cw a x ∧ cw a x < cw a b

def arcCO {n : Nat} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => cw a x < cw a b

def arcOC {n : Nat} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => 0 < cw a x ∧ cw a x ≤ cw a b

@[simp] theorem mem_arcCC {n : Nat} (a b x : Fin n) :
    x ∈ arcCC a b ↔ cw a x ≤ cw a b := by simp [arcCC]
@[simp] theorem mem_arcOO {n : Nat} (a b x : Fin n) :
    x ∈ arcOO a b ↔ 0 < cw a x ∧ cw a x < cw a b := by simp [arcOO]
@[simp] theorem mem_arcCO {n : Nat} (a b x : Fin n) :
    x ∈ arcCO a b ↔ cw a x < cw a b := by simp [arcCO]
@[simp] theorem mem_arcOC {n : Nat} (a b x : Fin n) :
    x ∈ arcOC a b ↔ 0 < cw a x ∧ cw a x ≤ cw a b := by simp [arcOC]

theorem cw_add_of_after {n : Nat} (a b c : Fin n) (h : cw a c < cw a b) :
    cw a b + cw b c = n + cw a c := by
  unfold cw at *
  split at h <;> split at h <;> repeat' first | omega | split

theorem mem_arcOO_flip {n : Nat} (a b x : Fin n) (hab : a ≠ b) :
    x ∈ arcOO b a ↔ x ∉ arcCC a b := by
  simp only [mem_arcOO, mem_arcCC, not_le]
  have hr := cw_reverse a b hab
  by_cases h : cw a b < cw a x
  · have hs := cw_add_of_inside a b x h.le
    constructor
    · intro _
      exact h
    · intro _
      have ht := cw_lt a x
      omega
  · constructor
    · intro h'
      by_cases hlt : cw a x < cw a b
      · have ht := cw_add_of_after a b x hlt
        omega
      · have ht := cw_add_of_inside a b x (by omega)
        omega
    · intro hh
      exact False.elim (h hh)

theorem arcCC_card {n : Nat} (a b : Fin n) : (arcCC a b).card = cw a b + 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  let f : Fin (cw a b+1) ↪ Fin n := ⟨fun i => zvertex hn ((a.val : Int)+i.val), by
    intro x y he
    have hh := zvertex_inject_mod hn he
    have hb := cw_lt a b
    have h := lift_eq_of_bounds ((a.val : Int)-1) (n : Int) ((a.val : Int)+x.val) ((a.val : Int)+y.val)
      (by omega) (by omega) (by omega) (by omega) hh
    exact Fin.ext (by omega)⟩
  have hs : Finset.map f Finset.univ = arcCC a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_arcCC]
    constructor
    · rintro ⟨i, rfl⟩
      change cw a (zvertex hn ((a.val : Int)+i.val)) ≤ cw a b
      have hb := cw_lt a b
      have h := zvertex_clockwise_coord hn (a.val : Int) ((a.val : Int)+i.val)
        (by omega) (by omega)
      rw [zvertex_of_val] at h
      omega
    · intro h
      refine ⟨⟨cw a x, by omega⟩, ?_⟩
      change zvertex hn ((a.val : Int)+(cw a x : Int)) = x
      have h := zvertex_advance hn (a.val : Int) x
      rwa [zvertex_of_val] at h
  rw [← hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem all_strict_vertices_odd {n : Nat} (hn : 0 < n) (ρ lam : Fin n → Fin n)
    (ρNoLoop : ∀ a, ρ a ≠ a) (lamNoLoop : ∀ a, lam a ≠ a)
    (shift : ∀ a, ρ (nextVertex hn a) = lam a)
    (order : ∀ a, cw a (ρ a) ≤ cw a (lam a))
    (inverse : ∀ a, ρ a ≠ lam a → lam (ρ a) = a ∧ ρ (ρ a) ≠ lam (ρ a))
    (atMostOne : ∀ a b x y : Fin n, a ≠ b →
      cw a (ρ a) ≤ cw a x → cw a x ≤ cw a (lam a) →
      cw b (ρ b) ≤ cw b x → cw b x ≤ cw b (lam b) →
      cw a (ρ a) ≤ cw a y → cw a y ≤ cw a (lam a) →
      cw b (ρ b) ≤ cw b y → cw b y ≤ cw b (lam b) → x = y) :
    ∃ (m : Nat) (hm : 0 < m) (e : Fin m ↪o Fin n) (j : Int), 0 < j ∧ (m : Int) = 2*j+1 ∧
      (∀ a, (∃ b, e b = a) ↔ ρ a ≠ lam a) ∧
      (∀ b : Fin m, ρ (e b) = e (zvertex hm ((b.val : Int)+j))) ∧
      (∀ b : Fin m, lam (e b) = e (zvertex hm ((b.val : Int)+j+1))) := by
  let S := Finset.univ.filter fun a : Fin n => ρ a ≠ lam a
  have smem : ∀ a, a ∈ S ↔ ρ a ≠ lam a := by intro a; simp [S]
  let m := S.card
  obtain ⟨a, ha⟩ := (endpointLift_mono_strict hn ρ lam ρNoLoop lamNoLoop shift order).2
  have hm : 1 < m := Finset.one_lt_card.mpr
    ⟨a, (smem a).mpr ha, ρ a, (smem _).mpr (inverse a ha).2, (ρNoLoop a).symm⟩
  let e : Fin m ↪o Fin n := S.orderEmbOfFin rfl
  have erange : ∀ a, (∃ b, e b = a) ↔ ρ a ≠ lam a := by
    intro a
    change a ∈ Set.range e ↔ ρ a ≠ lam a
    rw [Finset.range_orderEmbOfFin]
    exact smem a
  let f : S → S := fun a => ⟨ρ a, (smem _).mpr (inverse _ ((smem _).mp a.prop)).2⟩
  have fInj : Function.Injective f := by
    intro a b h
    have hab := congrArg (fun x : S => lam x.val) h
    change lam (ρ a.val) = lam (ρ b.val) at hab
    rw [(inverse _ ((smem _).mp a.prop)).1, (inverse _ ((smem _).mp b.prop)).1] at hab
    exact Subtype.ext hab
  have fOnto := Finite.surjective_of_injective fInj
  have elam : ∀ b, ρ (lam (e b)) = e b ∧ ρ (lam (e b)) ≠ lam (lam (e b)) := by
    intro b
    have hr := (erange (e b)).mp ⟨b, rfl⟩
    obtain ⟨x, hx⟩ := fOnto ⟨e b, (smem _).mpr hr⟩
    have he := congrArg Subtype.val hx
    change ρ x.val = e b at he
    have hh := (smem _).mp x.prop
    have h := (inverse _ hh).1
    rw [← he, h]
    exact ⟨rfl, hh⟩
  have eρStable : ∀ b, ∃ c, ρ (e b) = e c := by
    intro b
    obtain ⟨c,hc⟩ := (erange _).2 (inverse _ ((erange _).1 ⟨b,rfl⟩)).2
    exact ⟨c,hc.symm⟩
  have elamStable : ∀ b, ∃ c, lam (e b) = e c := by
    intro b
    obtain ⟨c,hc⟩ := (erange _).2 (elam b).2
    exact ⟨c,hc.symm⟩
  have estr : ∀ b, cw (e b) (ρ (e b)) < cw (e b) (lam (e b)) := by
    intro b
    have hh := (erange _).1 ⟨b,rfl⟩
    have hlo := order (e b)
    have hxy : ∀ x y, cw (e b) x = cw (e b) y → x = y := by
      intro x y he
      have ha := zvertex_advance hn ((e b).val : Int) x
      have hb := zvertex_advance hn ((e b).val : Int) y
      rw [zvertex_of_val, he] at ha
      rw [zvertex_of_val] at hb
      exact ha.symm.trans hb
    have hne : cw (e b) (ρ (e b)) ≠ cw (e b) (lam (e b)) := fun he => hh (hxy _ _ he)
    omega
  obtain ⟨j,hj,hjm,hρ,hlam⟩ := finite_endpoint_orbit_odd hm hn e e.strictMono ρ lam
    ρNoLoop lamNoLoop shift order estr eρStable elamStable (fun b => (elam b).1)
    (fun b => (inverse _ ((erange _).1 ⟨b,rfl⟩)).1) atMostOne
  exact ⟨m, by omega, e, j, hj, hjm, erange, hρ, hlam⟩
def DirSeparated {n : Nat} (A B : Finset (Fin n)) : Prop :=
  ∃ p q, p ≠ q ∧ A ⊆ arcCC p q ∧ B ⊆ arcOO q p

def Separated {n : Nat} (A B : Finset (Fin n)) : Prop :=
  DirSeparated A B ∨ DirSeparated B A

theorem separated_symm {n : Nat} {A B : Finset (Fin n)} :
    Separated A B → Separated B A := Or.symm

def Saturated {n r : Nat} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ H, A.card = r) ∧
  (∀ A ∈ H, ∀ B ∈ H, ¬ Separated A B) ∧
  (∀ A : Finset (Fin n), A.card = r → A ∉ H → ∃ B ∈ H, Separated A B)

theorem cw_injective_right {n : Nat} (a : Fin n) : Function.Injective (cw a) := by
  intro x y he
  have hn := Nat.zero_lt_of_lt a.isLt
  have hx := zvertex_advance hn (a.val : Int) x
  have hy := zvertex_advance hn (a.val : Int) y
  rw [zvertex_of_val, he] at hx
  rw [zvertex_of_val] at hy
  exact hx.symm.trans hy

theorem mem_arcOO_of_ordered_coords {n : Nat} {p a b x : Fin n}
    (hab : cw p a < cw p b)
    (hx : cw p b < cw p x ∨ cw p x < cw p a) :
    x ∈ arcOO b a := by
  simp only [mem_arcOO]
  have hab' := cw_add_of_after p b a hab
  rcases hx with h | h
  · have hbx := cw_add_of_inside p b x h.le
    have := cw_lt p x
    omega
  · have hbx := cw_add_of_after p b x (by omega)
    have := cw_lt p b
    omega

theorem arcOO_split_of_separated {n : Nat} {A B : Finset (Fin n)} (sep : Separated A B)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    B ⊆ arcOO a b ∨ B ⊆ arcOO b a := by
  rcases sep with ⟨p,q,hpq,hA,hB⟩ | ⟨p,q,hpq,hB,hA⟩
  · have hpa := (mem_arcCC p q a).mp (hA ha)
    have hpb := (mem_arcCC p q b).mp (hA hb)
    by_cases h : cw p a < cw p b
    · right
      intro x hx
      have hh := (mem_arcOO_flip p q x hpq).mp (hB hx)
      have hh' : cw p q < cw p x := by simpa only [mem_arcCC, not_le] using hh
      exact mem_arcOO_of_ordered_coords h (Or.inl (by omega))
    · left
      have h' : cw p b < cw p a := by
        have hn : cw p a ≠ cw p b := fun he => hab (cw_injective_right _ he)
        omega
      intro x hx
      have hh := (mem_arcOO_flip p q x hpq).mp (hB hx)
      have hh' : cw p q < cw p x := by simpa only [mem_arcCC, not_le] using hh
      exact mem_arcOO_of_ordered_coords h' (Or.inl (by omega))
  · have hpa := (mem_arcOO_flip p q a hpq).mp (hA ha)
    have hpb := (mem_arcOO_flip p q b hpq).mp (hA hb)
    have ha' : cw p q < cw p a := by simpa only [mem_arcCC, not_le] using hpa
    have hb' : cw p q < cw p b := by simpa only [mem_arcCC, not_le] using hpb
    by_cases h : cw p a < cw p b
    · right
      intro x hx
      have hh := (mem_arcCC p q x).mp (hB hx)
      exact mem_arcOO_of_ordered_coords h (Or.inr (by omega))
    · left
      have h' : cw p b < cw p a := by
        have hn : cw p a ≠ cw p b := fun he => hab (cw_injective_right _ he)
        omega
      intro x hx
      have hh := (mem_arcCC p q x).mp (hB hx)
      exact mem_arcOO_of_ordered_coords h' (Or.inr (by omega))

theorem endpoint_pair_forced {n r : Nat} {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H)
    {a p q b : Fin n} (hp : a ≠ p) (hq : a ≠ q)
    (hr : ∃ W ∈ H, W ⊆ arcCC a p)
    (hl : ∃ W ∈ H, W ⊆ arcCC q a)
    (lo : cw a p ≤ cw a b) (hi : cw a b ≤ cw a q)
    {A : Finset (Fin n)} (hA : A.card = r) (ha : a ∈ A) (hb : b ∈ A) : A ∈ H := by
  by_contra ht
  have hab : a ≠ b := by
    intro he
    subst b
    have hz : cw a a = 0 := (cw_eq_zero a a).mpr rfl
    have hzero : cw a p = 0 := by omega
    exact hp ((cw_eq_zero a p).mp hzero)
  obtain ⟨B,hB,sep⟩ := sat.2.2 A hA ht
  rcases arcOO_split_of_separated sep ha hb hab with hcase | hcase
  · obtain ⟨W,hW,hs⟩ := hl
    have hBsub : B ⊆ arcOO a q := by
      intro x hx
      have h := (mem_arcOO a b x).mp (hcase hx)
      exact (mem_arcOO a q x).mpr ⟨h.1, by omega⟩
    exact sat.2.1 W hW B hB (Or.inl ⟨q,a,hq.symm,hs,hBsub⟩)
  · obtain ⟨W,hW,hs⟩ := hr
    have hBsub : B ⊆ arcOO p a := by
      intro x hx
      have h := hcase hx
      have hh := (mem_arcOO_flip a b x hab).mp h
      rw [mem_arcCC, not_le] at hh
      exact (mem_arcOO_flip a p x hp).mpr (by rw [mem_arcCC, not_le]; omega)
    exact sat.2.1 W hW B hB (Or.inl ⟨a,p,hp,hs,hBsub⟩)

theorem mem_arcCC_noWrap {n : Nat} {p a b x : Fin n} (hab : cw p a ≤ cw p b) :
    x ∈ arcCC a b ↔ cw p a ≤ cw p x ∧ cw p x ≤ cw p b := by
  rw [mem_arcCC]
  have h := cw_add_of_inside p a b hab
  by_cases hlt : cw p x < cw p a
  · have h' := cw_add_of_after p a x hlt
    have := cw_lt p b
    omega
  · have h' := cw_add_of_inside p a x (by omega)
    omega

theorem closed_arc_separation {n : Nat} {p q s t : Fin n} (hpq : p ≠ q)
    (hqs : cw p q < cw p s) (hst : cw p s ≤ cw p t) :
    DirSeparated (arcCC p q) (arcCC s t) := by
  refine ⟨p,q,hpq,?_,?_⟩
  · exact fun _ h => h
  · intro x hx
    have h := (mem_arcCC_noWrap hst).mp hx
    exact (mem_arcOO_flip p q x hpq).mpr (by rw [mem_arcCC, not_le]; omega)

theorem rset_in_arc_endpoints {n r : Nat} {p q : Fin n} (hpq : p ≠ q) (hr : 2 ≤ r)
    (hrcard : r ≤ (arcCC p q).card) :
    ∃ V : Finset (Fin n), V ⊆ arcCC p q ∧ V.card = r ∧ p ∈ V ∧ q ∈ V := by
  have hp : p ∈ arcCC p q := by
    rw [mem_arcCC, (cw_eq_zero p p).mpr rfl]
    omega
  have hq : q ∈ arcCC p q := by
    rw [mem_arcCC]
  let T := ((arcCC p q).erase p).erase q
  have hq' : q ∈ (arcCC p q).erase p := Finset.mem_erase.mpr ⟨hpq.symm,hq⟩
  have ct : T.card = (arcCC p q).card - 2 := by
    unfold T
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp]
    omega
  obtain ⟨U,hU,cU⟩ := Finset.exists_subset_card_eq (s := T) (n := r-2) (by omega)
  have noP : p ∉ U := by
    intro h
    have hh := Finset.mem_erase.mp (hU h)
    exact (Finset.mem_erase.mp hh.2).1 rfl
  have noQ : q ∉ U := by
    intro h
    exact (Finset.mem_erase.mp (hU h)).1 rfl
  have noP' : p ∉ insert q U := by
    simp [Finset.mem_insert, hpq, noP]
  refine ⟨insert p (insert q U), ?_, ?_, by simp, by simp⟩
  · intro x hx
    rcases (Finset.mem_insert.mp hx) with rfl | hx
    · exact hp
    · rcases (Finset.mem_insert.mp hx) with rfl | hx
      · exact hq
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hU hx)).2).2
  · rw [Finset.card_insert_of_notMem noP', Finset.card_insert_of_notMem noQ, cU]
    omega

theorem band_arcs_large {n r : Nat} {a p q b : Fin n}
    (lo : cw a p ≤ cw a b) (hi : cw a b ≤ cw a q)
    (low : r-1 ≤ cw a p) (high : cw a q ≤ n-r+1) (hr : 2 ≤ r) (hnr : r ≤ n) :
    a ≠ b ∧ r ≤ (arcCC a b).card ∧ r ≤ (arcCC b a).card := by
  have hab : a ≠ b := by
    intro he
    subst b
    have hz : cw a a = 0 := (cw_eq_zero a a).mpr rfl
    omega
  have h := cw_reverse a b hab
  rw [arcCC_card, arcCC_card]
  exact ⟨hab, by omega, by omega⟩

theorem endpoint_overlap {n r : Nat} {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H)
    (hr : 2 ≤ r) (hnr : r ≤ n) (ρ lam : Fin n → Fin n)
    (low : ∀ a, r-1 ≤ cw a (ρ a)) (high : ∀ a, cw a (lam a) ≤ n-r+1)
    (forced : ∀ a b, cw a (ρ a) ≤ cw a b → cw a b ≤ cw a (lam a) →
      ∀ V, V.card = r → a ∈ V → b ∈ V → V ∈ H)
    (a b x y : Fin n) (hab : a ≠ b)
    (haxr : cw a (ρ a) ≤ cw a x) (haxl : cw a x ≤ cw a (lam a))
    (hbxr : cw b (ρ b) ≤ cw b x) (hbxl : cw b x ≤ cw b (lam b))
    (hayr : cw a (ρ a) ≤ cw a y) (hayl : cw a y ≤ cw a (lam a))
    (hbyr : cw b (ρ b) ≤ cw b y) (hbyl : cw b y ≤ cw b (lam b)) : x = y := by
  have asym : ∀ x y, cw a x < cw a y →
      cw a (ρ a) ≤ cw a x → cw a x ≤ cw a (lam a) →
      cw b (ρ b) ≤ cw b x → cw b x ≤ cw b (lam b) →
      cw a (ρ a) ≤ cw a y → cw a y ≤ cw a (lam a) →
      cw b (ρ b) ≤ cw b y → cw b y ≤ cw b (lam b) → False := by
    intro x y hxy haxr haxl hbxr hbxl hayr hayl hbyr hbyl
    obtain ⟨hax,cax,cxa⟩ := band_arcs_large haxr haxl (low a) (high a) hr hnr
    obtain ⟨hay,cay,cya⟩ := band_arcs_large hayr hayl (low a) (high a) hr hnr
    obtain ⟨hbx,cbx,cxb⟩ := band_arcs_large hbxr hbxl (low b) (high b) hr hnr
    obtain ⟨hby,cby,cyb⟩ := band_arcs_large hbyr hbyl (low b) (high b) hr hnr
    by_cases h : cw a b < cw a x
    · obtain ⟨W,hsW,cW,hWb,hWx⟩ := rset_in_arc_endpoints hbx hr cbx
      obtain ⟨V,hsV,cV,hVy,hVa⟩ := rset_in_arc_endpoints hay.symm hr cya
      have hw := forced b x hbxr hbxl W cW hWb hWx
      have hv := forced a y hayr hayl V cV hVa hVy
      have hx := cw_add_of_inside a b x h.le
      have hy := cw_add_of_inside a b y (by omega)
      have hz := cw_reverse a b hab
      have hlt := cw_lt a y
      obtain ⟨p,q,hpq,hhW,hhV⟩ :=
        closed_arc_separation (p := b) (q := x) (s := y) (t := a)
          hbx (by omega) (by omega)
      exact sat.2.1 W hw V hv (Or.inl ⟨p,q,hpq,hsW.trans hhW,hsV.trans hhV⟩)
    · by_cases h' : cw a b < cw a y
      · obtain ⟨W,hsW,cW,hWa,hWx⟩ := rset_in_arc_endpoints hax hr cax
        obtain ⟨V,hsV,cV,hVb,hVy⟩ := rset_in_arc_endpoints hby hr cby
        have hw := forced a x haxr haxl W cW hWa hWx
        have hv := forced b y hbyr hbyl V cV hVb hVy
        have hne : cw a b ≠ cw a x := fun he => hbx (cw_injective_right a he)
        obtain ⟨p,q,hpq,hhW,hhV⟩ :=
          closed_arc_separation (p := a) (q := x) (s := b) (t := y)
            hax (by omega) (by omega)
        exact sat.2.1 W hw V hv (Or.inl ⟨p,q,hpq,hsW.trans hhW,hsV.trans hhV⟩)
      · obtain ⟨W,hsW,cW,hWa,hWx⟩ := rset_in_arc_endpoints hax hr cax
        obtain ⟨V,hsV,cV,hVy,hVb⟩ := rset_in_arc_endpoints hby.symm hr cyb
        have hw := forced a x haxr haxl W cW hWa hWx
        have hv := forced b y hbyr hbyl V cV hVb hVy
        obtain ⟨p,q,hpq,hhW,hhV⟩ :=
          closed_arc_separation (p := a) (q := x) (s := y) (t := b)
            hax (by omega) (by omega)
        exact sat.2.1 W hw V hv (Or.inl ⟨p,q,hpq,hsW.trans hhW,hsV.trans hhV⟩)
  by_cases h : cw a x < cw a y
  · exact False.elim (asym x y h haxr haxl hbxr hbxl hayr hayl hbyr hbyl)
  · by_cases h' : cw a y < cw a x
    · exact False.elim (asym y x h' hayr hayl hbyr hbyl haxr haxl hbxr hbxl)
    · exact cw_injective_right a (by omega)

theorem separated_not_mem_both {n : Nat} {A B : Finset (Fin n)} (sep : Separated A B)
    {x : Fin n} (ha : x ∈ A) (hb : x ∈ B) : False := by
  rcases sep with ⟨p,q,hpq,hA,hB⟩ | ⟨p,q,hpq,hB,hA⟩
  · exact (mem_arcOO_flip p q x hpq).mp (hB hb) (hA ha)
  · exact (mem_arcOO_flip p q x hpq).mp (hA ha) (hB hb)

theorem separated_gap {n : Nat} {A B : Finset (Fin n)} (hA : 2 ≤ A.card) (hB : B.Nonempty) :
    Separated A B ↔
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ Disjoint A (arcOO a b) ∧ B ⊆ arcOO a b := by
  constructor
  · intro hs
    obtain ⟨x,hxB⟩ := hB
    let V := A.image (cw x)
    have hV : V.Nonempty := (Finset.card_pos.mp (by omega : 0 < A.card)).image _
    obtain ⟨a,ha,haV⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
    obtain ⟨b,hb,hbV⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    have bounds : ∀ z ∈ A, cw x a ≤ cw x z ∧ cw x z ≤ cw x b := by
      intro z hz
      have hh : cw x z ∈ V := Finset.mem_image_of_mem _ hz
      rw [haV,hbV]
      exact ⟨Finset.min'_le V _ hh, Finset.le_max' V _ hh⟩
    have hab : a ≠ b := by
      intro he
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      have h := bounds u hu
      have h' := bounds v hv
      rw [he] at h h'
      exact huv (cw_injective_right x (by omega))
    have hlt : cw x a < cw x b := by
      have h := (bounds a ha).2
      have hn : cw x a ≠ cw x b := fun he => hab (cw_injective_right x he)
      omega
    have ha0 : 0 < cw x a := by
      by_cases hh : cw x a = 0
      · have he := (cw_eq_zero x a).mp hh
        exact False.elim (separated_not_mem_both hs ha (he ▸ hxB))
      · omega
    have hAc : A ⊆ arcCC a b := fun z hz => (mem_arcCC_noWrap hlt.le).mpr (bounds z hz)
    rcases arcOO_split_of_separated hs ha hb hab with hbad | hgood
    · have hxx := (mem_arcOO a b x).mp (hbad hxB)
      have hax := cw_add_of_after x a x (by simpa only [(cw_eq_zero x x).mpr rfl] using ha0)
      have hab' := cw_add_of_inside x a b hlt.le
      have hbn := cw_lt x b
      have hxx0 : cw x x = 0 := (cw_eq_zero x x).mpr rfl
      omega
    · refine ⟨b,hb,a,ha,hab.symm,Finset.disjoint_left.mpr ?_,hgood⟩
      intro z hz hzz
      exact (mem_arcOO_flip a b z hab).mp hzz (hAc hz)
  · rintro ⟨a,ha,b,hb,hab,hd,hB'⟩
    refine Or.inl ⟨b,a,hab.symm,?_,hB'⟩
    intro x hx
    by_contra hh
    exact (Finset.disjoint_left.mp hd hx) ((mem_arcOO_flip b a x hab.symm).mpr hh)

theorem cw_next {n : Nat} (hn : 0 < n) (a x : Fin n) :
    cw a (nextVertex hn x) = if cw a x+1 < n then cw a x+1 else 0 := by
  let i := (a.val : Int) + (cw a x : Int)
  have he : zvertex hn i = x := by
    have hh := zvertex_advance hn (a.val : Int) x
    rwa [zvertex_of_val] at hh
  have hnex : zvertex hn (i+1) = nextVertex hn x := by rw [zvertex_next,he]
  by_cases hh : cw a x+1 < n
  · rw [ite_eq_left hh, ← hnex]
    have h := zvertex_clockwise_coord hn (a.val : Int) (i+1)
      (by unfold i; omega) (by unfold i; omega)
    rw [zvertex_of_val] at h
    unfold i at h ⊢
    omega
  · rw [ite_eq_right hh, ← hnex]
    have hn' := cw_lt a x
    have h : i+1 = (a.val : Int)+(n : Int) := by unfold i; omega
    rw [h,zvertex_period,zvertex_of_val]
    exact (cw_eq_zero a a).mpr rfl

theorem arcOO_pred {n : Nat} (hn : 0 < n) {a b v : Fin n}
    (hv : nextVertex hn v ∈ arcOO a b) (ha : v ≠ a) :
    v ∈ arcOO a b := by
  rw [mem_arcOO,cw_next] at hv
  rw [mem_arcOO]
  have h : cw a v ≠ 0 := fun h => ha ((cw_eq_zero a v).mp h).symm
  split at hv <;> omega

theorem separated_insert_pred {n : Nat} (hn : 0 < n) {A B : Finset (Fin n)} {v : Fin n}
    (sep : Separated A B) (hB : 2 ≤ B.card)
    (hnext : nextVertex hn v ∈ A) (hv : v ∉ B) :
    Separated (insert v A) B := by
  have hAn : A.Nonempty := ⟨_,hnext⟩
  have hAn' : (insert v A).Nonempty := ⟨v,by simp⟩
  obtain ⟨p,hp,q,hq,hpq,hdis,hsub⟩ := (separated_gap hB hAn).mp (separated_symm sep)
  apply separated_symm
  refine (separated_gap hB hAn').mpr ⟨p,hp,q,hq,hpq,hdis,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact arcOO_pred hn (hsub hnext) (fun he => hv (he.symm ▸ hp))
  · exact hsub hx

theorem separated_mono_left {n : Nat} {A A' B : Finset (Fin n)} (hs : Separated A B)
    (h : A' ⊆ A) : Separated A' B := by
  rcases hs with ⟨p,q,hpq,hA,hB⟩ | ⟨p,q,hpq,hB,hA⟩
  · exact Or.inl ⟨p,q,hpq,h.trans hA,hB⟩
  · exact Or.inr ⟨p,q,hpq,hB,h.trans hA⟩

def LeftWitness {n : Nat} (H : Finset (Finset (Fin n))) (a q : Fin n) : Prop :=
  ∃ A ∈ H, a ∈ A ∧ A ⊆ arcCC q a

def RightWitness {n : Nat} (H : Finset (Finset (Fin n))) (a p : Fin n) : Prop :=
  ∃ A ∈ H, a ∈ A ∧ A ⊆ arcCC a p

def MinimalLeft {n : Nat} (H : Finset (Finset (Fin n))) (a q : Fin n) : Prop :=
  LeftWitness H a q ∧ ∀ q', LeftWitness H a q' → cw q a ≤ cw q' a

def MinimalRight {n : Nat} (H : Finset (Finset (Fin n))) (a p : Fin n) : Prop :=
  RightWitness H a p ∧ ∀ p', RightWitness H a p' → cw a p ≤ cw a p'

theorem cw_next_one {n : Nat} (hn : 1 < n) (a : Fin n) :
    cw a (nextVertex (by omega : 0 < n) a) = 1 := by
  rw [cw_next, (cw_eq_zero a a).mpr rfl]
  simp [hn]

theorem left_shortened {n r : Nat} (hn : 1 < n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a q : Fin n}
    (ml : MinimalLeft H a q) (large : r < (arcCC q a).card) :
    ∃ B ∈ H, q ∈ B ∧ B ⊆ arcOC a q := by
  let v := nextVertex (by omega : 0 < n) q
  have huv : cw q v = 1 := cw_next_one hn q
  have hhcard := arcCC_card q a
  have hqa : q ≠ a := by
    intro he
    subst q
    rw [(cw_eq_zero a a).mpr rfl] at hhcard
    omega
  have hva : v ≠ a := by
    intro he
    rw [he] at huv
    omega
  have short : cw v a < cw q a := by
    have := cw_add_of_inside q v a (by omega)
    omega
  have afterErase : ∀ x, x ∈ arcCC q a → x ≠ q → x ∈ arcCC v a := by
    intro x hx hne
    have hh : cw q v ≤ cw q a := by omega
    apply (mem_arcCC_noWrap hh).mpr
    have hx' := (mem_arcCC q a x).mp hx
    have hp : cw q x ≠ 0 := fun he => hne ((cw_eq_zero q x).mp he).symm
    omega
  obtain ⟨A,hA,hAa,hAs⟩ := ml.1
  have hAq : q ∈ A := by
    by_contra ht
    have hnA : A ⊆ arcCC v a := fun x hx =>
      afterErase x (hAs hx) (fun he => ht (he ▸ hx))
    have := ml.2 v ⟨A,hA,hAa,hnA⟩
    omega
  have hw : ∃ w ∈ arcCC q a, w ∉ A ∧ (w = v ∨ v ∈ A) := by
    by_cases h : v ∈ A
    · have hnot : ¬ arcCC q a ⊆ A := by
        intro hs
        have hca := Finset.card_le_card hs
        have hc := sat.1 A hA
        omega
      obtain ⟨w,hw,hwa⟩ := Finset.not_subset.mp hnot
      exact ⟨w,hw,hwa,Or.inr h⟩
    · exact ⟨v,(mem_arcCC q a v).mpr (by omega),h,Or.inl rfl⟩
  obtain ⟨w,hwar,hwA,hwv⟩ := hw
  let T := insert w (A.erase q)
  have hwq : w ≠ q := fun he => hwA (he.symm ▸ hAq)
  have hTw : w ∈ T := Finset.mem_insert_self _ _
  have hTa : a ∈ T := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqa.symm,hAa⟩)
  have hTv : v ∈ T := by
    rcases hwv with rfl | hvA
    · exact hTw
    · have hvq : v ≠ q := by
        intro he
        rw [he,(cw_eq_zero q q).mpr rfl] at huv
        omega
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvq,hvA⟩)
  have hTs : T ⊆ arcCC v a := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact afterErase _ hwar hwq
    · exact afterErase x (hAs (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
  have hTc : T.card = r := by
    have hw' : w ∉ A.erase q := fun h => hwA ((Finset.mem_erase.mp h).2)
    unfold T
    rw [Finset.card_insert_of_notMem hw',Finset.card_erase_of_mem hAq,sat.1 A hA]
    omega
  have hT : T ∉ H := by
    intro ht
    have := ml.2 v ⟨T,ht,hTa,hTs⟩
    omega
  obtain ⟨B,hB,sep⟩ := sat.2.2 T hTc hT
  have hBq : q ∈ B := by
    by_contra hqB
    have hb2 : 2 ≤ B.card := by rwa [sat.1 B hB]
    have hs := separated_insert_pred (by omega : 0 < n) sep hb2 hTv hqB
    have subA : A ⊆ insert q T := by
      intro x hx
      by_cases he : x = q
      · subst x
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hx⟩))
    exact sat.2.1 A hA B hB (separated_mono_left hs subA)
  rcases arcOO_split_of_separated sep hTa hTv hva.symm with hsmall | hlarge
  · refine ⟨B,hB,hBq,?_⟩
    intro x hx
    have h := (mem_arcOO a v x).mp (hsmall hx)
    have hnex : cw a v = cw a q + 1 := by
      change cw a (nextVertex (by omega : 0 < n) q) = cw a q + 1
      rw [cw_next]
      have hh := cw_reverse q a hqa
      rw [ite_eq_left (by omega : cw a q + 1 < n)]
    exact (mem_arcOC a q x).mpr ⟨h.1,by omega⟩
  · have h := (mem_arcOO v a q).mp (hlarge hBq)
    have hqa' := cw_reverse q a hqa
    have hqv : q ≠ v := by
      intro he
      rw [← he,(cw_eq_zero q q).mpr rfl] at huv
      omega
    have hrev := cw_reverse q v hqv
    have hadd := cw_add_of_inside q v a (by omega)
    omega

def reverseVertex {n : Nat} (a : Fin n) : Fin n :=
  ⟨n-1-a.val,by have := a.isLt; omega⟩

@[simp] theorem reverseVertex_twice {n : Nat} (a : Fin n) : reverseVertex (reverseVertex a) = a := by
  apply Fin.ext
  unfold reverseVertex
  have := a.isLt
  simp
  omega

theorem cw_reverseVertex {n : Nat} (a b : Fin n) :
    cw (reverseVertex b) (reverseVertex a) = cw a b := by
  have ha := a.isLt
  have hb := b.isLt
  unfold cw reverseVertex
  simp
  repeat' first | omega | split

def reverseEmbedding (n : Nat) : Fin n ↪ Fin n := ⟨reverseVertex,
  fun _ _ h => by
    have := congrArg reverseVertex h
    simpa using this⟩

def reverseEdge {n : Nat} (A : Finset (Fin n)) : Finset (Fin n) :=
  A.map (reverseEmbedding n)

@[simp] theorem reverseEdge_mem {n : Nat} (A : Finset (Fin n)) (x : Fin n) :
    x ∈ reverseEdge A ↔ reverseVertex x ∈ A := by
  simp only [reverseEdge, Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change reverseVertex (reverseVertex y) ∈ A
    simpa
  · intro hx
    exact ⟨reverseVertex x,hx,reverseVertex_twice x⟩

@[simp] theorem reverseEdge_twice {n : Nat} (A : Finset (Fin n)) :
    reverseEdge (reverseEdge A) = A := by ext x; simp

@[simp] theorem reverseEdge_card {n : Nat} (A : Finset (Fin n)) :
    (reverseEdge A).card = A.card := Finset.card_map _

def reverseFamily {n : Nat} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.image reverseEdge

@[simp] theorem reverseFamily_mem {n : Nat} (H : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    A ∈ reverseFamily H ↔ reverseEdge A ∈ H := by
  simp only [reverseFamily, Finset.mem_image]
  constructor
  · rintro ⟨B,hB,rfl⟩
    simpa
  · intro h
    exact ⟨_,h,reverseEdge_twice A⟩

theorem arcCC_reverseVertex_iff {n : Nat} (a b x : Fin n) :
    reverseVertex x ∈ arcCC (reverseVertex b) (reverseVertex a) ↔ x ∈ arcCC a b := by
  rw [mem_arcCC,mem_arcCC,cw_reverseVertex,cw_reverseVertex]
  by_cases h : x = b
  · subst x
    rw [(cw_eq_zero b b).mpr rfl]
    omega
  · by_cases h' : x = a
    · subst x
      rw [(cw_eq_zero a a).mpr rfl]
      omega
    · have hax := cw_reverse a x (Ne.symm h')
      by_cases hlt : cw a x < cw a b
      · have htt := cw_add_of_inside a x b hlt.le
        omega
      · by_cases he : x = b
        · exact False.elim (h he)
        · have hb : cw a b < cw a x := by
            have hh : cw a x ≠ cw a b := fun he => h (cw_injective_right a he)
            omega
          have htt := cw_add_of_after a x b hb
          have hb' := cw_lt a x
          omega

theorem arcOO_reverseVertex_iff {n : Nat} (a b x : Fin n) (hab : a ≠ b) :
    reverseVertex x ∈ arcOO (reverseVertex b) (reverseVertex a) ↔ x ∈ arcOO a b := by
  have hn : reverseVertex a ≠ reverseVertex b := (reverseEmbedding n).injective.ne hab
  rw [mem_arcOO_flip (reverseVertex a) (reverseVertex b) _ hn,
    mem_arcOO_flip b a x hab.symm, arcCC_reverseVertex_iff]

theorem separated_reverse {n : Nat} {A B : Finset (Fin n)} (hs : Separated A B) :
    Separated (reverseEdge A) (reverseEdge B) := by
  have dir : ∀ A B : Finset (Fin n), DirSeparated A B →
      DirSeparated (reverseEdge A) (reverseEdge B) := by
    intro A B h
    obtain ⟨p,q,hpq,hA,hB⟩ := h
    refine ⟨reverseVertex q,reverseVertex p,(reverseEmbedding n).injective.ne hpq.symm,?_,?_⟩
    · intro x hx
      have hh := hA ((reverseEdge_mem A x).mp hx)
      have h := (arcCC_reverseVertex_iff p q (reverseVertex x)).mpr hh
      simpa using h
    · intro x hx
      have hh := hB ((reverseEdge_mem B x).mp hx)
      have h := (arcOO_reverseVertex_iff q p (reverseVertex x) hpq.symm).mpr hh
      simpa using h
  rcases hs with h | h
  · exact Or.inl (dir _ _ h)
  · exact Or.inr (dir _ _ h)

theorem saturated_reverse {n r : Nat} {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) :
    Saturated (r := r) (reverseFamily H) := by
  refine ⟨?_,?_,?_⟩
  · intro A hA
    have h := sat.1 (reverseEdge A) ((reverseFamily_mem H A).mp hA)
    simpa using h
  · intro A hA B hB hs
    exact sat.2.1 (reverseEdge A) ((reverseFamily_mem H A).mp hA)
      (reverseEdge B) ((reverseFamily_mem H B).mp hB) (separated_reverse hs)
  · intro A cA hA
    have hA' : reverseEdge A ∉ H := fun h => hA ((reverseFamily_mem H A).mpr h)
    obtain ⟨B,hB,hs⟩ := sat.2.2 _ (by simpa using cA) hA'
    refine ⟨reverseEdge B,(reverseFamily_mem H _).mpr (by simpa using hB),?_⟩
    simpa using separated_reverse hs

theorem rightWitness_reflect {n : Nat} {H : Finset (Finset (Fin n))} {a p : Fin n} :
    RightWitness H a p ↔ LeftWitness (reverseFamily H) (reverseVertex a) (reverseVertex p) := by
  constructor
  · rintro ⟨A,hA,hAa,hAs⟩
    refine ⟨reverseEdge A,(reverseFamily_mem H _).mpr (by simpa using hA),by simpa,?_⟩
    intro x hx
    have hh := hAs ((reverseEdge_mem A x).mp hx)
    have h := (arcCC_reverseVertex_iff a p (reverseVertex x)).mpr hh
    simpa using h
  · rintro ⟨A,hA,hAa,hAs⟩
    refine ⟨reverseEdge A,(reverseFamily_mem H _).mp hA,by simpa,?_⟩
    intro x hx
    exact (arcCC_reverseVertex_iff a p x).mp (hAs ((reverseEdge_mem A x).mp hx))

theorem minimalRight_reflect {n : Nat} {H : Finset (Finset (Fin n))} {a p : Fin n}
    (m : MinimalRight H a p) :
    MinimalLeft (reverseFamily H) (reverseVertex a) (reverseVertex p) := by
  refine ⟨rightWitness_reflect.mp m.1,?_⟩
  intro q hq
  have q' : RightWitness H a (reverseVertex q) := by
    apply rightWitness_reflect.mpr
    simpa using hq
  have h := m.2 _ q'
  rw [cw_reverseVertex, ← reverseVertex_twice q, cw_reverseVertex]
  exact h

theorem arcOC_reverseVertex_iff {n : Nat} (a b x : Fin n) (_hab : a ≠ b) :
    reverseVertex x ∈ arcOC (reverseVertex b) (reverseVertex a) ↔ x ∈ arcCO a b := by
  have hh := arcCC_reverseVertex_iff a b x
  rw [mem_arcCC, mem_arcCC] at hh
  by_cases h : x = b
  · subst x
    simp [mem_arcOC,mem_arcCO,cw_eq_zero]
  · have hzero : cw (reverseVertex b) (reverseVertex x) ≠ 0 := by
      intro he
      exact h ((reverseEmbedding n).injective ((cw_eq_zero _ _).mp he).symm)
    have hne : cw a x ≠ cw a b := fun he => h (cw_injective_right a he)
    rw [mem_arcOC,mem_arcCO]
    omega

theorem right_shortened {n r : Nat} (hn : 1 < n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a p : Fin n}
    (mr : MinimalRight H a p) (large : r < (arcCC a p).card) :
    ∃ B ∈ H, p ∈ B ∧ B ⊆ arcCO p a := by
  have larg' : r < (arcCC (reverseVertex p) (reverseVertex a)).card := by
    rwa [arcCC_card,cw_reverseVertex,← arcCC_card]
  obtain ⟨B,hB,hBp,hBs⟩ := left_shortened hn hr (saturated_reverse sat)
    (minimalRight_reflect mr) larg'
  have hpa : p ≠ a := by
    intro he
    subst p
    have h := arcCC_card a a
    rw [(cw_eq_zero a a).mpr rfl] at h
    omega
  refine ⟨reverseEdge B,(reverseFamily_mem H B).mp hB,by simpa,?_⟩
  intro x hx
  exact (arcOC_reverseVertex_iff p a x hpa).mp (hBs ((reverseEdge_mem B x).mp hx))

theorem arcOC_card {n : Nat} (a b : Fin n) : (arcOC a b).card = cw a b := by
  have he : arcOC a b = (arcCC a b).erase a := by
    ext x
    rw [mem_arcOC,Finset.mem_erase,mem_arcCC]
    have h : (0 < cw a x) ↔ x ≠ a := by
      rw [Nat.pos_iff_ne_zero,ne_eq,cw_eq_zero,ne_eq,eq_comm]
    rw [h]
  have ha : a ∈ arcCC a b := (mem_arcCC a b a).mpr (by rw [(cw_eq_zero a a).mpr rfl]; omega)
  rw [he,Finset.card_erase_of_mem ha,arcCC_card]
  omega

theorem minimalLeft_bounds {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a q : Fin n}
    (ml : MinimalLeft H a q) :
    r ≤ cw a q ∧ cw a q ≤ n-r+1 := by
  obtain ⟨A,hA,hAa,hAs⟩ := ml.1
  have hc := Finset.card_le_card hAs
  rw [sat.1 A hA,arcCC_card] at hc
  have hqa : q ≠ a := by
    intro he
    subst q
    rw [(cw_eq_zero a a).mpr rfl] at hc
    omega
  have hsum := cw_reverse a q hqa.symm
  refine ⟨?_,by omega⟩
  by_contra ht
  have hlarge : r < (arcCC q a).card := by rw [arcCC_card]; omega
  obtain ⟨B,hB,_,hBs⟩ := left_shortened (by omega : 1 < n) hr sat ml hlarge
  have hh := Finset.card_le_card hBs
  rw [sat.1 B hB,arcOC_card] at hh
  omega

theorem minimalRight_bounds {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a p : Fin n}
    (mr : MinimalRight H a p) :
    r-1 ≤ cw a p ∧ cw a p ≤ n-r := by
  have h := minimalLeft_bounds hnr hr (saturated_reverse sat) (minimalRight_reflect mr)
  rw [cw_reverseVertex] at h
  have hpa : p ≠ a := by
    intro he
    subst p
    have hh := (cw_eq_zero a a).mpr rfl
    omega
  have hsum := cw_reverse a p hpa.symm
  omega

theorem endpoint_order {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a p q : Fin n}
    (mr : MinimalRight H a p) (ml : MinimalLeft H a q) :
    cw a p ≤ cw a q := by
  have bp := minimalRight_bounds hnr hr sat mr
  have bq := minimalLeft_bounds hnr hr sat ml
  by_contra ht
  have hpn : p ≠ a := by
    intro he
    subst p
    have hh := (cw_eq_zero a a).mpr rfl
    omega
  have hqn : q ≠ a := by
    intro he
    subst q
    have hh := (cw_eq_zero a a).mpr rfl
    omega
  have sumq := cw_reverse a q hqn.symm
  have sump := cw_reverse a p hpn.symm
  have lc : r < (arcCC q a).card := by rw [arcCC_card]; omega
  have rc : r < (arcCC a p).card := by rw [arcCC_card]; omega
  obtain ⟨A,hA,_,hAs⟩ := left_shortened (by omega : 1 < n) hr sat ml lc
  obtain ⟨B,hB,_,hBs⟩ := right_shortened (by omega : 1 < n) hr sat mr rc
  refine sat.2.1 A hA B hB (Or.inl ⟨a,q,hqn.symm,?_,?_⟩)
  · intro x hx
    exact (mem_arcCC a q x).mpr ((mem_arcOC a q x).mp (hAs hx)).2
  · intro x hx
    have hh := (mem_arcCO p a x).mp (hBs hx)
    apply (mem_arcOO_flip a q x hqn.symm).mpr
    rw [mem_arcCC,not_le]
    by_cases hlt : cw a x < cw a p
    · have h := cw_add_of_after a p x hlt
      omega
    · omega

theorem rightWitness_of_nonempty_edge {n : Nat} {H : Finset (Finset (Fin n))} {a : Fin n}
    (h : ∃ A ∈ H, a ∈ A) : ∃ p, RightWitness H a p := by
  obtain ⟨A,hA,hAa⟩ := h
  let V := A.image (cw a)
  have hn : V.Nonempty := (show A.Nonempty from ⟨a,hAa⟩).image _
  obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp (Finset.max'_mem V hn)
  refine ⟨p,A,hA,hAa,?_⟩
  intro x hx
  rw [mem_arcCC,hpv]
  exact Finset.le_max' V _ (Finset.mem_image_of_mem _ hx)

theorem minimalRight_exists {n : Nat} {H : Finset (Finset (Fin n))} {a : Fin n}
    (h : ∃ A ∈ H, a ∈ A) : ∃ p, MinimalRight H a p := by
  classical
  obtain ⟨p,hp⟩ := rightWitness_of_nonempty_edge h
  let V := (Finset.univ.filter (RightWitness H a)).image (cw a)
  have hv : V.Nonempty :=
    ⟨cw a p, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)⟩
  obtain ⟨q,hq,hqv⟩ := Finset.mem_image.mp (Finset.min'_mem V hv)
  refine ⟨q,(Finset.mem_filter.mp hq).2,?_⟩
  intro u hu
  rw [hqv]
  exact Finset.min'_le V _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))

theorem minimalLeft_exists {n : Nat} {H : Finset (Finset (Fin n))} {a : Fin n}
    (h : ∃ A ∈ H, a ∈ A) : ∃ q, MinimalLeft H a q := by
  classical
  obtain ⟨p,hp⟩ := rightWitness_of_nonempty_edge (H := reverseFamily H) (a := reverseVertex a) (by
    obtain ⟨A,hA,hAa⟩ := h
    exact ⟨reverseEdge A,(reverseFamily_mem H _).mpr (by simpa using hA),by simpa⟩)
  let V := (Finset.univ.filter (LeftWitness H a)).image (fun q => cw q a)
  have hp' : LeftWitness H a (reverseVertex p) := by
    obtain ⟨A,hA,hAa,hAs⟩ := hp
    refine ⟨reverseEdge A,(reverseFamily_mem H _).mp hA,by simpa,?_⟩
    intro x hx
    have hh := hAs ((reverseEdge_mem A x).mp hx)
    apply (arcCC_reverseVertex_iff (reverseVertex p) a x).mp
    simpa using hh
  have hv : V.Nonempty :=
    ⟨cw (reverseVertex p) a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩)⟩
  obtain ⟨q,hq,hqv⟩ := Finset.mem_image.mp (Finset.min'_mem V hv)
  refine ⟨q,(Finset.mem_filter.mp hq).2,?_⟩
  intro u hu
  rw [hqv]
  exact Finset.min'_le V _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))

theorem mem_arcOO_advance {n : Nat} {p q x y : Fin n} (hx : x ∈ arcOO p q)
    (hy : q ∉ arcCC x y) : y ∈ arcOO p q := by
  rw [mem_arcOO] at hx ⊢
  rw [mem_arcCC,not_le] at hy
  have hs := cw_add_of_inside p x q (by omega)
  by_cases hh : cw p y < cw p x
  · have hadd := cw_add_of_after p x y hh
    have := cw_lt p q
    omega
  · have hadd := cw_add_of_inside p x y (by omega)
    omega

theorem separated_insert_along_empty {n : Nat} {A B : Finset (Fin n)} {x y : Fin n}
    (sep : Separated A B) (hB : 2 ≤ B.card)
    (hx : x ∈ A) (hv : Disjoint B (arcCC x y)) :
    Separated (insert y A) B := by
  have hAn : A.Nonempty := ⟨_,hx⟩
  have hAn' : (insert y A).Nonempty := ⟨y,by simp⟩
  obtain ⟨p,hp,q,hq,hpq,hdis,hsub⟩ := (separated_gap hB hAn).mp (separated_symm sep)
  apply separated_symm
  refine (separated_gap hB hAn').mpr ⟨p,hp,q,hq,hpq,hdis,?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact mem_arcOO_advance (hsub hx) (Finset.disjoint_left.mp hv hq)
  · exact hsub hz

theorem rightEndpoint_mem {n : Nat} {H : Finset (Finset (Fin n))} {a p : Fin n}
    (m : MinimalRight H a p) {A : Finset (Fin n)} (hA : A ∈ H) (ha : a ∈ A)
    (hs : A ⊆ arcCC a p) : p ∈ A := by
  let V := A.image (cw a)
  have hn : V.Nonempty := (show A.Nonempty from ⟨a,ha⟩).image _
  obtain ⟨b,hb,hbv⟩ := Finset.mem_image.mp (Finset.max'_mem V hn)
  have sub : A ⊆ arcCC a b := by
    intro x hx
    rw [mem_arcCC,hbv]
    exact Finset.le_max' V _ (Finset.mem_image_of_mem _ hx)
  have hlo := m.2 b ⟨A,hA,ha,sub⟩
  have hhi := (mem_arcCC a p b).mp (hs hb)
  have he : b = p := cw_injective_right a (by omega)
  simpa [he] using hb

theorem saturated_positive_support {n r : Nat} (hr : 2 ≤ r) (hnr : r ≤ n)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) (q : Fin n) :
    ∃ A ∈ H, q ∈ A := by
  classical
  by_contra ht
  have hU : r ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hnr
  obtain ⟨U,_,cU⟩ := Finset.exists_subset_card_eq hU
  have Hnon : H.Nonempty := by
    by_cases h : U ∈ H
    · exact ⟨U,h⟩
    · obtain ⟨B,hB,_⟩ := sat.2.2 U cU h
      exact ⟨B,hB⟩
  let Active := Finset.univ.filter fun x : Fin n => ∃ A ∈ H, x ∈ A
  have active : ∀ x, x ∈ Active ↔ ∃ A ∈ H, x ∈ A := by intro x; simp [Active]
  have activeNon : Active.Nonempty := by
    obtain ⟨A,hA⟩ := Hnon
    have hc := sat.1 A hA
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact ⟨x,(active x).mpr ⟨A,hA,hx⟩⟩
  let V := Active.image (cw q)
  have hV : V.Nonempty := activeNon.image _
  obtain ⟨a,ha,hav⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
  have haAct : ∃ A ∈ H, a ∈ A := (active a).mp ha
  have pos : ∀ x, (∃ A ∈ H, x ∈ A) → cw q a ≤ cw q x := by
    intro x hx
    rw [hav]
    exact Finset.min'_le V _ (Finset.mem_image_of_mem _ ((active x).mpr hx))
  have haq : a ≠ q := fun he => ht (he ▸ haAct)
  obtain ⟨p,hp⟩ := minimalRight_exists haAct
  obtain ⟨A,hA,hAa,hAs⟩ := hp.1
  have hAp := rightEndpoint_mem hp hA hAa hAs
  have hap : a ≠ p := by
    intro he
    subst p
    have h := Finset.card_le_card hAs
    rw [sat.1 A hA,arcCC_card,(cw_eq_zero a a).mpr rfl] at h
    omega
  have hpq : p ≠ q := fun he => ht ⟨A,hA,he ▸ hAp⟩
  have haqp : cw q a < cw q p := by
    have hne : cw q a ≠ cw q p := fun h => hap (cw_injective_right q h)
    have h := pos p ⟨A,hA,hAp⟩
    omega
  let T := insert q (A.erase a)
  have hTq : q ∈ T := Finset.mem_insert_self _ _
  have hTp : p ∈ T := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hap.symm,hAp⟩)
  have cT : T.card = r := by
    have hqA : q ∉ A.erase a := fun h => ht ⟨A,hA,(Finset.mem_erase.mp h).2⟩
    unfold T
    rw [Finset.card_insert_of_notMem hqA,Finset.card_erase_of_mem hAa,sat.1 A hA]
    omega
  have hT : T ∉ H := fun h => ht ⟨T,h,hTq⟩
  obtain ⟨B,hB,sep⟩ := sat.2.2 T cT hT
  have hBa : a ∈ B := by
    by_contra hba
    have hdis : Disjoint B (arcCC q a) := Finset.disjoint_left.mpr (by
      intro x hx h'
      have hl := pos x ⟨B,hB,hx⟩
      have hh := (mem_arcCC q a x).mp h'
      have he : x = a := cw_injective_right q (by omega)
      exact hba (he ▸ hx))
    have hsep := separated_insert_along_empty sep (by rwa [sat.1 B hB]) hTq hdis
    have hsub : A ⊆ insert a T := by
      intro x hx
      by_cases he : x = a
      · subst x
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hx⟩))
    exact sat.2.1 A hA B hB (separated_mono_left hsep hsub)
  have hBsub : B ⊆ arcOO q p := by
    rcases arcOO_split_of_separated sep hTq hTp hpq.symm with hsmall | hlarge
    · exact hsmall
    · have h := (mem_arcOO_flip q p a hpq.symm).mp (hlarge hBa)
      exact False.elim (h ((mem_arcCC q p a).mpr haqp.le))
  have nearer : ∀ x ∈ B, cw a x < cw a p := by
    intro x hx
    have ho := (mem_arcOO q p x).mp (hBsub hx)
    have hx' := pos x ⟨B,hB,hx⟩
    have h₁ := cw_add_of_inside q a x hx'
    have h₂ := cw_add_of_inside q a p haqp.le
    omega
  let W := B.image (cw a)
  have hW : W.Nonempty := (show B.Nonempty from ⟨a,hBa⟩).image _
  obtain ⟨b,hb,hbv⟩ := Finset.mem_image.mp (Finset.max'_mem W hW)
  have subB : B ⊆ arcCC a b := by
    intro x hx
    rw [mem_arcCC,hbv]
    exact Finset.le_max' W _ (Finset.mem_image_of_mem _ hx)
  have hh := hp.2 b ⟨B,hB,hBa,subB⟩
  have hh' := nearer b hb
  omega

theorem forced_minimalEndpoints {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a p q b : Fin n}
    (mr : MinimalRight H a p) (ml : MinimalLeft H a q)
    (lo : cw a p ≤ cw a b) (hi : cw a b ≤ cw a q)
    {A : Finset (Fin n)} (hA : A.card = r) (ha : a ∈ A) (hb : b ∈ A) : A ∈ H := by
  obtain ⟨P,hP,_,hPs⟩ := mr.1
  obtain ⟨Q,hQ,_,hQs⟩ := ml.1
  have blo := (minimalRight_bounds hnr hr sat mr).1
  have bhi := (minimalLeft_bounds hnr hr sat ml).1
  have hp : a ≠ p := fun he => by
    have hh := (cw_eq_zero a p).mpr he
    omega
  have hq : a ≠ q := fun he => by
    have hh := (cw_eq_zero a q).mpr he
    omega
  exact endpoint_pair_forced sat hp hq ⟨P,hP,hPs⟩ ⟨Q,hQ,hQs⟩ lo hi hA ha hb

theorem endpoint_successor_shift {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a p q t : Fin n}
    (mr : MinimalRight H a p) (ml : MinimalLeft H a q)
    (mt : MinimalRight H (nextVertex (by omega : 0 < n) a) t) :
    t = q := by
  let v := nextVertex (by omega : 0 < n) a
  let w := nextVertex (by omega : 0 < n) q
  have hva : cw a v = 1 := cw_next_one (by omega : 1 < n) a
  have hwq : cw q w = 1 := cw_next_one (by omega : 1 < n) q
  have bq := minimalLeft_bounds hnr hr sat ml
  have qBand := endpoint_order hnr hr sat mr ml
  obtain ⟨haq,c₁,c₂⟩ := band_arcs_large qBand (by omega) (minimalRight_bounds hnr hr sat mr).1
    bq.2 hr (by omega : r ≤ n)
  obtain ⟨A,hAs,cA,hAa,hAq⟩ := rset_in_arc_endpoints haq hr c₁
  obtain ⟨B,hBs,cB,hBq,hBa⟩ := rset_in_arc_endpoints haq.symm hr c₂
  have hA := forced_minimalEndpoints hnr hr sat mr ml qBand (by omega) cA hAa hAq
  have hB := forced_minimalEndpoints hnr hr sat mr ml qBand (by omega) cB hBa hBq
  have noLeft : ∀ X ∈ H, ¬ X ⊆ arcOO q a := by
    intro X hX hs
    exact sat.2.1 A hA X hX (Or.inl ⟨a,q,haq,hAs,hs⟩)
  have noRight : ∀ X ∈ H, ¬ X ⊆ arcOO a q := by
    intro X hX hs
    exact sat.2.1 B hB X hX (Or.inl ⟨q,a,haq.symm,hBs,hs⟩)
  have vq : cw v q = cw a q-1 := by
    have := cw_add_of_inside a v q (by omega)
    omega
  have lo : cw v q ≤ cw v t := by
    by_contra ht
    obtain ⟨X,hX,hXv,hXs⟩ := mt.1
    apply noRight X hX
    intro x hx
    have hx' := (mem_arcCC v t x).mp (hXs hx)
    by_cases hlt : cw a x < cw a v
    · have h := cw_add_of_after a v x hlt
      have hh := cw_lt a q
      omega
    · have h := cw_add_of_inside a v x (by omega)
      exact (mem_arcOO a q x).mpr ⟨by omega,by omega⟩
  let s := zvertex (by omega : 0 < n) ((a.val : Int)+((r : Int)-1))
  have hs : cw a s = r-1 := by
    have hh := zvertex_clockwise_coord (by omega : 0 < n) (a.val : Int)
      ((a.val : Int)+((r : Int)-1)) (by omega) (by omega)
    rw [zvertex_of_val] at hh
    change (a.val : Int) + cw a s = (a.val : Int) + ((r : Int)-1) at hh
    omega
  have hvs : cw v s = r-2 := by
    have := cw_add_of_inside a v s (by omega)
    omega
  let T := insert q (arcCC v s)
  have hqn : q ∉ arcCC v s := by
    intro h
    have := (mem_arcCC v s q).mp h
    omega
  have cT : T.card = r := by
    unfold T
    rw [Finset.card_insert_of_notMem hqn,arcCC_card,hvs]
    omega
  have hTq : q ∈ T := Finset.mem_insert_self _ _
  have hTv : v ∈ T := Finset.mem_insert_of_mem
    ((mem_arcCC v s v).mpr (by rw [(cw_eq_zero v v).mpr rfl]; omega))
  have hvq : v ≠ q := by
    intro he
    rw [he] at hva
    omega
  have hT : T ∈ H := by
    by_contra ht
    obtain ⟨X,hX,hsep⟩ := sat.2.2 T cT ht
    rcases arcOO_split_of_separated hsep hTv hTq hvq with hleft | hright
    · apply noRight X hX
      intro x hx
      have hh := (mem_arcOO v q x).mp (hleft hx)
      by_cases hlt : cw a x < cw a v
      · have h := cw_add_of_after a v x hlt
        have hq := cw_lt a q
        omega
      · have h := cw_add_of_inside a v x (by omega)
        exact (mem_arcOO a q x).mpr ⟨by omega,by omega⟩
    · have hqv : cw q v = cw q a + 1 := by
        have hsum := cw_reverse a q haq
        change cw q (nextVertex (by omega : 0 < n) a) = cw q a+1
        rw [cw_next,ite_eq_left (by omega : cw q a+1 < n)]
      have hs' : X ⊆ arcOC q a := by
        intro x hx
        have hh := (mem_arcOO q v x).mp (hright hx)
        exact (mem_arcOC q a x).mpr ⟨hh.1,by omega⟩
      have hXa : a ∈ X := by
        by_contra hh
        apply noLeft X hX
        intro x hx
        have hx' := (mem_arcOC q a x).mp (hs' hx)
        have hne : cw q x ≠ cw q a := fun he => hh ((cw_injective_right q he) ▸ hx)
        exact (mem_arcOO q a x).mpr ⟨hx'.1,by omega⟩
      have hshort : cw w a < cw q a := by
        have := cw_add_of_inside q w a (by
          have h := cw_reverse a q haq
          omega)
        omega
      have subShort : X ⊆ arcCC w a := by
        intro x hx
        have hx' := (mem_arcOC q a x).mp (hs' hx)
        apply (mem_arcCC_noWrap (p := q) (by omega : cw q w ≤ cw q a)).mpr
        omega
      have hh := ml.2 w ⟨X,hX,hXa,subShort⟩
      omega
  have hi : cw v t ≤ cw v q := by
    apply mt.2 q
    refine ⟨T,hT,hTv,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (mem_arcCC v _ _).mpr (by omega)
    · have hh := (mem_arcCC v s x).mp hx
      exact (mem_arcCC v q x).mpr (by omega)
  exact cw_injective_right v (by omega)

def prevVertex {n : Nat} (hn : 0 < n) (a : Fin n) : Fin n :=
  zvertex hn ((a.val : Int)-1)

theorem next_prev {n : Nat} (hn : 0 < n) (a : Fin n) :
    nextVertex hn (prevVertex hn a) = a := by
  rw [prevVertex, ← zvertex_next]
  have h : (a.val : Int)-1+1 = a.val := by omega
  rw [h,zvertex_of_val]

theorem cw_prev {n : Nat} (hn : 0 < n) (a : Fin n) :
    cw a (prevVertex hn a) = n-1 := by
  have hc := cw_next hn a (prevVertex hn a)
  rw [next_prev,(cw_eq_zero a a).mpr rfl] at hc
  have hb := cw_lt a (prevVertex hn a)
  split at hc <;> omega

theorem endpoints_inverse_strict {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) H) {a p q u v : Fin n}
    (mr : MinimalRight H a p) (ml : MinimalLeft H a q)
    (mr' : MinimalRight H p u) (ml' : MinimalLeft H p v)
    (strict : cw a p < cw a q) :
    v = a ∧ u ≠ v := by
  let d := prevVertex (by omega : 0 < n) a
  have hd : cw a d = n-1 := cw_prev _ _
  have hnex : nextVertex (by omega : 0 < n) d = a := next_prev _ _
  have hda : d ≠ a := by
    intro he
    rw [he,(cw_eq_zero a a).mpr rfl] at hd
    omega
  have bp := minimalRight_bounds hnr hr sat mr
  have bq := minimalLeft_bounds hnr hr sat ml
  have hap : a ≠ p := fun he => by
    have hh := (cw_eq_zero a p).mpr he
    omega
  have haq : a ≠ q := fun he => by
    have hh := (cw_eq_zero a q).mpr he
    omega
  have hpq : p ≠ q := fun he => by
    rw [he] at strict
    omega
  have pa := cw_reverse a p hap
  have qa := cw_reverse a q haq
  obtain ⟨P,hP,hPa,hPs⟩ := mr.1
  obtain ⟨Q,hQ,hQa,hQs⟩ := ml.1
  have hPp := rightEndpoint_mem mr hP hPa hPs
  have vLe : cw v p ≤ cw a p := ml'.2 a ⟨P,hP,hPp,hPs⟩
  have vGe : cw a p ≤ cw v p := by
    by_contra ht
    obtain ⟨X,hX,hXp,hXs⟩ := ml'.1
    have hv : cw a v ≤ cw a p := by
      by_contra hh
      have h := cw_add_of_after a v p (by omega)
      have := cw_lt a v
      omega
    have hvp := cw_add_of_inside a v p hv
    have Xsub : X ⊆ arcOO a q := by
      intro x hx
      have hx' := (mem_arcCC_noWrap hv).mp (hXs hx)
      exact (mem_arcOO a q x).mpr ⟨by omega,by omega⟩
    exact sat.2.1 Q hQ X hX (Or.inl ⟨q,a,haq.symm,hQs,Xsub⟩)
  have he : v = a := by
    have h : cw v p = cw a p := by omega
    apply cw_injective_right p
    have hvp : v ≠ p := by
      intro h'
      rw [h',(cw_eq_zero p p).mpr rfl] at h
      omega
    have := cw_reverse v p hvp
    omega
  have hpd : cw p d = n-1-cw a p := by
    have := cw_add_of_inside a p d (by omega)
    omega
  have hpdne : p ≠ d := by
    intro e
    rw [e] at bp
    omega
  have hcd : r ≤ (arcCC p d).card := by rw [arcCC_card,hpd]; omega
  obtain ⟨T,hTs,cT,hTp,hTd⟩ := rset_in_arc_endpoints hpdne hr hcd
  have hTa : a ∉ T := by
    intro ht
    have h := (mem_arcCC p d a).mp (hTs ht)
    omega
  let T' := insert a (T.erase d)
  have cT' : T'.card = r := by
    have hta : a ∉ T.erase d := fun h => hTa ((Finset.mem_erase.mp h).2)
    unfold T'
    rw [Finset.card_insert_of_notMem hta,Finset.card_erase_of_mem hTd,cT]
    omega
  have hT'a : a ∈ T' := Finset.mem_insert_self _ _
  have hT'p : p ∈ T' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpdne,hTp⟩)
  have hT' := forced_minimalEndpoints hnr hr sat mr ml (by omega : cw a p ≤ cw a p)
    strict.le cT' hT'a hT'p
  have hT : T ∈ H := by
    by_contra ht
    obtain ⟨X,hX,hsep⟩ := sat.2.2 T cT ht
    have hXa : a ∈ X := by
      by_contra hh
      have hdis : Disjoint X (arcCC d a) := Finset.disjoint_left.mpr (by
        intro z hz h'
        have hdc : cw d a = 1 := by
          have h := cw_reverse a d hda.symm
          omega
        have hza := (mem_arcCC d a z).mp h'
        by_cases he' : cw d z = 0
        · have hz' := (cw_eq_zero d z).mp he'
          exact separated_not_mem_both hsep hTd (hz'.symm ▸ hz)
        · have hz' : z = a := cw_injective_right d (by omega)
          exact hh (hz' ▸ hz))
      have sep' := separated_insert_along_empty hsep (by rwa [sat.1 X hX]) hTd hdis
      have sub : T' ⊆ insert a T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp hz).2
      exact sat.2.1 T' hT' X hX (separated_mono_left sep' sub)
    have hXsub₀ : X ⊆ arcOO d p := by
      rcases arcOO_split_of_separated hsep hTp hTd hpdne with hx | hx
      · have hh := (mem_arcOO p d a).mp (hx hXa)
        omega
      · exact hx
    have hdp : cw d p = cw a p+1 := by
      have h := cw_add_of_after a d p (by omega)
      omega
    have near : ∀ z ∈ X, cw a z < cw a p := by
      intro z hz
      have hpz := (mem_arcOO d p z).mp (hXsub₀ hz)
      by_cases hh : cw a d ≤ cw a z
      · have h := cw_add_of_inside a d z hh
        have := cw_lt a z
        omega
      · have h := cw_add_of_after a d z (by omega)
        omega
    let V := X.image (cw a)
    have hV : V.Nonempty := (show X.Nonempty from ⟨a,hXa⟩).image _
    obtain ⟨b,hb,hbv⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    have sub : X ⊆ arcCC a b := by
      intro x hx
      rw [mem_arcCC,hbv]
      exact Finset.le_max' V _ (Finset.mem_image_of_mem _ hx)
    have h₁ := mr.2 b ⟨X,hX,hXa,sub⟩
    have h₂ := near b hb
    omega
  have hUP := mr'.2 d ⟨T,hT,hTp,hTs⟩
  refine ⟨he,?_⟩
  intro e
  rw [he] at e
  rw [e] at hUP
  omega

def coreVertex {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (i : Int) : Fin n :=
  e (zvertex hm i)

def coreWindow {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (j i : Int) : Finset (Fin n) :=
  arcCC (coreVertex hm e i) (coreVertex hm e (i+j))

def HitsWindows {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (j : Int)
    (A : Finset (Fin n)) : Prop :=
  ∀ i : Int, ¬ Disjoint A (coreWindow hm e j i)

noncomputable def windowFamily {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (j : Int)
    (r : Nat) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun A => A.card = r ∧ HitsWindows hm e j A

@[simp] theorem windowFamily_mem {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (j : Int)
    (r : Nat) (A : Finset (Fin n)) :
    A ∈ windowFamily hm e j r ↔ A.card = r ∧ HitsWindows hm e j A := by
  classical
  simp [windowFamily]

theorem cut_of_lift {n m : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m ↪o Fin n) (x : Int) :
    ∃ i : Int, liftOrderedCore hm e (i-1) < x ∧ x ≤ liftOrderedCore hm e i := by
  let L := liftOrderedCore hm e
  change ∃ i : Int, L (i-1) < x ∧ x ≤ L i
  have mono : ∀ a b, a < b → L a < L b := liftOrderedCore_mono hm hn e e.strictMono
  have he : ∀ k : Int, L (k*(m : Int)) = ((e (zvertex hm 0)).val : Int) + k*(n : Int) := by
    intro k
    unfold L liftOrderedCore
    have hz : zvertex hm (k*(m : Int)) = zvertex hm 0 := by
      apply Fin.ext
      change ((k*(m : Int)) % (m : Int)).toNat = ((0 : Int) % (m : Int)).toNat
      rw [Int.mul_emod_left, Int.zero_emod]
    have hed : k*(m : Int)/(m : Int) = k := by
      rw [Int.mul_comm,Int.mul_ediv_cancel_left k (by omega)]
    rw [hz,hed]
  let k := max x (-x)+2
  have hkl : x ≤ max x (-x) := le_max_left _ _
  have hkr : -x ≤ max x (-x) := le_max_right _ _
  have hk : 1 ≤ k := by unfold k; omega
  have hmk1 : k*(n : Int) ≥ k := by
    have hz := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ (n : Int)-1)
    rw [Int.mul_sub,Int.mul_one] at hz
    omega
  have hlarge : x ≤ L (k*(m : Int)) := by
    rw [he]
    unfold k at hmk1 ⊢
    omega
  have hsmall : L ((-k)*(m : Int)) < x := by
    rw [he, Int.neg_mul]
    -- choose farther behind to cover the offset within an ambient period
    by_cases h : x ≥ 0
    · have hq : (n : Int) ≤ k*(n : Int) := by
        have h := Int.mul_le_mul_of_nonneg_right hk (by omega : 0 ≤ (n : Int))
        simpa using h
      have hbase := (e (zvertex hm 0)).isLt
      omega
    · have hk2 : k-1 ≥ -x := by unfold k; omega
      have hq : (k-1)*(n : Int) ≥ k-1 := by
        have h := Int.mul_nonneg (by omega : 0 ≤ k-1) (by omega : 0 ≤ (n : Int)-1)
        rw [Int.mul_sub,Int.mul_one] at h
        omega
      rw [Int.sub_mul,Int.one_mul] at hq
      have hbase := (e (zvertex hm 0)).isLt
      omega
  obtain ⟨i,hi,hmin⟩ := Int.exists_least_of_bdd (P := fun i => x ≤ L i)
    ⟨(-k)*(m : Int), fun z hz => by
      by_contra ht
      have hh := mono z ((-k)*(m : Int)) (by omega)
      omega⟩ ⟨_,hlarge⟩
  refine ⟨i,?_ ,hi⟩
  by_contra ht
  have := hmin (i-1) (by omega)
  omega

theorem coreWindow_contains {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (e : Fin m ↪o Fin n) {i j k : Int} (hj : j < (m : Int)) (lo : i ≤ k) (hi : k ≤ i+j) :
    coreVertex hm e k ∈ coreWindow hm e j i := by
  let E := liftOrderedCore hm e
  have mono : ∀ a b, a < b → E a < E b := liftOrderedCore_mono hm hn e e.strictMono
  have mle : ∀ a b, a ≤ b → E a ≤ E b := fun a b h => by
    by_cases he : a = b
    · simp [he]
    · have hh := mono a b (by omega)
      omega
  have hT : E (i+m) = E i+n := liftOrderedCore_period hm e i
  have hr := mono (i+j) (i+(m : Int)) (by omega)
  have hc := zvertex_clockwise_coord hn (E i) (E k) (mle i k lo)
    (by have := mle k (i+j) hi; omega)
  have hb := zvertex_clockwise_coord hn (E i) (E (i+j)) (mle i (i+j) (by omega)) (by omega)
  have hcoord : ∀ z, zvertex hn (E z) = coreVertex hm e z := liftOrderedCore_mod hm hn e
  rw [hcoord,hcoord] at hc
  rw [hcoord,hcoord] at hb
  rw [coreWindow,mem_arcCC]
  have := mle k (i+j) hi
  omega

theorem window_family_free {m n : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m ↪o Fin n)
    (j : Int) (hj : 0 < j) (hmj : (m : Int) = 2*j+1) {A B : Finset (Fin n)}
    (hA : HitsWindows hm e j A) (hB : HitsWindows hm e j B) : ¬ Separated A B := by
  let L := liftOrderedCore hm e
  have mono : ∀ a b, a < b → L a < L b := liftOrderedCore_mono hm hn e e.strictMono
  have mle : ∀ a b, a ≤ b → L a ≤ L b := fun a b h => by
    by_cases he : a = b
    · simp [he]
    · have hh := mono a b (by omega)
      omega
  have hmod : ∀ z, zvertex hn (L z) = coreVertex hm e z := liftOrderedCore_mod hm hn e
  have dir : ∀ A B, HitsWindows hm e j A → HitsWindows hm e j B → ¬ DirSeparated A B := by
    intro A B AHit BHit hsep
    obtain ⟨p,q,hpq,hAs,hBs⟩ := hsep
    let x := (p.val : Int)
    obtain ⟨i,hi₀,hi₁⟩ := cut_of_lift hm hn e x
    change L (i-1) < x at hi₀
    change x ≤ L i at hi₁
    have hend : L (i+2*j) < x+n := by
      have hh : i+2*j = i-1+(m : Int) := by omega
      rw [hh]
      have hp : L (i-1+(m : Int)) = L (i-1)+n := liftOrderedCore_period hm e (i-1)
      omega
    let y := x + cw p q
    have hctr : ∀ z, i ≤ z → z ≤ i+2*j → x + cw p (coreVertex hm e z) = L z := by
      intro z hlo hhi
      have hl := mle i z hlo
      have hh := mle z (i+2*j) hhi
      have h := zvertex_clockwise_coord hn x (L z) (by omega) (by omega)
      rw [hmod] at h
      unfold x at h ⊢
      rw [zvertex_of_val] at h
      exact h
    by_cases hc : L (i+j) ≤ y
    · apply BHit i
      apply Finset.disjoint_left.mpr
      intro z hzB hzW
      have hu := hctr i (by omega) (by omega)
      have hv := hctr (i+j) (by omega) (by omega)
      have hang : cw p (coreVertex hm e i) ≤ cw p (coreVertex hm e (i+j)) := by
        have := mle i (i+j) (by omega)
        omega
      have hh := (mem_arcCC_noWrap hang).mp hzW
      have hz := (mem_arcOO_flip p q z hpq).mp (hBs hzB)
      have hy : cw p (coreVertex hm e (i+j)) ≤ cw p q := by unfold y at hc; omega
      exact hz ((mem_arcCC p q z).mpr (by omega))
    · apply AHit (i+j)
      apply Finset.disjoint_left.mpr
      intro z hzA hzW
      have hu := hctr (i+j) (by omega) (by omega)
      have hv := hctr (i+2*j) (by omega) (by omega)
      have hs : i+j+j = i+2*j := by omega
      rw [coreWindow,hs] at hzW
      have hang : cw p (coreVertex hm e (i+j)) ≤ cw p (coreVertex hm e (i+2*j)) := by
        have := mle (i+j) (i+2*j) (by omega)
        omega
      have hh := (mem_arcCC_noWrap hang).mp hzW
      have hz := (mem_arcCC p q z).mp (hAs hzA)
      have hy : cw p q < cw p (coreVertex hm e (i+j)) := by unfold y at hc; omega
      omega
  rintro (ha | hb)
  · exact dir A B hA hB ha
  · exact dir B A hB hA hb

theorem coreVertex_modEq {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) {i j : Int}
    (h : i % (m : Int) = j % (m : Int)) :
    coreVertex hm e i = coreVertex hm e j := by
  unfold coreVertex
  congr 1
  apply Fin.ext
  change (i % (m : Int)).toNat = (j % (m : Int)).toNat
  rw [h]

theorem coreWindow_hits_pair {m n : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m ↪o Fin n)
    {j : Int} (hj : 0 < j) (hmj : (m : Int) = 2*j+1) (i t : Int) :
    coreVertex hm e i ∈ coreWindow hm e j t ∨ coreVertex hm e (i+j) ∈ coreWindow hm e j t := by
  let k := i + (t-i) % (m : Int)
  have hlo : i ≤ k := by unfold k; have := Int.emod_nonneg (t-i) (by omega : (m : Int) ≠ 0); omega
  have hhi : k < i+m := by unfold k; have := Int.emod_lt_of_pos (t-i) (by omega : 0 < (m : Int)); omega
  have hmod : k % (m : Int) = t % (m : Int) := by
    have he : i+(t-i) = t := by omega
    calc
      k % (m : Int) = (i+(t-i)) % (m : Int) := by
        unfold k
        rw [Int.add_emod i ((t-i) % (m : Int)), Int.emod_emod, ← Int.add_emod]
      _ = t % (m : Int) := by rw [he]
  have hwin : coreWindow hm e j k = coreWindow hm e j t := by
    unfold coreWindow
    rw [coreVertex_modEq hm e hmod]
    congr 1
    apply coreVertex_modEq hm e
    rw [Int.add_emod k,Int.add_emod t,hmod]
  rw [← hwin]
  by_cases hk : k = i
  · left
    rw [hk]
    exact coreWindow_contains hm hn e (by omega) (by omega) (by omega)
  · by_cases kh : k ≤ i+j
    · right
      exact coreWindow_contains hm hn e (by omega) (by omega) (by omega)
    · left
      have h : coreVertex hm e (i+(m : Int)) ∈ coreWindow hm e j k :=
        coreWindow_contains hm hn e (by omega) (by omega) (by omega)
      have he : coreVertex hm e (i+(m : Int)) = coreVertex hm e i := by
        unfold coreVertex
        rw [zvertex_period]
      simpa only [he] using h

theorem window_family_saturated {m n r : Nat} (hm : 0 < m) (hn : 0 < n) (e : Fin m ↪o Fin n)
    (j : Int) (hr : 2 ≤ r) (hj : 0 < j) (hmj : (m : Int) = 2*j+1)
    (wide : ∀ i, r ≤ (coreWindow hm e j i).card) :
    Saturated (r := r) (windowFamily hm e j r) := by
  refine ⟨?_,?_,?_⟩
  · intro A hA
    exact ((windowFamily_mem _ _ _ _ _).mp hA).1
  · intro A hA B hB
    exact window_family_free hm hn e j hj hmj
      ((windowFamily_mem _ _ _ _ _).mp hA).2 ((windowFamily_mem _ _ _ _ _).mp hB).2
  · intro A cA hA
    have hh : ¬ HitsWindows hm e j A := fun h => hA ((windowFamily_mem _ _ _ _ _).mpr ⟨cA,h⟩)
    have hm' : ∃ i, Disjoint A (coreWindow hm e j i) := by
      classical
      unfold HitsWindows at hh
      simpa only [not_forall,not_not] using hh
    obtain ⟨i,hdis⟩ := hm'
    let p := coreVertex hm e i
    let q := coreVertex hm e (i+j)
    have hpq : p ≠ q := by
      intro he
      have hz := wide i
      change r ≤ (arcCC p q).card at hz
      rw [he,arcCC_card,(cw_eq_zero q q).mpr rfl] at hz
      omega
    obtain ⟨B,hBs,cB,hBp,hBq⟩ := rset_in_arc_endpoints hpq hr (wide i)
    have hB : B ∈ windowFamily hm e j r := by
      apply (windowFamily_mem _ _ _ _ _).mpr
      refine ⟨cB,?_⟩
      intro t ht
      rcases coreWindow_hits_pair hm hn e hj hmj i t with hp | hq
      · exact Finset.disjoint_left.mp ht hBp hp
      · exact Finset.disjoint_left.mp ht hBq hq
    refine ⟨B,hB,Or.inr ⟨p,q,hpq,hBs,?_⟩⟩
    intro x hx
    apply (mem_arcOO_flip p q x hpq).mpr
    exact fun h => Finset.disjoint_left.mp hdis hx h

/-- O'Neill–Spiro's classification of saturated families for two geometrically
separated edges, Theorem 3.2, with the core in ambient cyclic order.
This theorem does not assume the optimization or its counting formula. -/
theorem saturated_iff_odd_windows {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    (H : Finset (Finset (Fin n))) :
    Saturated (r := r) H ↔
      ∃ (m : Nat) (hm : 0 < m) (e : Fin m ↪o Fin n) (j : Int),
        0 < j ∧ (m : Int) = 2*j+1 ∧ (∀ i, r ≤ (coreWindow hm e j i).card) ∧
        H = windowFamily hm e j r := by
  have hn : 0 < n := by omega
  constructor
  · intro sat
    have supp := saturated_positive_support hr (by omega : r ≤ n) sat
    let ρ (a : Fin n) := Classical.choose (minimalRight_exists (supp a))
    let lam (a : Fin n) := Classical.choose (minimalLeft_exists (supp a))
    have mr : ∀ a, MinimalRight H a (ρ a) := fun a => Classical.choose_spec (minimalRight_exists (supp a))
    have ml : ∀ a, MinimalLeft H a (lam a) := fun a => Classical.choose_spec (minimalLeft_exists (supp a))
    have rb : ∀ a, r-1 ≤ cw a (ρ a) ∧ cw a (ρ a) ≤ n-r := fun a => minimalRight_bounds hnr hr sat (mr a)
    have lb : ∀ a, r ≤ cw a (lam a) ∧ cw a (lam a) ≤ n-r+1 := fun a => minimalLeft_bounds hnr hr sat (ml a)
    have rloop : ∀ a, ρ a ≠ a := by
      intro a he
      have hh := rb a
      rw [he,(cw_eq_zero a a).mpr rfl] at hh
      omega
    have lloop : ∀ a, lam a ≠ a := by
      intro a he
      have hh := lb a
      rw [he,(cw_eq_zero a a).mpr rfl] at hh
      omega
    have shift : ∀ a, ρ (nextVertex hn a) = lam a := fun a =>
      endpoint_successor_shift hnr hr sat (mr a) (ml a) (mr (nextVertex hn a))
    have order : ∀ a, cw a (ρ a) ≤ cw a (lam a) := fun a => endpoint_order hnr hr sat (mr a) (ml a)
    have inv : ∀ a, ρ a ≠ lam a → lam (ρ a) = a ∧ ρ (ρ a) ≠ lam (ρ a) := by
      intro a h
      have hne : cw a (ρ a) ≠ cw a (lam a) := fun he => h (cw_injective_right a he)
      have hle := order a
      exact endpoints_inverse_strict hnr hr sat (mr a) (ml a) (mr (ρ a)) (ml (ρ a)) (by omega)
    have forced : ∀ a b, cw a (ρ a) ≤ cw a b → cw a b ≤ cw a (lam a) →
        ∀ V, V.card = r → a ∈ V → b ∈ V → V ∈ H :=
      fun a b ha hb V cV hVa hVb => forced_minimalEndpoints hnr hr sat (mr a) (ml a) ha hb cV hVa hVb
    have overlap := endpoint_overlap sat hr (by omega : r ≤ n) ρ lam
      (fun a => (rb a).1) (fun a => (lb a).2) forced
    obtain ⟨m,hm,e,j,hj,hmj,_,rArc,_⟩ :=
      all_strict_vertices_odd hn ρ lam rloop lloop shift order inv overlap
    have rVertex : ∀ i, ρ (coreVertex hm e i) = coreVertex hm e (i+j) := by
      intro i
      unfold coreVertex
      rw [rArc,zvertex_val_cast]
      congr 1
      apply Fin.ext
      change ((i % (m : Int)+j) % (m : Int)).toNat = ((i+j) % (m : Int)).toNat
      rw [Int.add_emod (i % (m : Int)), Int.emod_emod, ← Int.add_emod]
    have wide : ∀ i, r ≤ (coreWindow hm e j i).card := by
      intro i
      have h := (rb (coreVertex hm e i)).1
      rw [rVertex] at h
      rw [coreWindow,arcCC_card]
      omega
    have satW := window_family_saturated hm hn e j hr hj hmj wide
    have incl : H ⊆ windowFamily hm e j r := by
      intro A hA
      refine (windowFamily_mem _ _ _ _ _).mpr ⟨sat.1 A hA,?_⟩
      intro i hd
      let a := coreVertex hm e i
      have hpq : a ≠ ρ a := (rloop a).symm
      obtain ⟨B,hB,_,hBs⟩ := (mr a).1
      have hBs' : B ⊆ arcCC a (ρ a) := hBs
      have hd' : Disjoint A (arcCC a (ρ a)) := by
        change Disjoint A (arcCC (coreVertex hm e i) (ρ (coreVertex hm e i)))
        rwa [rVertex]
      refine sat.2.1 B hB A hA (Or.inl ⟨a,ρ a,hpq,hBs',?_⟩)
      intro x hx
      exact (mem_arcOO_flip a (ρ a) x hpq).mpr
        (fun hh => Finset.disjoint_left.mp hd' hx hh)
    refine ⟨m,hm,e,j,hj,hmj,wide,Finset.Subset.antisymm incl ?_⟩
    intro A hA
    by_contra ht
    obtain ⟨B,hB,sep⟩ := sat.2.2 A (satW.1 A hA) ht
    exact satW.2.1 A hA B (incl hB) sep
  · rintro ⟨m,hm,e,j,hj,hmj,wide,rfl⟩
    exact window_family_saturated hm hn e j hr hj hmj wide

end ConvexMatching

