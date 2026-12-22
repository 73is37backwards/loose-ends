module

public import problems.mandal_mohan_fibonacci_means.lean.Lift

@[expose] public section
open EvenStrideLift
namespace ExtraLift
theorem pair_power {x y z M N : Int} (hx : M ∣ x-z) (hy : M ∣ y-z)
    (hxy : N ∣ x+y-2*z) (hN : N ∣ M*M) (k : Nat) :
    N ∣ x^k+y^k-2*z^k := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    have h1 := Int.dvd_trans (Int.dvd_mul_left z N) (Int.mul_dvd_mul (Int.dvd_refl z) ih)
    have h2 := Int.dvd_trans (Int.dvd_mul_left (z^k) N) (Int.mul_dvd_mul (Int.dvd_refl (z^k)) hxy)
    have h3 := Int.dvd_trans hN (Int.mul_dvd_mul hx (powers_diff hx k))
    have h4 := Int.dvd_trans hN (Int.mul_dvd_mul hy (powers_diff hy k))
    have h := Int.dvd_add (Int.dvd_add h1 h2) (Int.dvd_add h3 h4)
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ]
    grind

theorem fib_pair {f : Nat → Int} {M t : Nat} (hf : LinearFib f)
    (hp : Period f M t) (hM : (5:Int) ∣ M) (u j j' k : Nat) (hj : j+j'=5) :
    5*(M:Int) ∣ f (u+j*t)^k+f (u+j'*t)^k-2*f u^k := by
  have hx := period_mul hp j u
  have hy := period_mul hp j' u
  have hN := Int.mul_dvd_mul hM (Int.dvd_refl (M:Int))
  have hl := Int.dvd_trans hN (repeat_linear hf hp u j)
  have hl' := Int.dvd_trans hN (repeat_linear hf hp u j')
  have h5 := Int.mul_dvd_mul (Int.dvd_refl (5:Int)) (hp u)
  have hsum := Int.dvd_add (Int.dvd_add hl hl') h5
  apply pair_power hx hy _ hN k
  have hjz : (j:Int)+(j':Int)=5 := by omega
  grind

theorem block_pointwise {f : Nat → Int} {M t : Nat} (hf : LinearFib f)
    (hp : Period f M t) (hM : (5:Int) ∣ M) (u k : Nat) :
    5*(M:Int) ∣ f u^k+f (u+t)^k+f (u+2*t)^k+f (u+3*t)^k+f (u+4*t)^k-5*f u^k := by
  have h14 := fib_pair hf hp hM u 1 4 k (by decide)
  have h23 := fib_pair hf hp hM u 2 3 k (by decide)
  have hh := Int.dvd_add h14 h23
  simp at hh
  grind

theorem sumN_add (g h : Nat → Int) (n : Nat) :
    sumN (fun i => g i + h i) n = sumN g n + sumN h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN,ih]
    grind

theorem sumN_scale (c : Int) (g : Nat → Int) (n : Nat) :
    sumN (fun i => c*g i) n = c*sumN g n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN,ih]
    grind

theorem five_blocks (g : Nat → Int) (n : Nat) :
    sumN g (5*n) = sumN (fun i => g i+g (n+i)+g (2*n+i)+g (3*n+i)+g (4*n+i)) n := by
  have h5 : 5*n=4*n+n := by omega
  rw [h5,sumN_split]
  have h4 : 4*n=3*n+n := by omega
  rw [h4,sumN_split]
  have h3 : 3*n=2*n+n := by omega
  rw [h3,sumN_split]
  have h2 : 2*n=n+n := by omega
  rw [h2,sumN_split]
  simp only [sumN_add]
theorem five_blocks_lift {f : Nat → Int} {d n : Nat} (hf : LinearFib f)
    (hp : Period f n (d*n)) (hn : (5:Int) ∣ n) (r k : Nat) :
    5*(n:Int) ∣ sumN (fun i => f (r+d*(i+1))^k) (5*n) - 5*sumN (fun i => f (r+d*(i+1))^k) n := by
  let g := fun i => f (r+d*(i+1))^k
  rw [five_blocks]
  change 5*(n:Int) ∣ sumN (fun i => g i+g (n+i)+g (2*n+i)+g (3*n+i)+g (4*n+i)) n - 5*sumN g n
  rw [←sumN_scale]
  apply sumN_dvd_diff
  intro i
  have hh := block_pointwise hf hp hn (r+d*(i+1)) k
  dsimp [g]
  have h1 : r+d*(n+i+1) = r+d*(i+1)+d*n := by grind
  have h2 : r+d*(2*n+i+1) = r+d*(i+1)+2*(d*n) := by grind
  have h3 : r+d*(3*n+i+1) = r+d*(i+1)+3*(d*n) := by grind
  have h4 : r+d*(4*n+i+1) = r+d*(i+1)+4*(d*n) := by grind
  rw [h1,h2,h3,h4]
  exact hh

theorem five_means {f : Nat → Int} {d : Nat} (hf : LinearFib f)
    (hp : Period f 5 (d*5)) (r k : Nat)
    (hbase : (5:Int) ∣ sumN (fun i => f (r+d*(i+1))^k) 5) (a : Nat) :
    (5:Int)^(a+1) ∣ sumN (fun i => f (r+d*(i+1))^k) (5^(a+1)) := by
  induction a with
  | zero => simpa [Int.pow_succ] using hbase
  | succ a ih =>
    let n := 5^(a+1)
    have hnp : (n:Int) = (5:Int)^(a+1) := by simp [n,Int.natCast_pow]
    have h5 : (5:Int) ∣ n := by rw [hnp,Int.pow_succ]; exact Int.dvd_mul_left _ _
    have hper := all_periods hf hp a
    have he : d*5*5^a = d*n := by dsimp [n]; rw [Nat.pow_succ]; grind
    rw [he] at hper
    have hper' : Period f n (d*n) := by rw [hnp]; exact hper
    have h := five_blocks_lift hf hper' h5 r k
    have hmul := Int.mul_dvd_mul (Int.dvd_refl (5:Int)) ih
    rw [←hnp] at hmul
    have hsum := Int.dvd_add h hmul
    have he' : (5:Int)^(a+2)=5*(n:Int) := by rw [hnp,Int.pow_succ]; grind
    have he'' : 5^(a+2)=5*n := by dsimp [n]; rw [Nat.pow_succ]; grind
    rw [he',he'']
    grind
end ExtraLift
