module

public import Lean

@[expose] public section
namespace EvenStrideLift
def Period (f : Nat → Int) (M : Int) (t : Nat) : Prop :=
  ∀ u, M ∣ f (u+t) - f u

theorem period_mul {f : Nat → Int} {M : Int} {t : Nat} (h : Period f M t) (j : Nat) :
    Period f M (j*t) := by
  intro u
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := h (u+j*t)
    have he : u+(j+1)*t = (u+j*t)+t := by grind
    rw [he]
    have hd := Int.dvd_add hh ih
    grind

def LinearFib (f : Nat → Int) : Prop :=
    f 0 = 0 ∧ f 1 = 1 ∧ ∀ u t, f (u+t) = f t * f (u+1) + (f (t+1)-f t)*f u

theorem coeffs {f : Nat → Int} {M : Int} {t : Nat} (hf : LinearFib f) (h : Period f M t) :
    M ∣ f t ∧ M ∣ (f (t+1) - f t - 1) := by
  have h0 := h 0
  have h1 := h 1
  simp [hf.1] at h0
  have he : 1+t=t+1 := by omega
  rw [he,hf.2.1] at h1
  refine ⟨h0,?_⟩
  have hh := Int.dvd_sub h1 h0
  grind

theorem diff_stable {f : Nat → Int} {M : Int} {t : Nat} (hf : LinearFib f)
    (h : Period f M t) (u j : Nat) :
    M*M ∣ (f (u+j*t+t)-f (u+j*t)) - (f (u+t)-f u) := by
  have hc := coeffs hf h
  have h0 := period_mul h j u
  have h1 := period_mul h j (u+1)
  have he : u+1+j*t = u+j*t+1 := by omega
  rw [he] at h1
  have ha := Int.mul_dvd_mul hc.1 h1
  have hb := Int.mul_dvd_mul hc.2 h0
  have hh := Int.dvd_add ha hb
  rw [hf.2.2 (u+j*t) t, hf.2.2 u t]
  grind

theorem repeat_linear {f : Nat → Int} {M : Int} {t : Nat} (hf : LinearFib f)
    (h : Period f M t) (u j : Nat) :
    M*M ∣ f (u+j*t)-f u-(j:Int)*(f (u+t)-f u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := diff_stable hf h u j
    have hh := Int.dvd_add hs ih
    have he : u+(j+1)*t = u+j*t+t := by grind
    rw [he]
    grind

theorem period_lift {f : Nat → Int} {q : Nat} {t a : Nat} (hf : LinearFib f)
    (h : Period f ((q:Int)^(a+1)) t) :
    Period f ((q:Int)^(a+2)) (q*t) := by
  intro u
  let M := (q:Int)^(a+1)
  have hh := repeat_linear hf h u q
  have hdiv : (q:Int)*M ∣ M*M := by
    refine Int.mul_dvd_mul ?_ (Int.dvd_refl M)
    dsimp [M]
    rw [Int.pow_succ]
    exact Int.dvd_mul_left _ _
  have hh' := Int.dvd_trans hdiv hh
  have hs : (q:Int)*M ∣ (q:Int)*(f (u+t)-f u) := Int.mul_dvd_mul (Int.dvd_refl _) (h u)
  have ht := Int.dvd_add hh' hs
  have he : (q:Int)^(a+2)=(q:Int)*M := by
    dsimp [M]
    rw [Int.pow_succ]
    grind
  rw [he]
  grind

theorem all_periods {f : Nat → Int} {q d : Nat} (hf : LinearFib f) (h : Period f q d) (a : Nat) :
    Period f ((q:Int)^(a+1)) (d*q^a) := by
  induction a with
  | zero => simpa [Int.pow_succ] using h
  | succ a ih =>
    have hh := period_lift hf ih
    have he : d*q^(a+1) = q*(d*q^a) := by rw [Nat.pow_succ]; grind
    rw [he]
    exact hh

def sumN (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumN g n + g n

theorem sumN_split (g : Nat → Int) (a b : Nat) :
    sumN g (a+b) = sumN g a + sumN (fun i => g (a+i)) b := by
  induction b with
  | zero => simp [sumN]
  | succ b ih =>
    change sumN g (a+b) + g (a+b) = sumN g a + (sumN (fun i => g (a+i)) b + g (a+b))
    rw [ih]
    grind

theorem sumN_dvd_diff {g h : Nat → Int} {M : Int} (hd : ∀ i, M ∣ g i-h i) (n : Nat) :
    M ∣ sumN g n - sumN h n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    have hh := Int.dvd_add ih (hd n)
    simp only [sumN]
    grind

theorem sum_period_mul {g : Nat → Int} {M : Int} {t : Nat} (h : Period g M t) (q : Nat) :
    M ∣ sumN g (q*t) - (q:Int)*sumN g t := by
  induction q with
  | zero => simp [sumN]
  | succ q ih =>
    have he : (q+1)*t = q*t+t := by grind
    rw [he,sumN_split]
    have hd := sumN_dvd_diff (g:=fun i => g (q*t+i)) (h:=g) (M:=M) (fun i => by
      have hh := period_mul h q i
      have he : q*t+i=i+q*t := by omega
      rwa [he]) t
    have hh := Int.dvd_add ih hd
    grind

theorem powers_diff {x y M : Int} (h : M ∣ x-y) (k : Nat) : M ∣ x^k-y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Int.mul_dvd_mul (Int.dvd_refl x) ih
    have h2 := Int.mul_dvd_mul (Int.dvd_refl (y^k)) h
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := ih
    refine ⟨x*b + y^k*a,?_⟩
    rw [Int.pow_succ,Int.pow_succ]
    grind

theorem progression_period {f : Nat → Int} {M : Int} {d N r k : Nat}
    (h : Period f M (d*N)) :
    Period (fun i => f (r+d*(i+1))^k) M N := by
  intro u
  apply powers_diff _ k
  have he : r+d*(u+N+1) = r+d*(u+1)+d*N := by grind
  rw [he]
  exact h _

theorem all_means {f : Nat → Int} {q d : Nat} (hf : LinearFib f) (h : Period f q d)
    (r k a : Nat) :
    (q:Int)^a ∣ sumN (fun i => f (r+d*(i+1))^k) (q^a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    let g := fun i => f (r+d*(i+1))^k
    have hp : Period g ((q:Int)^(a+1)) (q^a) :=
      progression_period (all_periods hf h a)
    have hs := sum_period_mul hp q
    have he : q^(a+1) = q*q^a := by rw [Nat.pow_succ]; grind
    rw [he]
    change (q:Int)^(a+1) ∣ sumN g (q*q^a)
    have hm : (q:Int)^(a+1) ∣ (q:Int)*sumN g (q^a) := by
      rw [Int.pow_succ]
      have ht := Int.mul_dvd_mul (Int.dvd_refl (q:Int)) ih
      grind
    have hh := Int.dvd_add hs hm
    grind

end EvenStrideLift
