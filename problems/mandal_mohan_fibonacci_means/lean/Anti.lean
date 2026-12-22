module

public import problems.mandal_mohan_fibonacci_means.lean.EvenStrideMain

@[expose] public section

open EvenStrideLift
namespace EvenStrideAnti

def AntiPeriod (f : Nat → Int) (M : Int) (t : Nat) : Prop :=
  ∀ u, M ∣ f (u+t) + f u

theorem antiCoeff {f : Nat → Int} {M : Int} {t : Nat} (hf : LinearFib f) (h : AntiPeriod f M t) :
    M ∣ f t ∧ M ∣ (f (t+1) - f t + 1) := by
  have h0 := h 0
  have h1 := h 1
  simp [hf.1] at h0
  have he : 1+t=t+1 := by omega
  rw [he,hf.2.1] at h1
  refine ⟨h0,?_⟩
  have hh := Int.dvd_sub h1 h0
  grind

theorem antiDouble {f : Nat → Int} {M : Int} {t : Nat} (hf : LinearFib f)
    (h : AntiPeriod f M t) (u : Nat) :
    M*M ∣ f (u+t+t)+f (u+t)+ (f (u+t)+f u) := by
  have hc := antiCoeff hf h
  have h0 := h u
  have h1 := h (u+1)
  have he : u+1+t = u+t+1 := by omega
  rw [he] at h1
  have ha := Int.mul_dvd_mul hc.1 h1
  have hb := Int.mul_dvd_mul hc.2 h0
  have hh := Int.dvd_add ha hb
  rw [hf.2.2 (u+t) t]
  have hform := hf.2.2 u t
  grind

theorem antiLift {f : Nat → Int} {t a : Nat} (hf : LinearFib f)
    (h : AntiPeriod f ((3:Int)^(a+1)) t) :
    AntiPeriod f ((3:Int)^(a+2)) (3*t) := by
  intro u
  let M := (3:Int)^(a+1)
  have h1 := antiDouble hf h u
  have h2 := antiDouble hf h (u+t)
  have hh := Int.dvd_sub h2 (Int.dvd_add h1 h1)
  have hh' : M*M ∣ f (u+3*t)+f u-3*(f (u+t)+f u) := by
    have he : u+3*t=u+t+t+t := by omega
    rw [he]
    grind
  have hdiv : 3*M ∣ M*M := by
    apply Int.mul_dvd_mul _ (Int.dvd_refl M)
    dsimp [M]
    rw [Int.pow_succ]
    exact Int.dvd_mul_left _ _
  have hs := Int.dvd_trans hdiv hh'
  have ht := Int.mul_dvd_mul (Int.dvd_refl 3) (h u)
  have hh := Int.dvd_add hs ht
  have he : (3:Int)^(a+2)=3*M := by
    dsimp [M]
    rw [Int.pow_succ]
    grind
  rw [he]
  grind

theorem antiEven {f : Nat → Int} {M : Int} {t : Nat} (h : AntiPeriod f M t) :
    Period f M (2*t) := by
  intro u
  have hh := Int.dvd_sub (h (u+t)) (h u)
  have he : u+2*t=u+t+t := by omega
  rw [he]
  grind

theorem antiOddMul {f : Nat → Int} {M : Int} {t : Nat} (h : AntiPeriod f M t) (j : Nat) :
    AntiPeriod f M ((2*j+1)*t) := by
  intro u
  have hh := period_mul (antiEven h) j (u+t)
  have hs := Int.dvd_add hh (h u)
  have he : u+(2*j+1)*t=(u+t)+j*(2*t) := by grind
  rw [he]
  grind

theorem baseAnti4 : AntiPeriod EvenStride.F 3 4 := by
  intro u
  rw [(EvenStride.shift u 4).1]
  have h4 : EvenStride.F 4 = 3 := by decide
  have h5 : EvenStride.F 5 = 5 := by decide
  rw [h4,h5]
  exact ⟨EvenStride.F u + EvenStride.F (u+1),by grind⟩

theorem allAnti4 (a : Nat) : AntiPeriod EvenStride.F ((3:Int)^(a+1)) (4*3^a) := by
  induction a with
  | zero => simpa [Int.pow_succ] using baseAnti4
  | succ a ih =>
    have hh := antiLift EvenStride.linearFib ih
    have he : 4*3^(a+1)=3*(4*3^a) := by rw [Nat.pow_succ]; grind
    rw [he]
    exact hh

theorem antiProgression {f : Nat → Int} {M : Int} {d N r k : Nat}
    (hk : k%2=0) (h : AntiPeriod f M (d*N)) :
    Period (fun i => f (r+d*(i+1))^k) M N := by
  intro u
  have he : r+d*(u+N+1) = r+d*(u+1)+d*N := by grind
  change M ∣ f (r+d*(u+N+1))^k - f (r+d*(u+1))^k
  rw [he]
  have hh := h (r+d*(u+1))
  have hs : M ∣ f (r+d*(u+1)+d*N) - -(f (r+d*(u+1))) := by grind
  have hp := powers_diff hs k
  rw [Int.neg_pow,hk] at hp
  simpa using hp

theorem evenPowers4 (d r k : Nat) (hd : d%8=4) (hk : k%2=0) (a : Nat) :
    (3:Int)^a ∣ sumN (fun i => EvenStride.F (r+d*(i+1))^k) (3^a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    let g := fun i => EvenStride.F (r+d*(i+1))^k
    have hd' : d=(2*(d/8)+1)*4 := by omega
    have hh := antiOddMul (allAnti4 a) (d/8)
    have he : d*3^a=(2*(d/8)+1)*(4*3^a) := by
      conv => lhs; rw [hd']
      grind
    have hp : Period g ((3:Int)^(a+1)) (3^a) :=
      antiProgression hk (by rw [he]; exact hh)
    have hs := sum_period_mul hp 3
    have he' : 3^(a+1) = 3*3^a := by rw [Nat.pow_succ]; grind
    rw [he']
    change (3:Int)^(a+1) ∣ sumN g (3*3^a)
    have hm : (3:Int)^(a+1) ∣ (3:Int)*sumN g (3^a) := by
      rw [Int.pow_succ]
      have ht := Int.mul_dvd_mul (Int.dvd_refl (3:Int)) ih
      grind
    have hh := Int.dvd_add hs hm
    grind

end EvenStrideAnti
