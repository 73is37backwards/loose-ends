module

public import problems.mandal_mohan_fibonacci_means.lean.EvenStride
public import problems.mandal_mohan_fibonacci_means.lean.ExtraLift

@[expose] public section
open EvenStrideLift EvenStride
namespace ExtraFib
theorem linearFib : LinearFib F := by
  refine ⟨rfl,rfl,?_⟩
  intro u t
  rw [(shift u t).1]
  grind

theorem period20 : Period F 5 20 := by
  intro u
  rw [(shift u 20).1]
  have h20 : F 20 = 6765 := by decide
  have h21 : F 21 = 10946 := by decide
  rw [h20,h21]
  exact ⟨1353*F (u+1)+836*F u,by grind⟩
theorem reduction20 (u : Nat) : 5 ∣ F u - F (u%20) := by
  have h := period_mul period20 (u/20) (u%20)
  have he : u%20+u/20*20=u := by omega
  rwa [he] at h

theorem fifth (x : Int) : (5:Int) ∣ x^5-x := by
  have hx : (5:Int) ∣ x-x%5 := by omega
  have hh := powers_diff hx 5
  have hres : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  have hr : (5:Int) ∣ (x%5)^5-(x%5) := by
    rcases hres with h|h|h|h|h <;> rw [h] <;> decide
  have hd := Int.dvd_add hh hr
  have ht := Int.dvd_sub hd hx
  grind

theorem power_four (x : Int) (k : Nat) (hk : k>0) : (5:Int) ∣ x^(k+4)-x^k := by
  have h := fifth x
  have hd := Int.dvd_trans (Int.dvd_mul_right 5 (x^(k-1))) (Int.mul_dvd_mul h (Int.dvd_refl (x^(k-1))))
  have he : k+4=5+(k-1) := by omega
  have he' : k=1+(k-1) := by omega
  have ha : x^(k+4) = x^5*x^(k-1) := by rw [he,Int.pow_add]
  have hb : x^k = x*x^(k-1) := by
    conv => lhs; rw [he',Int.pow_add]; simp [Int.pow_succ]
  rw [ha,hb]
  grind

theorem base_finite (r d : Fin 20) (hd : d.val%4=0) :
    (5:Int) ∣ sumN (fun i => F ((r.val+d.val*(i+1))%20)) 5 ∧
    (5:Int) ∣ sumN (fun i => F ((r.val+d.val*(i+1))%20)^3) 5 := by
  revert hd
  -- finite check by explicit bounded universal decision
  have h : ∀ r d : Fin 20, d.val%4=0 →
      (5:Int) ∣ sumN (fun i => F ((r.val+d.val*(i+1))%20)) 5 ∧
      (5:Int) ∣ sumN (fun i => F ((r.val+d.val*(i+1))%20)^3) 5 := by
    decide +revert
  exact h r d
theorem base13 (r d : Nat) (hd : d%4=0) :
    (5:Int) ∣ sumN (fun i => F (r+d*(i+1))) 5 ∧
    (5:Int) ∣ sumN (fun i => F (r+d*(i+1))^3) 5 := by
  let r' : Fin 20 := ⟨r%20, by omega⟩
  let d' : Fin 20 := ⟨d%20, by omega⟩
  have hd' : d'.val%4=0 := by dsimp [d']; omega
  have hh := base_finite r' d' hd'
  have he (i : Nat) : (r+d*(i+1))%20 = (r'.val+d'.val*(i+1))%20 := by
    dsimp [r',d']
    calc
      (r+d*(i+1))%20 = (r%20+(d*(i+1))%20)%20 := Nat.add_mod _ _ _
      _ = (r%20+(d%20*(i+1))%20)%20 := by
        congr 1
        rw [show (d*(i+1))%20 = ((d%20)*((i+1)%20))%20 from Nat.mul_mod _ _ _]
        rw [show (d%20*(i+1))%20 = ((d%20)%20*((i+1)%20))%20 from Nat.mul_mod _ _ _]
        simp
      _ = (r%20+d%20*(i+1))%20 := by
        symm
        rw [Nat.add_mod]
        simp
  have hdiff (i : Nat) : (5:Int) ∣ F (r+d*(i+1))-F ((r'.val+d'.val*(i+1))%20) := by
    have h := reduction20 (r+d*(i+1))
    rwa [he i] at h
  constructor
  · have hs := sumN_dvd_diff hdiff 5
    have h := Int.dvd_add hs hh.1
    grind
  · have hs := sumN_dvd_diff (fun i => powers_diff (hdiff i) 3) 5
    have h := Int.dvd_add hs hh.2
    grind

theorem base_odd (r d k : Nat) (hd : d%4=0) (hk : k%2=1) :
    (5:Int) ∣ sumN (fun i => F (r+d*(i+1))^k) 5 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k<4
    · have h' : k=1 ∨ k=3 := by omega
      rcases h' with h'|h'
      · subst k
        simpa [Int.pow_succ] using (base13 r d hd).1
      · subst k
        exact (base13 r d hd).2
    · let j := k-4
      have hj : j%2=1 := by dsimp [j]; omega
      have hjpos : j>0 := by omega
      have hlt : j<k := by dsimp [j]; omega
      have hsum := ih j hlt hj
      have hh := sumN_dvd_diff (fun i => power_four (F (r+d*(i+1))) j hjpos) 5
      have ht := Int.dvd_add hh hsum
      have he : j+4=k := by dsimp [j]; omega
      rw [he] at ht
      grind

theorem odd_powers (r d k : Nat) (hd : d%4=0) (hk : k%2=1) (a : Nat) :
    (5:Int)^(a+1) ∣ sumN (fun i => F (r+d*(i+1))^k) (5^(a+1)) := by
  have hp := period_mul period20 (d/4)
  have he : d/4*20=d*5 := by omega
  rw [he] at hp
  exact ExtraLift.five_means linearFib hp r k (base_odd r d k hd hk) a
end ExtraFib
