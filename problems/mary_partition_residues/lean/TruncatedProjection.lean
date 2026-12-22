module

public import problems.mary_partition_residues.lean.TruncatedStable
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Hom.End

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

theorem end_pow_iterate {A : Type*} (f : Function.End A) (N : ℕ) (x : A) :
    (f^N) x=f^[N] x := rfl

theorem actualState_zero_iterate {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t,B (t+1)=B t+B ((t+1)/m))
    (d n : ℕ) (h : (m:ZMod d)^n=0) (hn : 0<n) (t N : ℕ) :
    (step m d n 0 hn)^[N] (actualState m d n B t) =
       actualState m d n B (m^N*t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply',ih,← actualState_zero hm hstep d n h hn]
    rw [pow_succ']
    congr 1
    ring

/-- A common arbitrarily long idempotent iterate of the actual finite state and the
power-of-two polynomial state. Its length is a multiple of any prescribed positive L. -/
theorem exists_projection (m d n a L bound : ℕ) [NeZero m] [NeZero d]
    (hn : 0<n) (hL : 0<L) (h2 : (m:ZMod (2^a))^n=0) :
    ∃ N : ℕ, bound<N ∧ L∣N ∧
      (∀ s : State m d n,
        (step m d n 0 hn)^[N] ((step m d n 0 hn)^[N] s)=(step m d n 0 hn)^[N] s) ∧
      (∀ v, (zeroLin (ZMod (2^a)) m n h2 ^ N) ((zeroLin (ZMod (2^a)) m n h2 ^ N) v)
        =(zeroLin (ZMod (2^a)) m n h2 ^ N) v) := by
  let f : Function.End (State m d n) := step m d n 0 hn
  let g : Function.End (Fin n→ZMod (2^a)) := zeroT m n
  let z : Function.End (State m d n) × Function.End (Fin n→ZMod (2^a)) := (f^L,g^L)
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*d) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne d)⟩
  let : Finite (Function.End (State m d n)) := inferInstanceAs (Finite (State m d n→State m d n))
  let : Finite (Function.End (Fin n→ZMod (2^a))) := inferInstanceAs (Finite ((Fin n→ZMod (2^a))→(Fin n→ZMod (2^a))))
  obtain ⟨k,hk,hz⟩ := FiniteProjection.exists_large_idempotent_pow z bound
  let N := L*k
  have hN : bound<N := by
    have := Nat.mul_le_mul_right k (show 1≤L by omega)
    simp only [one_mul] at this
    dsimp [N]
    omega
  have hf : f^N*f^N=f^N := by
    have h := congrArg Prod.fst hz
    change (f^L)^k*(f^L)^k=(f^L)^k at h
    simpa [N,pow_mul] using h
  have hg : g^N*g^N=g^N := by
    have h := congrArg Prod.snd hz
    change (g^L)^k*(g^L)^k=(g^L)^k at h
    simpa [N,pow_mul] using h
  refine ⟨N,hN,dvd_mul_right L k,?_,?_⟩
  · intro s
    have h := congrFun hf s
    change (f^N) ((f^N) s)=(f^N) s at h
    exact h
  · intro v
    have h := congrFun hg v
    change (g^N) ((g^N) v)=(g^N) v at h
    rw [zeroLin_pow_apply,zeroLin_pow_apply]
    exact h

/-- A finite projection, iterated after any actual state, produces another actual state
which is fixed by that same projection. -/
theorem projected_actual {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t,B (t+1)=B t+B ((t+1)/m))
    (d n : ℕ) (h : (m:ZMod d)^n=0) (hn : 0<n) (t N : ℕ)
    (he : ∀ s : State m d n,
      (step m d n 0 hn)^[N] ((step m d n 0 hn)^[N] s)
        =(step m d n 0 hn)^[N] s) :
    (step m d n 0 hn)^[N] (actualState m d n B (m^N*t))
      = actualState m d n B (m^N*t) := by
  rw [← actualState_zero_iterate hm hstep d n h hn,he]

/-- The second coordinate of a zero iteration is exactly the polynomial iteration. -/
theorem zero_iterate_snd (m d n : ℕ) (hn : 0<n) (N : ℕ) (s : State m d n) :
    ((step m d n 0 hn)^[N] s).2=(zeroT m n)^[N] s.2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step_zero_second,ih]

/-- If a full state is fixed by the projection, its reduction to a power of two lies on
the actual stable polynomial line. -/
theorem state_reduction_fixed (m d n a N : ℕ) (hn : 0<n) (h2d : 2^a∣d)
    (h2 : (m:ZMod (2^a))^n=0) (s : State m d n)
    (hs : (step m d n 0 hn)^[N] s=s) :
    (zeroLin (ZMod (2^a)) m n h2 ^ N)
       (fun i=>ZMod.castHom h2d (ZMod (2^a)) (s.2 i))
      = (fun i=>ZMod.castHom h2d (ZMod (2^a)) (s.2 i)) := by
  have he := zero_iterate_snd m d n hn N s
  rw [hs] at he
  rw [zeroLin_pow_apply,← zeroT_iterate_map,← he]

end EvenAry.Truncated
