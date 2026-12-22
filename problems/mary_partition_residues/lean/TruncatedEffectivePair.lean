module

public import problems.mary_partition_residues.lean.TruncatedMixedPair

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

def iterHom {A : Type*} [AddZeroClass A] (f : A →+ A) : ℕ → A →+ A
  | 0 => AddMonoidHom.id A
  | N+1 => f.comp (iterHom f N)

theorem iterHom_apply {A : Type*} [AddZeroClass A] (f : A→+A) (N : ℕ) (s : A) :
    iterHom f N s=f^[N] s := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [iterHom,AddMonoidHom.comp_apply,ih,Function.iterate_succ_apply']

/-- The state transformation of a digit r followed by N zero digits. -/
def effectiveStateHom (m d n N r : ℕ) [NeZero d] (hn : 0<n) :
    State m d n →+ State m d n :=
  (iterHom (stepHom m d n 0 hn) N).comp (stepHom m d n r hn)

theorem effectiveStateHom_apply (m d n N r : ℕ) [NeZero d] (hn : 0<n) (s : State m d n) :
    effectiveStateHom m d n N r hn s=(step m d n 0 hn)^[N] (step m d n r hn s) := by
  unfold effectiveStateHom
  rw [AddMonoidHom.comp_apply,iterHom_apply]
  rfl

def effectivePairHom (m q e n N r : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) : MixedPair m q e →+ MixedPair m q e :=
  (readHom m q e n hn).comp
    ((effectiveStateHom m (q*e) n N r hn).comp (embedHom m q e n hcop H))

theorem effectivePairHom_apply (m q e n N r : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (s : MixedPair m q e) :
    effectivePairHom m q e n N r hcop H hn s =
      read m q e n hn ((step m (q*e) n 0 hn)^[N]
        (step m (q*e) n r hn (embed m q e n hcop H s))) := by
  unfold effectivePairHom
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  change read m q e n hn (effectiveStateHom m (q*e) n N r hn (embed m q e n hcop H s)) = _
  rw [effectiveStateHom_apply]

theorem effectivePair_embed (m q e n N r : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n)
    (hline : ∀ v : Fin n→ZMod q, (zeroT m n)^[N] v=v → v=v ⟨0,hn⟩ • H)
    (hOdd : ∀ v : Fin n→ZMod e, (zeroT m n)^[N] v=0)
    (he : ∀ s : State m (q*e) n,
      (step m (q*e) n 0 hn)^[N] ((step m (q*e) n 0 hn)^[N] s)=
        (step m (q*e) n 0 hn)^[N] s) (s : MixedPair m q e) :
    embed m q e n hcop H (effectivePairHom m q e n N r hcop H hn s)=
      (step m (q*e) n 0 hn)^[N] (step m (q*e) n r hn (embed m q e n hcop H s)) := by
  rw [effectivePairHom_apply,fixed_embed_read m q e n N hcop H hn hline hOdd _ (he _)]

theorem effectivePair_actual {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m)
    (hstep : ∀ t,B (t+1)=B t+B ((t+1)/m))
    (q e n N r : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (hr : r<m) (h : (m:ZMod (q*e))^n=0)
    (hline : ∀ v : Fin n→ZMod q, (zeroT m n)^[N] v=v → v=v ⟨0,hn⟩ • H)
    (hOdd : ∀ v : Fin n→ZMod e, (zeroT m n)^[N] v=0)
    (_he : ∀ s : State m (q*e) n,
      (step m (q*e) n 0 hn)^[N] ((step m (q*e) n 0 hn)^[N] s)=
        (step m (q*e) n 0 hn)^[N] s) (t : ℕ)
    (ht : (step m (q*e) n 0 hn)^[N] (actualState m (q*e) n B t)=actualState m (q*e) n B t) :
    effectivePairHom m q e n N r hcop H hn (read m q e n hn (actualState m (q*e) n B t)) =
      read m q e n hn (actualState m (q*e) n B (m^N*(m*t+r))) := by
  rw [effectivePairHom_apply,fixed_embed_read m q e n N hcop H hn hline hOdd _ ht,
    ← actualState_digit hm hstep (q*e) n h hn t r hr,
    actualState_zero_iterate hm hstep (q*e) n h hn]

theorem actualState_init (m d n : ℕ) (B : ℕ→ℕ) (h0 : B 0=1) :
    actualState m d n B 0=(1,0) := by
  ext i <;> simp [actualState,h0,actual,PolyPrefix,low]

/-- On the odd component the effective digit is multiplication by a scalar, since
all incoming polynomial coefficients there are zero. -/
theorem effectivePair_odd_scalar {m : ℕ} {B : ℕ→ℕ} (hm : 2≤m) [NeZero m]
    (h0 : B 0=1) (hstep : ∀ t,B (t+1)=B t+B ((t+1)/m))
    (q e n N r : ℕ) [NeZero q] [NeZero e] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (hr : r<m) (h : (m:ZMod e)^n=0)
    (s : MixedPair m q e) :
    ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e q))
      (ZMod (m*e)) (effectivePairHom m q e n N r hcop H hn s).1 =
      (B (m^N*r):ZMod (m*e))*ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e q)) (ZMod (m*e)) s.1 := by
  have hd : e∣q*e := dvd_mul_left e q
  let f := ZMod.castHom (Nat.mul_dvd_mul_left m hd) (ZMod (m*e))
  change f (effectivePairHom m q e n N r hcop H hn s).1 = (B (m^N*r):ZMod (m*e))*f s.1
  rw [effectivePairHom_apply]
  change (reduceState m (q*e) e n hd ((step m (q*e) n 0 hn)^[N]
    (step m (q*e) n r hn (embed m q e n hcop H s)))).1 = _
  rw [reduceState_iterate,reduceState_step]
  have hred : reduceState m (q*e) e n hd (embed m q e n hcop H s)=(f s.1,0) := by
    ext i
    · rfl
    · exact toE_crtLift q e hcop _
  rw [hred,← effectiveStateHom_apply]
  let : NeZero (m*e) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne e)⟩
  obtain ⟨v,hv⟩ := ZMod.natCast_zmod_surjective (f s.1)
  rw [← hv]
  have he : ((v:ZMod (m*e)),(0:Fin n→ZMod e)) = v • actualState m e n B 0 := by
    rw [actualState_init m e n B h0]
    ext i <;> simp [nsmul_eq_mul]
  rw [he,map_nsmul,effectiveStateHom_apply,← actualState_digit hm hstep e n h hn 0 r hr,
    actualState_zero_iterate hm hstep e n h hn]
  simp [actualState,nsmul_eq_mul,mul_comm]

end EvenAry.Truncated
