module

public import problems.mary_partition_residues.lean.TruncatedLowProjection

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

abbrev MixedPair (m q e : ℕ) := ZMod (m*(q*e)) × ZMod q

def toQ (q e : ℕ) : ZMod (q*e) →+* ZMod q :=
  ZMod.castHom (dvd_mul_right q e) (ZMod q)

def toE (q e : ℕ) : ZMod (q*e) →+* ZMod e :=
  ZMod.castHom (dvd_mul_left e q) (ZMod e)

theorem CRT_q (q e : ℕ) [NeZero (q*e)] (hcop : q.Coprime e) (x : ZMod (q*e)) :
    (ZMod.chineseRemainder hcop x).1=toQ q e x := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,map_natCast]
  rfl

theorem CRT_e (q e : ℕ) [NeZero (q*e)] (hcop : q.Coprime e) (x : ZMod (q*e)) :
    (ZMod.chineseRemainder hcop x).2=toE q e x := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,map_natCast]
  rfl

def crtLift (q e : ℕ) (hcop : q.Coprime e) (y : ZMod q) : ZMod (q*e) :=
  (ZMod.chineseRemainder hcop).symm (y,0)

theorem toQ_crtLift (q e : ℕ) [NeZero (q*e)] (hcop : q.Coprime e) (y : ZMod q) :
    toQ q e (crtLift q e hcop y)=y := by
  rw [← CRT_q q e hcop,crtLift,RingEquiv.apply_symm_apply]

theorem toE_crtLift (q e : ℕ) [NeZero (q*e)] (hcop : q.Coprime e) (y : ZMod q) :
    toE q e (crtLift q e hcop y)=0 := by
  rw [← CRT_e q e hcop,crtLift,RingEquiv.apply_symm_apply]

theorem crtLift_eq (q e : ℕ) [NeZero (q*e)] (hcop : q.Coprime e) (z : ZMod (q*e))
    (h : toE q e z=0) : crtLift q e hcop (toQ q e z)=z := by
  apply (ZMod.chineseRemainder hcop).injective
  rw [crtLift,RingEquiv.apply_symm_apply,Prod.ext_iff,CRT_q,CRT_e,h] 
  exact ⟨rfl,rfl⟩

theorem crtLift_add (q e : ℕ) (hcop : q.Coprime e) (x y : ZMod q) :
    crtLift q e hcop (x+y)=crtLift q e hcop x+crtLift q e hcop y := by
  unfold crtLift
  rw [show (x+y,(0:ZMod e))=(x,0)+(y,0) by simp,map_add]

theorem crtLift_zero (q e : ℕ) (hcop : q.Coprime e) : crtLift q e hcop 0=0 := by
  unfold crtLift
  change (ZMod.chineseRemainder hcop).symm 0=0
  exact map_zero _

def embed (m q e n : ℕ) (hcop : q.Coprime e) (H : Fin n→ZMod q)
    (s : MixedPair m q e) : State m (q*e) n :=
  (s.1,fun i=>crtLift q e hcop (s.2*H i))

def read (m q e n : ℕ) (hn : 0<n) (s : State m (q*e) n) : MixedPair m q e :=
  (s.1,toQ q e (s.2 ⟨0,hn⟩))

theorem read_embed (m q e n : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (hH : H ⟨0,hn⟩=1) (s : MixedPair m q e) :
    read m q e n hn (embed m q e n hcop H s)=s := by
  simp [read,embed,toQ_crtLift,hH]

theorem embed_add (m q e n : ℕ) (hcop : q.Coprime e) (H : Fin n→ZMod q)
    (s t : MixedPair m q e) :
    embed m q e n hcop H (s+t)=embed m q e n hcop H s+embed m q e n hcop H t := by
  ext i <;> simp [embed,add_mul,crtLift_add]

theorem embed_zero (m q e n : ℕ) (hcop : q.Coprime e) (H : Fin n→ZMod q) :
    embed m q e n hcop H 0=0 := by ext i <;> simp [embed,crtLift_zero]

def embedHom (m q e n : ℕ) (hcop : q.Coprime e) (H : Fin n→ZMod q) :
    MixedPair m q e →+ State m (q*e) n where
  toFun := embed m q e n hcop H
  map_zero' := embed_zero m q e n hcop H
  map_add' := embed_add m q e n hcop H

def readHom (m q e n : ℕ) (hn : 0<n) : State m (q*e) n →+ MixedPair m q e where
  toFun := read m q e n hn
  map_zero' := by simp [read]
  map_add' := by intros; simp [read]

/-- Every state fixed by the common projection is represented by its low pair, once
the odd polynomial part is reset and the 2-adic fixed space is a line. -/
theorem fixed_embed_read (m q e n N : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n)
    (hline : ∀ v : Fin n→ZMod q, (zeroT m n)^[N] v=v → v=v ⟨0,hn⟩ • H)
    (hOdd : ∀ v : Fin n→ZMod e, (zeroT m n)^[N] v=0)
    (s : State m (q*e) n) (hs : (step m (q*e) n 0 hn)^[N] s=s) :
    embed m q e n hcop H (read m q e n hn s)=s := by
  have he := zero_iterate_snd m (q*e) n hn N s
  rw [hs] at he
  have hq : (zeroT m n)^[N] (fun i=>toQ q e (s.2 i))=fun i=>toQ q e (s.2 i) := by
    rw [← zeroT_iterate_map,← he]
  have ho : (zeroT m n)^[N] (fun i=>toE q e (s.2 i))=fun i=>toE q e (s.2 i) := by
    rw [← zeroT_iterate_map,← he]
  have hq' := hline _ hq
  have ho' : ∀ i,toE q e (s.2 i)=0 := by
    rw [hOdd] at ho
    intro i
    exact (congrFun ho i).symm
  ext i
  · rfl
  · unfold embed read
    have hh := congrFun hq' i
    change toQ q e (s.2 i)=toQ q e (s.2 ⟨0,hn⟩)*H i at hh
    change crtLift q e hcop (toQ q e (s.2 ⟨0,hn⟩)*H i)=s.2 i
    rw [← hh]
    exact crtLift_eq q e hcop _ (ho' i)

def pairZeroMixed (m q e : ℕ) (hcop : q.Coprime e) (lam : ZMod q)
    (s : MixedPair m q e) : MixedPair m q e :=
  (s.1+mulLift m (q*e) (crtLift q e hcop s.2),lam*s.2)

theorem pairZeroMixed_bijective (m q e : ℕ) (hcop : q.Coprime e) (lam : ZMod q)
    (hlam : IsUnit lam) : Function.Bijective (pairZeroMixed m q e hcop lam) := by
  obtain ⟨u,hu⟩ := hlam
  let f : MixedPair m q e → MixedPair m q e :=
    fun s => (s.1-mulLift m (q*e) (crtLift q e hcop ((↑u⁻¹:ZMod q)*s.2)),
      (↑u⁻¹:ZMod q)*s.2)
  have hl : Function.LeftInverse f (pairZeroMixed m q e hcop lam) := by
    intro s
    unfold f pairZeroMixed
    rw [← hu]
    simp [← mul_assoc]
  have hr : Function.RightInverse f (pairZeroMixed m q e hcop lam) := by
    intro s
    unfold f pairZeroMixed
    rw [← hu]
    simp [← mul_assoc]
  exact ⟨hl.injective,hr.surjective⟩

theorem zero_embed (m q e n : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (hH0 : H ⟨0,hn⟩=1)
    (hq : (m:ZMod q)^n=0) (lam : ZMod q) (hH : zeroT m n H=lam • H)
    (s : MixedPair m q e) :
    step m (q*e) n 0 hn (embed m q e n hcop H s)=
      embed m q e n hcop H (pairZeroMixed m q e hcop lam s) := by
  rw [Prod.ext_iff,step_zero_first,step_zero_second]
  constructor
  · simp [embed,pairZeroMixed,hH0]
  · funext i
    apply (ZMod.chineseRemainder hcop).injective
    rw [Prod.ext_iff]
    constructor
    · rw [CRT_q,CRT_q]
      have h := zeroT_map (toQ q e) m n (fun i=>crtLift q e hcop (s.2*H i))
      simp only [toQ_crtLift] at h
      have hh := congrFun h i
      change toQ q e (zeroT m n (fun i=>crtLift q e hcop (s.2*H i)) i) =
        toQ q e (crtLift q e hcop ((lam*s.2)*H i))
      rw [hh,toQ_crtLift]
      have hmul : zeroT m n (fun i=>s.2*H i)=s.2 • zeroT m n H := by
        change zeroT m n (s.2 • H)=s.2 • zeroT m n H
        rw [← zeroLin_apply _ _ _ hq,map_smul,zeroLin_apply]
      rw [hmul,hH]
      simp [mul_comm,mul_left_comm]
    · rw [CRT_e,CRT_e]
      have h := zeroT_map (toE q e) m n (fun i=>crtLift q e hcop (s.2*H i))
      simp only [toE_crtLift] at h
      have hh := congrFun h i
      change toE q e (zeroT m n (fun i=>crtLift q e hcop (s.2*H i)) i) =
        toE q e (crtLift q e hcop ((lam*s.2)*H i))
      rw [hh,toE_crtLift]
      change zeroT m n (0:Fin n→ZMod e) i=0
      simp [zeroT,lift_zero,zeroR_zero,low]

theorem zero_embed_iterate (m q e n : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (hH0 : H ⟨0,hn⟩=1)
    (hq : (m:ZMod q)^n=0) (lam : ZMod q) (hH : zeroT m n H=lam • H)
    (s : MixedPair m q e) (N : ℕ) :
    (step m (q*e) n 0 hn)^[N] (embed m q e n hcop H s)=
      embed m q e n hcop H ((pairZeroMixed m q e hcop lam)^[N] s) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      zero_embed m q e n hcop H hn hH0 hq lam hH]

theorem embed_fixed (m q e n N : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (H : Fin n→ZMod q) (hn : 0<n) (hH0 : H ⟨0,hn⟩=1)
    (hq : (m:ZMod q)^n=0) (lam : ZMod q) (hH : zeroT m n H=lam • H)
    (hlam : IsUnit lam)
    (he : ∀ s : State m (q*e) n,
      (step m (q*e) n 0 hn)^[N] ((step m (q*e) n 0 hn)^[N] s)=
        (step m (q*e) n 0 hn)^[N] s) (s : MixedPair m q e) :
    (step m (q*e) n 0 hn)^[N] (embed m q e n hcop H s)=embed m q e n hcop H s := by
  have hsurj := (pairZeroMixed_bijective m q e hcop lam hlam).surjective.iterate N
  obtain ⟨t,ht⟩ := hsurj s
  have hh := zero_embed_iterate m q e n hcop H hn hH0 hq lam hH t N
  rw [ht] at hh
  rw [← hh,he]

end EvenAry.Truncated
