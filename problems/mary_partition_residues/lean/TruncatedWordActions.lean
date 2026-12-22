module

public import problems.mary_partition_residues.lean.TruncatedActions
public import problems.mary_partition_residues.lean.Odd2ScalarSeeds

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

namespace MixedSetup
variable {m e a : ℕ} [NeZero m] [NeZero e]

def oddXHom (D : MixedSetup m e a) : D.Pair →+ ZMod (m*e) where
  toFun := D.oddX
  map_zero' := by simp [oddX]
  map_add' x y := by
    unfold oddX
    exact map_add _ _ _

def word (D : MixedSetup m e a) (w : List ℕ) : D.Pair →+ D.Pair :=
  Odd2Scalar.wordHom D.eff w

omit [NeZero m] in
theorem word_reach (D : MixedSetup m e a) (hm : 2≤m) (w : List ℕ)
    (hw : Odd2Scalar.valid m w) (s : D.Pair) (hs : D.Reach hm s) :
    D.Reach hm (D.word w s) := by
  induction w generalizing s with
  | nil => exact hs
  | cons j w ih =>
    have hj := hw j (by simp)
    exact ih (fun i hi=>hw i (List.mem_cons_of_mem j hi)) _ (D.reach_eff hm s hs j hj)

omit [NeZero m] in
theorem word_reach0 (D : MixedSetup m e a) (hm : 2≤m) (w : List ℕ)
    (hw : Odd2Scalar.valid m w) (s : D.Pair) (hs : D.Reach0 hm s) :
    D.Reach0 hm (D.word w s) := by
  induction w generalizing s with
  | nil => exact hs
  | cons j w ih =>
    have hj := hw j (by simp)
    exact ih (fun i hi=>hw i (List.mem_cons_of_mem j hi)) _ (D.reach0_eff hm s hs j hj)

theorem word_odd_projection (D : MixedSetup m e a) (hm : 3≤m) (w : List ℕ)
    (hw : Odd2Scalar.valid m w) (s : D.Pair) :
    D.oddX (D.word w s)=
      (Odd2Scalar.value (Mary.effective m (by omega) D.N) w:ZMod (m*e))*D.oddX s :=
  Odd2Scalar.word_projection D.eff D.oddXHom _ (fun j hj hj' s=>D.eff_odd_scalar hm j ⟨hj,hj'⟩ s) w hw s

theorem word_seed (D : MixedSetup m e a) (hm : 3≤m) (w : List ℕ)
    (hw : Odd2Scalar.valid m w) (j r : ℕ)
    (hval : Mary.effective m (by omega) D.N j *
      Odd2Scalar.value (Mary.effective m (by omega) D.N) w ≡ r [MOD m*e])
    (s : D.Pair) (hs : D.oddX s=(Mary.effective m (by omega) D.N j:ZMod (m*e))) :
    D.oddX (D.word w s)=(r:ZMod (m*e)) :=
  Odd2Scalar.apply_seed_word hm D.eff D.oddXHom (fun j hj hj' s=>D.eff_odd_scalar hm j ⟨hj,hj'⟩ s)
    w hw hval s hs

omit [NeZero m] [NeZero e] in
theorem oddX_init (D : MixedSetup m e a) : D.oddX (1,0)=1 := by unfold oddX; exact map_one _

def x2 (D : MixedSetup m e a) (ha : 1≤a) (s : D.Pair) : ZMod 2 :=
  ZMod.castHom
    (dvd_trans (dvd_pow_self 2 (by omega : a≠0)) (dvd_trans (dvd_mul_right (2^a) e)
      (dvd_mul_left (2^a*e) m))) (ZMod 2) s.1

def y2 (D : MixedSetup m e a) (ha : 1≤a) (s : D.Pair) : ZMod 2 := red2 a ha s.2

theorem eff_parity (D : MixedSetup m e a) (ha : 3≤a) (hme : 2∣m) (hc : Odd (tri m))
    (j : ℕ) (hj : 1≤j) (s : D.Pair) :
    D.x2 (by omega) (D.eff j s)=(j:ZMod 2)*D.x2 (by omega) s ∧
    D.y2 (by omega) (D.eff j s)=D.y2 (by omega) s+
      (tri (j-1):ZMod 2)*D.x2 (by omega) s := by
  have h4q : 4∣2^a := by rw [show 4=2^2 by decide]; exact pow_dvd_pow _ (by omega)
  let f := ZMod.castHom (dvd_trans (by decide : 2∣4) (dvd_mul_left 4 m)) (ZMod 2)
  let g := ZMod.castHom (by decide : 2∣4) (ZMod 2)
  have hx (t : D.Pair) : f (pairReduce m (2^a) e 4 h4q t).1=D.x2 (by omega) t := by
    let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
    obtain ⟨b,hb⟩ := ZMod.natCast_zmod_surjective t.1
    unfold f pairReduce x2
    rw [← hb]
    simp
  have hy (t : D.Pair) : g (pairReduce m (2^a) e 4 h4q t).2=D.y2 (by omega) t := by
    obtain ⟨b,hb⟩ := ZMod.natCast_zmod_surjective t.2
    unfold g pairReduce y2 red2
    rw [← hb]
    simp
  have h := effectivePair_low4 m (2^a) e D.n D.N (j-1) D.cop h4q D.H D.hn D.H0 hme hc D.hN8 s
  change pairReduce m (2^a) e 4 h4q (D.eff j s) = _ at h
  have hX := congrArg (fun p : ZMod (m*4)×ZMod 4 => f p.1) h
  have hY := congrArg (fun p : ZMod (m*4)×ZMod 4 => g p.2) h
  change f (pairReduce m (2^a) e 4 h4q (D.eff j s)).1 = _ at hX
  change g (pairReduce m (2^a) e 4 h4q (D.eff j s)).2 = _ at hY
  rw [hx] at hX
  rw [hy] at hY
  have hm0 : (m:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff m 2).mpr hme
  have hz (v : ZMod 4) : f (mulLift m 4 v)=0 := by
    obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective v
    rw [mulLift_natCast,map_natCast,Nat.cast_mul,hm0,zero_mul]
  have hcast (v : ZMod (m*4)) : g (reduce m 4 v)=f v := by
    let : NeZero (m*4) := ⟨Nat.mul_ne_zero (NeZero.ne m) (by decide)⟩
    obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective v
    simp [f,g,reduce]
  constructor
  · simpa [map_add,map_mul,map_natCast,hx,hz,show j-1+1=j by omega] using hX
  · have hc1 : (tri m:ZMod 2)=1 := hc.natCast_zmod_two
    simp only [map_add,map_mul,map_natCast,hcast,hx,hy,hc1,hm0,zero_mul,add_zero,one_mul] at hY
    simpa [add_comm] using hY

end MixedSetup

end EvenAry.Truncated
