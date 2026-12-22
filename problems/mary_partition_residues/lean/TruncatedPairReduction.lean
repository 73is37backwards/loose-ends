module

public import problems.mary_partition_residues.lean.TruncatedEffectivePair

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

theorem cast_through_q (q e k : ℕ) [NeZero (q*e)] (hk : k∣q) (z : ZMod (q*e)) :
    ZMod.castHom (dvd_trans hk (dvd_mul_right q e)) (ZMod k) z =
      ZMod.castHom hk (ZMod k) (toQ q e z) := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective z
  simp [toQ,map_natCast]

def pairReduce (m q e k : ℕ) (hk : k∣q) (s : MixedPair m q e) :
    ZMod (m*k) × ZMod k :=
  (ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_trans hk (dvd_mul_right q e)))
      (ZMod (m*k)) s.1, ZMod.castHom hk (ZMod k) s.2)

theorem readPair_reduceState (m q e n k : ℕ) [NeZero (q*e)] (hk : k∣q)
    (hn : 0<n) (s : State m (q*e) n) :
    readPair m k n hn (reduceState m (q*e) k n (dvd_trans hk (dvd_mul_right q e)) s) =
      pairReduce m q e k hk (read m q e n hn s) := by
  unfold readPair reduceState pairReduce read
  congr 1
  exact cast_through_q q e k hk _

theorem embedded_reduce_coeff (m q e n k : ℕ) [NeZero (q*e)] (hcop : q.Coprime e)
    (hk : k∣q) (H : Fin n→ZMod q) (s : MixedPair m q e) (i : Fin n) :
    (reduceState m (q*e) k n (dvd_trans hk (dvd_mul_right q e))
      (embed m q e n hcop H s)).2 i =
      ZMod.castHom hk (ZMod k) (s.2*H i) := by
  change ZMod.castHom (dvd_trans hk (dvd_mul_right q e)) (ZMod k)
    (crtLift q e hcop (s.2*H i)) = _
  rw [cast_through_q q e k hk,toQ_crtLift]

theorem embedded_parityPair8 (m q e n : ℕ) [NeZero (q*e)] [NeZero q]
    (hcop : q.Coprime e) (h8q : 8∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1)
    (hH1 : ZMod.castHom (dvd_trans (by decide : 2∣8) h8q) (ZMod 2) (H ⟨1,hn⟩)=1)
    (s : MixedPair m q e) :
    parityPair8 n hn (reduceState m (q*e) 8 n (dvd_trans h8q (dvd_mul_right q e))
      (embed m q e n hcop H s)).2 := by
  unfold parityPair8
  rw [embedded_reduce_coeff m q e n 8 hcop h8q H s,embedded_reduce_coeff m q e n 8 hcop h8q H s,
    map_mul,map_mul,hH0,mul_one]
  have hh : ZMod.castHom (by decide : 2∣8) (ZMod 2)
      (ZMod.castHom h8q (ZMod 8) (H ⟨1,hn⟩))=1 := by
    obtain ⟨a,ha⟩ := ZMod.natCast_zmod_surjective (H ⟨1,hn⟩)
    rw [← ha,map_natCast,map_natCast]
    rwa [← ha,map_natCast] at hH1
  rw [hh,mul_one]

theorem effectivePair_low8 (m q e n N r : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (h8q : 8∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1)
    (hH1 : ZMod.castHom (dvd_trans (by decide : 2∣8) h8q) (ZMod 2) (H ⟨1,hn⟩)=1)
    (hm : m%8=2) (hc : Odd (tri m)) (hr : Even r) (hN : 8∣N)
    (s : MixedPair m q e) :
    pairReduce m q e 8 h8q (effectivePairHom m q e n N r hcop H (by omega) s)=
      let z := pairReduce m q e 8 h8q s
      (((r+1:ℕ):ZMod (m*8))*z.1+mulLift m 8 z.2,
        (tri r:ZMod 8)*reduce m 8 z.1+
          ((tri m:ZMod 8)+4+(m:ZMod 8)*(r:ZMod 8))*z.2) := by
  rw [effectivePairHom_apply,← readPair_reduceState]
  rw [reduceState_iterate,reduceState_step]
  rw [projected_odd_digit8 m n N r hm hc hr hn hN _
    (embedded_parityPair8 m q e n hcop h8q H hn hH0 hH1 s)]
  have he := readPair_reduceState m q e n 8 h8q (by omega) (embed m q e n hcop H s)
  rw [read_embed m q e n hcop H (by omega) hH0] at he
  -- Extract the two projected coordinates.
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (reduceState m (q*e) 8 n (dvd_trans h8q (dvd_mul_right q e)) (embed m q e n hcop H s)).1 = _ at hx
  change (reduceState m (q*e) 8 n (dvd_trans h8q (dvd_mul_right q e)) (embed m q e n hcop H s)).2 ⟨0,by omega⟩ = _ at hy
  rw [hx,hy]

/-- Arbitrary projected digit preserves the low4 pair of the unprojected digit. -/
theorem effectivePair_low4 (m q e n N r : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (h4q : 4∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1) (hm : 2∣m) (hc : Odd (tri m)) (hN : 8∣N)
    (s : MixedPair m q e) :
    pairReduce m q e 4 h4q (effectivePairHom m q e n N r hcop H (by omega) s)=
      let z := pairReduce m q e 4 h4q s
      (((r+1:ℕ):ZMod (m*4))*z.1+mulLift m 4 z.2,
        (tri r:ZMod 4)*reduce m 4 z.1+
          ((tri m:ZMod 4)+(m:ZMod 4)*(r:ZMod 4))*z.2) := by
  rw [effectivePairHom_apply,← readPair_reduceState]
  rw [reduceState_iterate,reduceState_step,readPair_projection4 m n N hm hc hn hN]
  let w := reduceState m (q*e) 4 n (dvd_trans h4q (dvd_mul_right q e))
    (embed m q e n hcop H s)
  change readPair m 4 n (by omega) (step m 4 n r (by omega) w) = _
  have he := readPair_reduceState m q e n 4 h4q (by omega) (embed m q e n hcop H s)
  rw [read_embed m q e n hcop H (by omega) hH0] at he
  change readPair m 4 n (by omega) w=pairReduce m q e 4 h4q s at he
  rw [← he]
  unfold readPair step
  congr 1
  change digitT m n r (reduce m 4 w.1) w.2 (by omega) ⟨0,by omega⟩=_
  rw [digitT_coeff_zero m n r hn]
  have hz : (m:ZMod 4)*(m:ZMod 4)=0 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    obtain ⟨k,rfl⟩ := hm
    exact ⟨k*k,by ring⟩
  rw [hz,zero_mul,add_zero]
  ring

end EvenAry.Truncated
