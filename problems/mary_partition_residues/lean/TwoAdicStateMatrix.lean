module

public import problems.mary_partition_residues.lean.TwoAdicOrbit
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace TwoAdicStateMatrix
open Matrix TwoAdicOrbit

abbrev Pair (M q : ℕ) := ZMod M × ZMod q

def pairOf (M q : ℕ) (v : Vec) : Pair M q :=
  ((v 0 : ZMod M),(v 1 : ZMod q))

noncomputable def rep {M q : ℕ} (f : Pair M q →+ Pair M q) : Mat :=
  fun i j => if i=0 then
    (if j=0 then (f (1,0)).1.val else (f (0,1)).1.val)
  else
    (if j=0 then (f (1,0)).2.val else (f (0,1)).2.val)

theorem pairOf_decomp (M q : ℕ) (v : Vec) :
    pairOf M q v = (v 0) • ((1,0) : Pair M q) + (v 1) • ((0,1) : Pair M q) := by
  ext <;> simp [pairOf,zsmul_eq_mul]

theorem rep_action {M q : ℕ} [NeZero M] [NeZero q] (f : Pair M q →+ Pair M q)
    (v : Vec) :
    pairOf M q (rep f *ᵥ v) = f (pairOf M q v) := by
  rw [pairOf_decomp M q v,map_add,map_zsmul,map_zsmul]
  apply Prod.ext
  · simp [pairOf,vec_apply,rep,zsmul_eq_mul,Int.cast_add,Int.cast_mul]
    ring
  · simp [pairOf,vec_apply,rep,zsmul_eq_mul,Int.cast_add,Int.cast_mul]
    ring

theorem pairOf_surjective (M q : ℕ) [NeZero M] [NeZero q] :
    Function.Surjective (pairOf M q) := by
  rintro ⟨x,y⟩
  refine ⟨fun i => if i=0 then x.val else y.val, ?_⟩
  apply Prod.ext <;> simp [pairOf]

theorem power_action {M q : ℕ} [NeZero M] [NeZero q]
    (f : Pair M q →+ Pair M q) (n : ℕ) (v : Vec) :
    pairOf M q (rep f ^ n *ᵥ v) = f^[n] (pairOf M q v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,rep_action,ih,Function.iterate_succ_apply']

theorem matrix_action_power {M q : ℕ} (f : Pair M q →+ Pair M q) (A : Mat)
    (h : ∀ v, pairOf M q (A *ᵥ v)=f (pairOf M q v))
    (n : ℕ) (v : Vec) :
    pairOf M q (A^n *ᵥ v)=f^[n] (pairOf M q v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,h,ih,Function.iterate_succ_apply']

theorem rep_topright_dvd (m q : ℕ) [NeZero (m*q)] [NeZero q]
    (f : Pair (m*q) q →+ Pair (m*q) q) :
    (m:ℤ) ∣ rep f 0 1 := by
  have h0 : q • ((0,1) : Pair (m*q) q) = 0 := by
    ext <;> simp [nsmul_eq_mul]
  have h1 : q • f (0,1) = 0 := by rw [←map_nsmul,h0,map_zero]
  have h2 := congrArg Prod.fst h1
  change q • (f (0,1)).1=0 at h2
  rw [←ZMod.natCast_zmod_val (f (0,1)).1,nsmul_eq_mul,←Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h3 : m ∣ (f (0,1)).1.val := by
    obtain ⟨t,ht⟩ := h2
    refine ⟨t,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq
    calc
      q * (f (0,1)).1.val = (m*q)*t := ht
      _ = q*(m*t) := by ring
  change (m:ℤ) ∣ ((f (0,1)).1.val:ℤ)
  exact_mod_cast h3


theorem mixed_CRT (u a : ℕ) (hu : Odd u) {x y : ℤ}
    (ho : x ≡ y [ZMOD ((2*u:ℕ):ℤ)])
    (ht : x ≡ y [ZMOD (2^(a+1):ℤ)]) :
    x ≡ y [ZMOD ((2*u*2^a:ℕ):ℤ)] := by
  have hc : u.Coprime (2^(a+1)) := (Nat.coprime_two_right.mpr hu).pow_right _
  have hx : x ≡ y [ZMOD (u:ℤ)] := ho.of_dvd (by exact_mod_cast (dvd_mul_left u 2))
  have hd : (u:ℤ).natAbs.Coprime ((2^(a+1):ℤ).natAbs) := by
    simpa using hc
  have hh := (Int.modEq_and_modEq_iff_modEq_mul hd).mp ⟨hx,ht⟩
  convert hh using 1
  push_cast
  rw [pow_succ]
  ring

theorem mixed_CRT_cast (m e a : ℕ) (hm : m%4=2) (he : Odd e) {x y : ℤ}
    (ho : x ≡ y [ZMOD ((m*e:ℕ):ℤ)])
    (ht : x ≡ y [ZMOD (2^(a+1):ℤ)]) :
    (x : ZMod (m*e*2^a)) = (y : ZMod (m*e*2^a)) := by
  have hmh : m=2*(m/2) := by omega
  have huo : Odd (m/2) := ⟨m/4,by omega⟩
  have hu : Odd ((m/2)*e) := huo.mul he
  have hme : m*e=2*((m/2)*e) := by
    conv_lhs => rw [hmh]
    ring
  apply (ZMod.intCast_eq_intCast_iff x y _).2
  rw [hme] at ho ⊢
  exact mixed_CRT _ a hu ho ht


theorem rep_topright_even (M q : ℕ) [NeZero M] [NeZero q]
    (hd : 2*q∣M) (f : Pair M q →+ Pair M q) : rep f 0 1%2=0 := by
  have h0 : q • ((0,1) : Pair M q) = 0 := by
    ext <;> simp [nsmul_eq_mul]
  have h1 : q • f (0,1) = 0 := by rw [←map_nsmul,h0,map_zero]
  have h2 := congrArg Prod.fst h1
  change q • (f (0,1)).1=0 at h2
  rw [←ZMod.natCast_zmod_val (f (0,1)).1,nsmul_eq_mul,←Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h3 : 2 ∣ (f (0,1)).1.val := by
    obtain ⟨t,ht⟩ := hd.trans h2
    refine ⟨t,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq
    calc
      q*(f (0,1)).1.val=(2*q)*t := ht
      _=q*(2*t) := by ring
  change ((f (0,1)).1.val:ℤ)%2=0
  exact_mod_cast (Nat.mod_eq_zero_of_dvd h3)

theorem rep_topright_multiple (m M q : ℕ) [NeZero M] [NeZero q]
    (hd : m*q∣M) (f : Pair M q →+ Pair M q) : (m:ℤ) ∣ rep f 0 1 := by
  have h0 : q • ((0,1) : Pair M q) = 0 := by
    ext <;> simp [nsmul_eq_mul]
  have h1 : q • f (0,1) = 0 := by rw [←map_nsmul,h0,map_zero]
  have h2 := congrArg Prod.fst h1
  change q • (f (0,1)).1=0 at h2
  rw [←ZMod.natCast_zmod_val (f (0,1)).1,nsmul_eq_mul,←Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h3 : m ∣ (f (0,1)).1.val := by
    obtain ⟨t,ht⟩ := hd.trans h2
    refine ⟨t,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq
    calc
      q*(f (0,1)).1.val=(m*q)*t := ht
      _=q*(m*t) := by ring
  change (m:ℤ) ∣ ((f (0,1)).1.val:ℤ)
  exact_mod_cast h3

end TwoAdicStateMatrix
