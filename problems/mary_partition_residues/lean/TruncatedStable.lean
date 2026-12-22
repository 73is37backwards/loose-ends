module

public import problems.mary_partition_residues.lean.TruncatedReduction
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

def eval0Lin (R : Type*) [CommRing R] (n : ℕ) (hn : 0<n) :
    (Fin n→R) →ₗ[R] R where
  toFun := fun v => v ⟨0,hn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroLin (R : Type*) [CommRing R] (m n : ℕ) (h : (m:R)^n=0) :
    Module.End R (Fin n→R) := Classical.choose (zeroT_linear m n h)

theorem zeroLin_apply (R : Type*) [CommRing R] (m n : ℕ) (h : (m:R)^n=0)
    (v : Fin n→R) : zeroLin R m n h v=zeroT m n v :=
  Classical.choose_spec (zeroT_linear m n h) v

theorem zeroLin_pow_apply (R : Type*) [CommRing R] (m n : ℕ) (h : (m:R)^n=0)
    (N : ℕ) (v : Fin n→R) :
    (zeroLin R m n h ^ N) v=(zeroT m n)^[N] v := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply',zeroLin_apply,ih]

theorem zeroT_iterate_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (m n N : ℕ) (v : Fin n→R) :
    (fun i => f ((zeroT m n)^[N] v i))=(zeroT m n)^[N] (fun i=>f (v i)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,zeroT_map]

def red2 (a : ℕ) (ha : 1≤a) : ZMod (2^a) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self _ (by omega : a≠0)) (ZMod 2)

theorem red2_zero_dvd (a : ℕ) (ha : 1≤a) (x : ZMod (2^a)) (hx : red2 a ha x=0) :
    ∃ z, x=2*z := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  have hx' : red2 a ha (x.val:ZMod (2^a))=0 := by rwa [ZMod.natCast_zmod_val]
  have hdiv : 2∣x.val := by
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx'
    exact hx'
  refine ⟨(x.val/2:ℕ),?_⟩
  calc
    x = (x.val:ZMod (2^a)) := (ZMod.natCast_zmod_val x).symm
    _ = ((2*(x.val/2):ℕ):ZMod (2^a)) := by rw [Nat.mul_div_cancel' hdiv]
    _ = _ := by push_cast; rfl

theorem red2_one_unit (a : ℕ) (ha : 1≤a) (x : ZMod (2^a)) (hx : red2 a ha x=1) :
    IsUnit x := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  have hx' : red2 a ha (x.val:ZMod (2^a))=1 := by rwa [ZMod.natCast_zmod_val]
  rw [map_natCast] at hx'
  have hod : Odd x.val := ZMod.natCast_eq_one_iff_odd.mp hx'
  have hcop : x.val.Coprime (2^a) :=
    (Nat.coprime_two_right.mpr hod).pow_right _
  rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
  exact hcop

theorem zeroLin_fixed_line (m n a N : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hn : 0<n) (ha : 1≤a) (hN : n≤2^N)
    (h : (m:ZMod (2^a))^n=0)
    (he : ∀ v, (zeroLin (ZMod (2^a)) m n h ^ N) ((zeroLin (ZMod (2^a)) m n h ^ N) v)
        = (zeroLin (ZMod (2^a)) m n h ^ N) v) :
    ∃ H : Fin n→ZMod (2^a),
      H ⟨0,hn⟩=1 ∧
      (zeroLin (ZMod (2^a)) m n h ^ N) H=H ∧
      ∀ v, (zeroLin (ZMod (2^a)) m n h ^ N) v=v → v=(v ⟨0,hn⟩) • H := by
  let E : Module.End (ZMod (2^a)) (Fin n→ZMod (2^a)) := zeroLin _ m n h ^ N
  let s := eval0Lin (ZMod (2^a)) n hn
  have hred (v : Fin n→ZMod (2^a)) :
      (fun i=>red2 a ha (E v i))=(zeroT m n)^[N] (fun i=>red2 a ha (v i)) := by
    unfold E
    rw [zeroLin_pow_apply,zeroT_iterate_map]
  have hz (v : Fin n→ZMod (2^a)) (hv : E v=v) (hsv : s v=0) :
      ∃ w, v=(2:ZMod (2^a)) • w := by
    have hu := hred v
    rw [hv,zeroT_char2_iterate_zero m n N hm hn hN] at hu
    · have hp (i : Fin n) : ∃ z, v i=2*z := by
        apply red2_zero_dvd a ha
        exact congrFun hu i
      choose w hw using hp
      exact ⟨w,funext hw⟩
    · change red2 a ha (s v)=0
      rw [hsv,map_zero]
  let w := E (fun _=>1)
  have hwred : red2 a ha (s w)=1 := by
    have hh := congrFun (hred (fun _=>1)) ⟨0,hn⟩
    change red2 a ha (E (fun _=>1) ⟨0,hn⟩) = _
    rw [hh,zeroT_char2_iterate_const m n N hm hc hn]
    simp
  obtain ⟨u,hu⟩ := red2_one_unit a ha (s w) hwred
  let H := ((↑u⁻¹ : ZMod (2^a)) • w)
  have he' : ∀ v,E (E v)=E v := he
  have hH : E H=H := by simp [H,w,he']
  have hsH : s H=1 := by
    simp [H,← hu]
  have hnil : (2:ZMod (2^a))^a=0 := by
    calc
      _ = ((2^a:ℕ):ZMod (2^a)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self _
  refine ⟨H,hsH,hH,?_⟩
  intro v hv
  exact FiniteProjection.fixed_line E s H he hH hsH hz a hnil v hv

end EvenAry.Truncated
