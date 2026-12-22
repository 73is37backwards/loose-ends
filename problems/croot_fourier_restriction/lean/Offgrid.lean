module

public import problems.croot_fourier_restriction.lean.CisCore
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators
namespace CrootRestriction
noncomputable section
set_option maxHeartbeats 2000000

/-- Chord bound on the unit circle, including the endpoints. -/
theorem norm_one_sub_cis_lower (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    4*min t (1-t)≤‖1-cis t‖ := by
  have hn : ‖1-cis t‖=‖2*Real.sin (Real.pi*t)‖ := by
    rw [norm_sub_rev]
    unfold cis
    rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
    have h : (2*Real.pi*t)/2=Real.pi*t := by ring
    rw [h]
  rw [hn,Real.norm_eq_abs]
  by_cases ht : t≤1-t
  · rw [min_eq_left ht]
    have hs := Real.mul_le_sin (x:=Real.pi*t) (mul_nonneg Real.pi_pos.le ht0)
      (by
        calc
          _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
          _ = _ := by ring)
    have h' : 2*t ≤ Real.sin (Real.pi*t) := by
      calc
        _ = 2/Real.pi*(Real.pi*t) := by field_simp
        _ ≤ _ := hs
    have := le_abs_self (2*Real.sin (Real.pi*t))
    linarith
  · rw [min_eq_right (le_of_not_ge ht)]
    have hs := Real.mul_le_sin (x:=Real.pi*(1-t)) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht1))
      (by
        calc
          _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
          _ = _ := by ring)
    have h' : 2*(1-t)≤Real.sin (Real.pi*(1-t)) := by
      calc
        _ = 2/Real.pi*(Real.pi*(1-t)) := by field_simp
        _ ≤ _ := hs
    have hsym : Real.sin (Real.pi*(1-t))=Real.sin (Real.pi*t) := by
      rw [mul_sub,mul_one,Real.sin_pi_sub]
    rw [hsym] at h'
    have := le_abs_self (2*Real.sin (Real.pi*t))
    linarith

def geom (Q : ℕ) (t : ℝ) : ℂ := ∑ x ∈ range Q, cis (t*x)

theorem norm_geom_le (Q : ℕ) (t : ℝ) : ‖geom Q t‖≤Q := by
  unfold geom
  calc
    _ ≤ ∑ x ∈ range Q, ‖cis (t*x)‖ := norm_sum_le _ _
    _ = _ := by simp

theorem norm_geom_mul_chord (Q : ℕ) (t : ℝ) :
    ‖geom Q t‖*‖1-cis t‖≤2 := by
  have he : geom Q t*(1-cis t)=1-cis t^Q := by
    unfold geom
    simp_rw [mul_comm t, cis_nat]
    exact geom_sum_mul_neg _ _
  rw [←norm_mul,he]
  calc
    _ ≤ ‖(1:ℂ)‖+‖cis t^Q‖ := norm_sub_le _ _
    _ = _ := by norm_num

theorem geom_add_int (Q : ℕ) (t : ℝ) (n : ℤ) : geom Q (t+n)=geom Q t := by
  unfold geom
  apply sum_congr rfl
  intro x hx
  rw [add_mul]
  have h : (n:ℝ)*(x:ℝ) = ((n*(x:ℤ)):ℤ) := by push_cast; ring
  rw [h,cis_add_int]

/-- The bin weight treats an endpoint separately rather than dividing by zero. -/
def cap (b : ℕ) : ℝ := if b=0 then 1 else (b:ℝ)⁻¹

theorem cap_nonneg (b : ℕ) : 0≤cap b := by
  unfold cap
  split <;> positivity

theorem geom_bin_bound (p Q : ℕ) (hp : 0<p) (hQ : Q≤p)
    (η : ℝ) (hη0 : 0≤η) (hη1 : η<1) (b : Fin p) :
    ‖geom Q (((b.val:ℝ)+η)/p)‖≤(p:ℝ)*(cap b.val+cap (p-1-b.val)) := by
  let t : ℝ := ((b.val:ℝ)+η)/p
  let c := p-1-b.val
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hb : b.val<p := b.isLt
  have hbc : (b.val:ℝ)+(c:ℝ)+1=p := by
    exact_mod_cast (show b.val+c+1=p by dsimp [c]; omega)
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := by
    dsimp [t]
    apply (div_le_iff₀ hpR).2
    have hb' : (b.val:ℝ)+1≤p := by exact_mod_cast (show b.val+1≤p by omega)
    linarith
  have htriv : ‖geom Q t‖≤p := (norm_geom_le Q t).trans (by exact_mod_cast hQ)
  change ‖geom Q t‖≤(p:ℝ)*(cap b.val+cap c)
  by_cases hb0 : b.val=0
  · have hc := cap_nonneg c
    simp only [hb0,cap,ite_true]
    have H : 1≤1+cap c := by linarith
    calc
      _ ≤ (p:ℝ) := htriv
      _ ≤ _ := by simpa [cap] using mul_le_mul_of_nonneg_left H hpR.le
  by_cases hc0 : c=0
  · have hb' := cap_nonneg b.val
    rw [hc0]
    simp only [cap,ite_true]
    calc
      _ ≤ (p:ℝ) := htriv
      _ ≤ _ := by
        have H : 1≤cap b.val+1 := by linarith
        simpa [cap] using mul_le_mul_of_nonneg_left H hpR.le
  have hbR : 0<(b.val:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb0)
  have hcR : 0<(c:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hc0)
  have htb : (b.val:ℝ)/p≤t := by
    dsimp [t]; gcongr; linarith
  have htc : (c:ℝ)/p≤1-t := by
    dsimp [t]
    rw [le_sub_iff_add_le,←add_div]
    apply (div_le_iff₀ hpR).2
    linarith
  have hchord := norm_one_sub_cis_lower t ht0 ht1
  have hprod := norm_geom_mul_chord Q t
  have hnorm : 0≤‖geom Q t‖ := norm_nonneg _
  by_cases hmin : t≤1-t
  · rw [min_eq_left hmin] at hchord
    have hden : 4*((b.val:ℝ)/p)≤‖1-cis t‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hden hnorm
    have H : ‖geom Q t‖≤(p:ℝ)/(b.val:ℝ) := by
      apply (le_div_iff₀ hbR).2
      have hh : ‖geom Q t‖*(4*((b.val:ℝ)/p))≤2 := hmul.trans hprod
      have hh' : ‖geom Q t‖*(4*(b.val:ℝ))≤2*(p:ℝ) := by
        apply (div_le_iff₀ hpR).1
        convert hh using 1; ring
      nlinarith
    simpa [cap,hb0,hc0,div_eq_mul_inv,mul_add] using
      H.trans (le_add_of_nonneg_right (show 0≤(p:ℝ)*(c:ℝ)⁻¹ by positivity))
  · rw [min_eq_right (le_of_not_ge hmin)] at hchord
    have hden : 4*((c:ℝ)/p)≤‖1-cis t‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hden hnorm
    have H : ‖geom Q t‖≤(p:ℝ)/(c:ℝ) := by
      apply (le_div_iff₀ hcR).2
      have hh : ‖geom Q t‖*(4*((c:ℝ)/p))≤2 := hmul.trans hprod
      have hh' : ‖geom Q t‖*(4*(c:ℝ))≤2*(p:ℝ) := by
        apply (div_le_iff₀ hpR).1
        convert hh using 1; ring
      nlinarith
    simpa [cap,hb0,hc0,div_eq_mul_inv,mul_add] using
      H.trans (le_add_of_nonneg_left (show 0≤(p:ℝ)*(b.val:ℝ)⁻¹ by positivity))

/-- The cap sum is exactly one plus a harmonic number. -/
theorem sum_cap (p : ℕ) (hp : 0<p) : (∑ b : Fin p,cap b.val)≤2+Real.log p := by
  have hsum : (∑ b : Fin p,cap b.val)=(∑ b∈range p,cap b) := by
    rw [sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro b hb
    simp [mem_range.mp hb]
  rw [hsum]
  have heq : (∑ b∈range p,cap b)=1+(harmonic (p-1):ℝ) := by
    have h : p-1+1=p := by omega
    conv_lhs => rw [← h, sum_range_succ']
    simp [cap,harmonic,Rat.cast_sum,add_comm]
  rw [heq]
  have hH := harmonic_le_one_add_log (p-1)
  have hlog : Real.log ((p-1:ℕ):ℝ)≤Real.log p := by
    by_cases h : p-1=0
    · simp [h]
      exact Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
      exact_mod_cast Nat.sub_le p 1
  linarith

theorem sum_geom_bins (p Q : ℕ) (hp : 0<p) (hQ : Q≤p)
    (η : ℝ) (hη0 : 0≤η) (hη1 : η<1) :
    (∑ b : Fin p, ‖geom Q (((b.val:ℝ)+η)/p)‖)≤4*(p:ℝ)*(1+Real.log p) := by
  have hsum : (∑ b : Fin p, cap (p-1-b.val))=(∑ b : Fin p,cap b.val) := by
    simpa only [Fin.revPerm_apply,Fin.val_rev,Nat.sub_sub,Nat.add_comm] using
      (Equiv.sum_comp (Fin.revPerm : Fin p ≃ Fin p) (fun b => cap b.val))
  calc
    _ ≤ ∑ b : Fin p, (p:ℝ)*(cap b.val+cap (p-1-b.val)) :=
      sum_le_sum (fun b _ => geom_bin_bound p Q hp hQ η hη0 hη1 b)
    _ = (p:ℝ)*(2*(∑ b : Fin p,cap b.val)) := by rw [←mul_sum,sum_add_distrib,hsum]; ring
    _ ≤ (p:ℝ)*(2*(2+Real.log p)) := by gcongr; exact sum_cap p hp
    _ ≤ _ := by
      have hlog : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))
      nlinarith

/-- Translating the grid by the integer part of p θ leaves only a fractional
bin offset. This equivalence works for arbitrary positive moduli. -/
theorem grid_rotate (p Q : ℕ) (hp : 0<p) (θ : ℝ) :
    ∃ η : ℝ, 0≤η ∧ η<1 ∧
      (∑ a : Fin p, ‖geom Q (θ+(a.val:ℝ)/p)‖) =
      (∑ b : Fin p, ‖geom Q (((b.val:ℝ)+η)/p)‖) := by
  let _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let r : ℤ := ⌊(p:ℝ)*θ⌋
  let η : ℝ := (p:ℝ)*θ-r
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hη0 : 0≤η := by
    dsimp [η,r]
    exact sub_nonneg.mpr (Int.floor_le _)
  have hη1 : η<1 := by
    change (p:ℝ)*θ-(r:ℝ)<1
    exact sub_lt_iff_lt_add.mpr (by simp [r,add_comm])
  let E := (ZMod.finEquiv p).toEquiv
  let e : Fin p ≃ Fin p := (E.trans (Equiv.addRight (r:ZMod p))).trans E.symm
  have hEval (a : Fin p) : (E a).val=a.val := by
    cases p with
    | zero => omega
    | succ p => rfl
  have hEcast (a : Fin p) : E a=(a.val:ZMod p) := by
    calc
      E a = ((E a).val:ZMod p) := (ZMod.natCast_zmod_val (E a)).symm
      _ = _ := by rw [hEval]
  have he (a : Fin p) : ((e a).val:ℤ)=(r+(a.val:ℤ))%(p:ℤ) := by
    have H : E (e a) = E a + (r:ZMod p) := by
      simp [e]
    rw [←hEval (e a),H,hEcast]
    have hcast : (a.val:ZMod p)+(r:ZMod p)=((r+(a.val:ℤ):ℤ):ZMod p) := by push_cast; ring
    exact (congrArg (fun z : ZMod p => (z.val:ℤ)) hcast).trans (ZMod.val_intCast (n:=p) (r+(a.val:ℤ)))
  have hgeom (a : Fin p) : geom Q (θ+(a.val:ℝ)/p)=geom Q ((((e a).val:ℝ)+η)/p) := by
    let k : ℤ := (r+(a.val:ℤ))/(p:ℤ)
    have H := Int.emod_add_mul_ediv (r+(a.val:ℤ)) (p:ℤ)
    rw [← he a] at H
    have H' : ((e a).val:ℝ)+(p:ℝ)*(k:ℝ) = (r:ℝ)+(a.val:ℝ) := by exact_mod_cast H
    have heq : θ+(a.val:ℝ)/p = (((e a).val:ℝ)+η)/p+k := by
      dsimp [η]
      field_simp
      linarith
    rw [heq,geom_add_int]
  refine ⟨η,hη0,hη1,?_⟩
  calc
    _ = ∑ a : Fin p,‖geom Q ((((e a).val:ℝ)+η)/p)‖ := by
      apply sum_congr rfl
      intro a _
      rw [hgeom a]
    _ = _ := Equiv.sum_comp e (fun b : Fin p => ‖geom Q (((b.val:ℝ)+η)/p)‖)

theorem offgrid_wiener (p Q : ℕ) (hp : 0<p) (hQ : Q≤p) (θ : ℝ) :
    (∑ a : Fin p, ‖∑ x∈Finset.range Q, cis ((θ+(a.val:ℝ)/p)*x)‖) ≤
      4*(p:ℝ)*(1+Real.log p) := by
  change (∑ a : Fin p, ‖geom Q (θ+(a.val:ℝ)/p)‖) ≤ _
  obtain ⟨η,hη0,hη1,heq⟩ := grid_rotate p Q hp θ
  rw [heq]
  exact sum_geom_bins p Q hp hQ η hη0 hη1

#print axioms norm_one_sub_cis_lower
#print axioms norm_geom_mul_chord
#print axioms geom_bin_bound
#print axioms sum_geom_bins
#print axioms grid_rotate
#print axioms offgrid_wiener
end
end CrootRestriction

