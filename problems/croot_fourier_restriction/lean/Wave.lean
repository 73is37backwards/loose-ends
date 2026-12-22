module

public import problems.croot_fourier_restriction.lean.FourierBasic
public import problems.croot_fourier_restriction.lean.Offgrid

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section
set_option maxHeartbeats 500000

def squareWave (r x : ℕ) : ℂ := if x % (2*r) < r then 1 else -1

def waveCoeff (r : ℕ) (a : Fin (2*r)) : ℂ :=
  fourier (2*r) (squareWave r) a / ((2*r:ℕ):ℂ)

theorem wave_expansion (r : ℕ) (hr : 0<r) (x : ℕ) :
    squareWave r x =
      ∑ a : Fin (2*r),waveCoeff r a * cis (-(a.val:ℝ)/(2*r)*x) := by
  let L := 2*r
  have hL : 0<L := by dsimp [L]; omega
  have hx : x%L<L := Nat.mod_lt _ hL
  have hLR : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have he : squareWave r x = squareWave r (x%L) := by
    simp [squareWave,L]
  calc
    _ = squareWave r (x%L) := he
    _ = ∑ a : Fin L,waveCoeff r a * cis (-(a.val:ℝ)/(L:ℝ)*(x%L:ℕ)) :=
      fourier_inversion L hL (squareWave r) hx
    _ = _ := by
      apply sum_congr rfl
      intro a _
      have hden : (L:ℝ)=(2*r:ℝ) := by norm_cast
      rw [←hden]
      let k : ℕ := x/L
      have hh' : ((x%L:ℕ):ℝ)+(L:ℝ)*(k:ℝ) = x := by exact_mod_cast Nat.mod_add_div x L
      have h : (-(a.val:ℝ)/L*x) =
          -(a.val:ℝ)/L*(x%L:ℕ) + ((-(a.val:ℤ)*(k:ℤ):ℤ):ℝ) := by
        conv_lhs => rw [←hh']
        push_cast
        field_simp
        ring
      rw [h,cis_add_int]

theorem wave_fourier_eq (r : ℕ) (a : Fin (2*r)) :
    let θ : ℝ := (a.val:ℝ)/(2*r)
    fourier (2*r) (squareWave r) a = geom r θ - cis (θ*r)*geom r θ := by
  let θ : ℝ := (a.val:ℝ)/(2*r)
  change fourier (2*r) (squareWave r) a = _
  have hθ : (a.val:ℝ)/((2*r:ℕ):ℝ)=θ := by dsimp [θ]; push_cast; rfl
  unfold fourier geom
  rw [hθ]
  have hR : range (2*r)=range (r+r) := by rw [two_mul]
  rw [hR,sum_range_add,sub_eq_add_neg]
  congr 1
  · apply sum_congr rfl
    intro x hx
    have hx' : x<r := mem_range.mp hx
    have hm : x%(2*r)=x := Nat.mod_eq_of_lt (by omega)
    simp only [squareWave,hm,hx',ite_true,one_mul]
    rfl
  · rw [← neg_mul,mul_sum]
    apply sum_congr rfl
    intro x hx
    have hx' : x<r := mem_range.mp hx
    have hm : (r+x)%(2*r)=r+x := Nat.mod_eq_of_lt (by omega)
    have hnot : ¬r+x<r := by omega
    simp only [squareWave,hm,hnot,ite_false,neg_mul,one_mul]
    rw [←cis_add]
    congr 2
    push_cast
    ring

theorem wave_coeff_bound (r : ℕ) (hr : 0<r) :
    ∑ a : Fin (2*r),‖waveCoeff r a‖ ≤ 8*(1+Real.log (2*r:ℕ)) := by
  let L := 2*r
  have hL : 0<L := by dsimp [L]; omega
  have hh : ∀ a : Fin L, ‖fourier L (squareWave r) a‖ ≤
      2*‖geom r ((a.val:ℝ)/L)‖ := by
    intro a
    have h := wave_fourier_eq r a
    dsimp only at h
    rw [show (2*r:ℝ)=(L:ℝ) by norm_cast] at h
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_cis,one_mul]
    exact le_of_eq (by ring)
  have hb : (∑ a : Fin L,‖fourier L (squareWave r) a‖) ≤
      2*(∑ a : Fin L,‖geom r ((a.val:ℝ)/L)‖) := by
    rw [mul_sum]
    exact sum_le_sum (fun a _ => hh a)
  have hc : (∑ a : Fin L,‖geom r ((a.val:ℝ)/L)‖)≤4*(L:ℝ)*(1+Real.log L) := by
    simpa only [geom,zero_add] using offgrid_wiener L r hL (by omega) 0
  have hh' : (∑ a : Fin L,‖fourier L (squareWave r) a‖) ≤ 8*(L:ℝ)*(1+Real.log L) := by linarith
  change (∑ a : Fin L,‖waveCoeff r a‖)≤_
  simp only [waveCoeff,norm_div,Complex.norm_natCast]
  change (∑ a : Fin L,‖fourier L (squareWave r) a‖/(L:ℝ)) ≤ _
  rw [← sum_div]
  exact (div_le_iff₀ (by exact_mod_cast hL)).mpr (by
    change _ ≤ 8*(1+Real.log L)*(L:ℝ)
    linarith)

theorem wave_truncated_wiener (p Q r : ℕ) (hp : 0<p) (hQ : Q≤p)
    (hr : 0<r) (hL : 2*r≤p) :
    wiener p (fun x => if x<Q then squareWave r x else 0) ≤
      32*(p:ℝ)*(1+Real.log p)^2 := by
  let L := 2*r
  let E := fun (a : Fin p) (b : Fin L) =>
    geom Q (-(b.val:ℝ)/L+(a.val:ℝ)/p)
  have he : ∀ a : Fin p, fourier p (fun x => if x<Q then squareWave r x else 0) a =
      ∑ b : Fin L,waveCoeff r b * E a b := by
    intro a
    unfold fourier
    have hcut : (∑ x∈range p,(if x<Q then squareWave r x else 0)*cis ((a.val:ℝ)/p*x)) =
        ∑ x∈range Q,squareWave r x*cis ((a.val:ℝ)/p*x) := by
      simp only [ite_mul,zero_mul,← sum_filter]
      congr 1
      ext x
      simp
      omega
    rw [hcut]
    calc
      _ = ∑ x∈range Q, ∑ b : Fin L,
          (waveCoeff r b*cis (-(b.val:ℝ)/L*x))*cis ((a.val:ℝ)/p*x) := by
        apply sum_congr rfl
        intro x hx
        rw [wave_expansion r hr x,sum_mul]
        have hcast : ((2*r:ℕ):ℝ)=2*r := by push_cast; rfl
        simp only [L,hcast]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        change _ = waveCoeff r b * ∑ x∈range Q, cis ((-(b.val:ℝ)/L+(a.val:ℝ)/p)*x)
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        rw [mul_assoc,← cis_add]
        congr 2
        ring
  unfold wiener
  simp_rw [he]
  have hn : (∑ a : Fin p,‖∑ b : Fin L,waveCoeff r b*E a b‖) ≤
      ∑ a : Fin p,∑ b : Fin L,‖waveCoeff r b‖*‖E a b‖ := by
    apply sum_le_sum
    intro a ha
    simpa only [norm_mul] using norm_sum_le (univ : Finset (Fin L)) (fun b => waveCoeff r b*E a b)
  refine hn.trans ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hE : ∀ b : Fin L,(∑ a : Fin p,‖E a b‖) ≤ 4*(p:ℝ)*(1+Real.log p) := by
    intro b
    exact offgrid_wiener p Q hp hQ (-(b.val:ℝ)/L)
  have hb : (∑ b : Fin L, ‖waveCoeff r b‖ * ∑ a : Fin p, ‖E a b‖) ≤
      ∑ b : Fin L, ‖waveCoeff r b‖ * (4*(p:ℝ)*(1+Real.log p)) :=
    sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hE b) (norm_nonneg _)
  rw [← sum_mul] at hb
  refine hb.trans ?_
  have hlog : Real.log (L:ℝ)≤Real.log p :=
    Real.log_le_log (by dsimp [L]; positivity) (by exact_mod_cast hL)
  have hlogp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hcoeff := wave_coeff_bound r hr
  have hcoef : (∑ b : Fin L,‖waveCoeff r b‖) ≤ 8*(1+Real.log p) := by
    exact hcoeff.trans (by linarith)
  exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans (by ring_nf; rfl)

theorem wiener_add (p : ℕ) (f g : ℕ→ℂ) :
    wiener p (f+g) ≤ wiener p f+wiener p g := by
  unfold wiener
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  simp only [fourier,Pi.add_apply,add_mul,sum_add_distrib]
  exact norm_add_le _ _

set_option maxHeartbeats 1000000 in
theorem wiener_sum {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι→ℕ→ℂ) :
    wiener p (∑ i∈s,f i) ≤ ∑ i∈s,wiener p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,wiener,fourier,Pi.zero_apply,zero_mul,sum_const_zero,norm_zero,le_refl]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact le_trans (wiener_add p (f i) (∑ j∈s,f j)) (by simpa only [add_comm] using add_le_add_left ih (wiener p (f i)))

#print axioms wave_expansion
#print axioms wave_coeff_bound
#print axioms wave_truncated_wiener
#print axioms wiener_sum
end
end CrootRestriction

