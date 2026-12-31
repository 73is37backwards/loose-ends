module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellGeometry
public import problems.erdos_sarkozy_divisor_constant.lean.ShellAmplifier
public import problems.erdos_sarkozy_divisor_constant.lean.ShellMean
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

theorem D_set_mono {A B:Set ℕ} (h:B⊆A) (n:ℕ) : D B n≤D A n := by
  classical
  unfold D
  apply Finset.sup_le
  intro a ha
  apply le_trans _ (le_sup (f:=d A) ha)
  unfold d
  exact card_le_card (fun i hi=>mem_filter.mpr ⟨(mem_filter.mp hi).1,h (mem_filter.mp hi).2⟩)

theorem D_pos_of_member {A:Set ℕ}{n a:ℕ} (hA:a∈A) (ha:1≤a) (han:a≤n) :
    0<D A n := by
  have hD : 0<d A a := Finset.card_pos.mpr ⟨a,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,hA⟩⟩
  exact hD.trans_le (d_le_D ha han)

/-- The selected shell has mass at most the generalized divisor maximum
through the restricted inverse harmonic moment. -/
theorem dyadic_shell_log_gate (A:Set ℕ) {n r:ℕ} (hr:2≤r)
    {β lam s K C:ℝ} (hs:0<s) (hC:0<C)
    (hbudget:∀ y:ℕ,3≤y→
      (∀p∈y.primesLE,0≤dilationWeight β lam y p∧dilationWeight β lam y p≤1) ∧
      (∑p∈y.primesLE,log (p:ℝ)*dilationWeight β lam y p)≤log (y:ℝ)/4)
    (hmean:∀ {N y:ℕ},3≤y→y≤N→
      (∑a∈Icc 1 N,shellInverse β lam s y a)≤C*exp (K/s)*(N:ℝ)/log (y:ℝ))
    (hH:0<H (A∩↑(shellSet n r)) n) :
    log (H (A∩↑(shellSet n r)) n)-log 8+
      (log (H (A∩↑(shellSet n r)) n)-log 2-(log (2*exp 1*C)+K/s))/s≤log (D A n:ℝ) := by
  classical
  let B:=A∩↑(shellSet n r)
  let _ : DecidablePred (fun a : ℕ=>a∈B) := fun _=>Classical.propDecidable _
  let y:=shellPrimeCut r
  let z:=shellTop n r
  let P:=y.primesLE
  let w:=dilationWeight β lam y
  have hB : ((Icc 1 n).filter (·∈B)).Nonempty := by
    by_contra! h
    have H0:H B n=0:=by
      unfold H
      apply sum_eq_zero
      intro i hi
      have J : i∈(Icc 1 n).filter (·∈B) := mem_filter.mpr (mem_filter.mp hi)
      rw [h] at J
      simp at J
    exact (ne_of_gt hH) H0
  obtain ⟨a,ha⟩:=hB
  have haB : a∈B := (mem_filter.mp ha).2
  have haA : a∈A := haB.1
  have haS : a∈shellSet n r := haB.2
  have haGeom := shell_member_geometry hr haS
  have hz1:1<z := haGeom.2.2.trans_le haGeom.1
  have hzgap := shell_top_gap (show 0<r by omega) (show 0<z by omega)
  have hybounds:=shell_prime_cut_bounds hr
  have hy3:3≤y := hybounds.1
  have hlogy:0<log (y:ℝ):=log_pos (by exact_mod_cast (show 1<y by omega))
  have hrR:(0:ℝ)<r:=by exact_mod_cast (show 0<r by omega)
  have hyu {u:ℕ} (hu:n<u^2) : y≤u := by
    have hna : n<a^2 := (mem_filter.mp haS).2.1
    have hagap : (r:ℝ)≤shellGap n a := by
      have H := (mem_filter.mp haS).2.2.1
      exact (by exact_mod_cast H : (r:ℝ)≤shellIndex n a).trans (Nat.floor_le (shell_index_bounds (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp ha).1).2).1)
    have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by omega)
    have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
    have hup:0<u:=by
      cases u with
      | zero => simp at hu
      | succ u => omega
    have hu0:(0:ℝ)<u:=by exact_mod_cast hup
    have hlogn : log (n:ℝ)<2*log (a:ℝ) := by
      have H := log_lt_log hn0 (by exact_mod_cast hna : (n:ℝ)<(a:ℝ)^2)
      rw [log_pow] at H; norm_num at H; linarith
    have hlogu : log (n:ℝ)<2*log (u:ℝ) := by
      have H := log_lt_log hn0 (by exact_mod_cast hu : (n:ℝ)<(u:ℝ)^2)
      rw [log_pow] at H; norm_num at H; linarith
    have hrlog : (r:ℝ)<log (u:ℝ) := by unfold shellGap at hagap; linarith
    have hE : exp (r:ℝ)≤u := by rw [←exp_log hu0]; exact exp_le_exp.mpr hrlog.le
    unfold y shellPrimeCut
    simpa using Nat.floor_mono hE
  have hb := hbudget y hy3
  have hme : ∑p∈P,log (p:ℝ)*w p≤(log (n:ℝ)-log (z:ℝ))/2 := by
    change ∑p∈y.primesLE,log (p:ℝ)*dilationWeight β lam y p≤_
    linarith [hb.2,hybounds.2.2,hzgap.2]
  have hBset : (Icc 1 z).filter (·∈B)=(Icc 1 n).filter (·∈B) := by
    ext i; simp only [mem_filter,mem_Icc]
    constructor
    · intro hi; exact ⟨⟨hi.1.1,hi.1.2.trans hzgap.1.le⟩,hi.2⟩
    · intro hi; exact ⟨⟨hi.1.1,(shell_member_geometry hr hi.2.2).1⟩,hi.2⟩
  have hHB:H B z=H B n := by
    unfold H
    apply sum_congr _ (fun _ _=>rfl)
    ext i; simp only [mem_filter,mem_Icc]
    constructor
    · intro hi; exact ⟨⟨hi.1.1,hi.1.2.trans hzgap.1.le⟩,hi.2⟩
    · intro hi; exact ⟨⟨hi.1.1,(shell_member_geometry hr hi.2.2).1⟩,hi.2⟩
  have hHB0:0<H B z:=by rw [hHB]; exact hH
  have hm : ∀u:ℕ,u≤n→n<u^2→
      (∑a∈Icc 1 u,shellInverse β lam s y a)≤(2*C*exp (K/s))*(u:ℝ)/r := by
    intro u hu hnu
    have H := hmean hy3 (hyu hnu)
    have hh : C*exp (K/s)*(u:ℝ)/log (y:ℝ) ≤ (2*C*exp (K/s))*(u:ℝ)/r := by
      apply (div_le_div_iff₀ hlogy hrR).mpr
      have hh := mul_le_mul_of_nonneg_left (show (r:ℝ)≤2*log (y:ℝ) by linarith [hybounds.2.1])
        (show 0≤C*exp (K/s)*(u:ℝ) by positivity)
      nlinarith only [hh]
    exact H.trans hh
  have hinv := shell_reciprocal_bound (shellInverse β lam s y) (show 0<r by omega)
    (show 0≤2*C*exp (K/s) by positivity) (fun a=>exp_nonneg _) hm
  have hE : (∑a∈(Icc 1 z).filter (·∈B),exp (-s*∑p∈a.primeFactors,ampLog P w p)/(a:ℝ))≤exp (log (2*exp 1*C)+K/s) := by
    calc
      _ = ∑a∈(Icc 1 z).filter (·∈B),shellInverse β lam s y a/(a:ℝ) := by rfl
      _ ≤ ∑a∈shellSet n r,shellInverse β lam s y a/(a:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi; exact (mem_filter.mp hi).2.2
        · intro i hi _; unfold shellInverse; positivity
      _ ≤ exp 1*(2*C*exp (K/s)) := hinv
      _ = _ := by rw [exp_add,exp_log (by positivity)]; ring
  have hgate := shell_log_gate (A:=B) (C:=log (2*exp 1*C)+K/s) P w (fun p hp=>(Nat.mem_primesLE.mp hp).2) hb.1 hz1 hzgap.1 hme hs hHB0 hE
  rw [hHB] at hgate
  have hD := D_set_mono (show B⊆A from fun a ha=>ha.1) n
  have hDB := D_pos_of_member haB (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp ha).1).2
  exact hgate.trans (log_le_log (by exact_mod_cast hDB) (by exact_mod_cast hD))

#print axioms D_set_mono
#print axioms D_pos_of_member
#print axioms dyadic_shell_log_gate
end ErdosSarkozySharp
