module

public import problems.erdos_erdelyi_markov_gap.lean.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

namespace MarkovGap

open Polynomial Set

noncomputable section

def intervalNorm (p:ℂ[X]) : ℝ :=
  sSup ((fun x:ℝ => ‖p.eval (x:ℂ)‖) '' Icc (-1) 1)

theorem intervalNorm_witness (p:ℂ[X]) :
    ∃ x∈Icc (-1:ℝ) 1, intervalNorm p=‖p.eval (x:ℂ)‖ := by
  have hc : Continuous (fun x:ℝ => ‖p.eval (x:ℂ)‖) :=
    (p.differentiable.continuous.comp Complex.continuous_ofReal).norm
  have hne : (Icc (-1:ℝ) 1).Nonempty := ⟨0,by norm_num⟩
  have hcompact := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).image hc
  obtain ⟨z,hz,hmax⟩ := hcompact.exists_isMaxOn (hne.image _) continuous_id.continuousOn
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨x,hx,?_⟩
  unfold intervalNorm
  apply le_antisymm
  · exact csSup_le (hne.image _) (fun y hy=>hmax hy)
  · exact le_csSup hcompact.bddAbove ⟨x,hx,rfl⟩

theorem norm_le_intervalNorm (p:ℂ[X]) {x:ℝ} (hx:x∈Icc (-1) 1) :
    ‖p.eval (x:ℂ)‖≤ intervalNorm p := by
  have hc : Continuous (fun x:ℝ => ‖p.eval (x:ℂ)‖) :=
    (p.differentiable.continuous.comp Complex.continuous_ofReal).norm
  exact le_csSup ((isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).image hc).bddAbove ⟨x,hx,rfl⟩

theorem intervalNorm_pos {p:ℂ[X]} {r:ℝ} (hr:0<r) (hf:ZeroFree p r) :
    0< intervalNorm p := by
  have h0 := hf 0 (by simpa using hr)
  have he : 0<‖p.eval 0‖ := norm_pos_iff.mpr h0
  exact he.trans_le (by simpa using norm_le_intervalNorm p (x:=0) (by norm_num))

theorem homogeneous_gap_of_normalized {r c : ℝ} (hr:0<r) {n:ℕ}
    (hgap:∀ p:ℂ[X], p.natDegree≤n → Bounded p → ZeroFree p r →
      ∀x:ℝ,x∈Icc (-1) 1 → ‖p.derivative.eval (x:ℂ)‖≤c*(n:ℝ)^2)
    (p:ℂ[X]) (hdeg:p.natDegree≤n) (hf:ZeroFree p r) {x:ℝ}
    (hx:x∈Icc (-1) 1) :
    ‖p.derivative.eval (x:ℂ)‖≤c*(n:ℝ)^2*intervalNorm p := by
  let M := intervalNorm p
  have hM : 0<M := intervalNorm_pos hr hf
  let q := C ((M:ℂ)⁻¹)*p
  have hqdeg : q.natDegree≤n := by
    exact (natDegree_C_mul_le _ _).trans hdeg
  have hq : Bounded q := by
    intro t ht
    dsimp [q]
    rw [eval_mul,eval_C,norm_mul,norm_inv,Complex.norm_of_nonneg hM.le,← div_eq_inv_mul]
    exact (div_le_one hM).mpr (norm_le_intervalNorm p ht)
  have hqf : ZeroFree q r := by
    intro t ht
    dsimp [q]
    rw [eval_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')) (hf t ht)
  have H := hgap q hqdeg hq hqf x hx
  dsimp [q] at H
  rw [derivative_C_mul,eval_mul,eval_C,norm_mul,norm_inv,Complex.norm_of_nonneg hM.le,← div_eq_inv_mul] at H
  exact (div_le_iff₀ hM).mp H

theorem intervalNorm_le_of_bound (p:ℂ[X]) {M:ℝ}
    (h:∀x∈Icc (-1:ℝ) 1, ‖p.eval (x:ℂ)‖≤M) : intervalNorm p ≤ M := by
  obtain ⟨x,hx,he⟩ := intervalNorm_witness p
  rw [he]
  exact h x hx

theorem homogeneous_norm_gap_of_normalized {r c : ℝ} (hr:0<r) {n:ℕ}
    (hgap:∀ p:ℂ[X], p.natDegree≤n → Bounded p → ZeroFree p r →
      ∀x:ℝ,x∈Icc (-1) 1 → ‖p.derivative.eval (x:ℂ)‖≤c*(n:ℝ)^2)
    (p:ℂ[X]) (hdeg:p.natDegree≤n) (hf:ZeroFree p r) :
    intervalNorm p.derivative ≤ c*(n:ℝ)^2*intervalNorm p :=
  intervalNorm_le_of_bound _ (fun x hx=>homogeneous_gap_of_normalized hr hgap p hdeg hf (x:=x) hx)

end
end MarkovGap
