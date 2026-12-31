module
public import problems.erdos_sarkozy_divisor_constant.lean.SparseGate
public import problems.erdos_sarkozy_divisor_constant.lean.WeightCut
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Topology Classical

theorem sparse_gate_published {A:Set ℕ}(hA:Tendsto (H A) atTop atTop)
    (hm:PublishedMertens) {θ:ℝ}(hθ:0<θ)(hθ1:θ<1) :
    ∀ᶠ n in atTop,∀ h:ℝ,θ/4*sqrt (ell n)<h→h/ell n<θ/4→
      h≤log (H A (lowerCut θ n))→ ((1-θ)/16)*h*ell n/log (2*ell n/h)≤log (D A n:ℝ) := by
  obtain ⟨C,hC,hcut⟩:=harmonic_cut_bounds hm hθ
  apply sparse_gate_of_weights hA hθ hθ1 (ampPrimes θ) ampWeight (C:=C)
  · filter_upwards [amp_weight_props hm hθ hθ1,log_scale_error_eventual hθ hθ1] with n H J
    obtain ⟨hP,hw,hx,hy0,hy,hme⟩:=H
    refine ⟨hx,hy0,hy,hP,hw,hme,?_⟩
    intro p hp
    linarith [(J p hp).2.2]
  · exact hcut.mono (fun _ H=>H.2)
  · exact hcut.mono (fun _ H=>H.1)
#print axioms sparse_gate_published
end ErdosSarkozySharp
