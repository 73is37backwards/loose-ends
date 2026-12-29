module
public import problems.lew_compound_laplacian.lean.LowerEnergy
public import problems.lew_compound_laplacian.lean.LewSpectralUpper
import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open Finset Matrix
namespace LewLower
open Lew.Bits Lew.Fermion
noncomputable section

/-- Transports the concrete finite tensor graph to the standard ordered vertex set. -/
def vertEquiv (j r : ℕ) := (Fintype.equivFin (Vertex j r)).symm

def orderedA (j r : ℕ) : Matrix (Fin (Fintype.card (Vertex j r))) (Fin (Fintype.card (Vertex j r))) ℝ :=
  A.submatrix (vertEquiv j r) (vertEquiv j r)

theorem orderedAdj (j r : ℕ) : (orderedA j r).IsAdjMatrix :=
  (A_graph j r).submatrix (vertEquiv j r)

def orderedModes {j r : ℕ} (b : W j) (a : Legs b) :
    Fin (Fintype.card (Vertex j r)) → ℝ := eig a.val b ∘ vertEquiv j r

def orderedPivot {j r : ℕ} (b : W j) (a : Legs b) :
    Fin (Fintype.card (Vertex j r)) := (vertEquiv j r).symm (pivot b a)

theorem orderedModes_pivot {j r : ℕ} (b : W j) (a c : Legs b) :
    orderedModes (r:=r) b c (orderedPivot b a) = if a=c then 1 else 0 := by
  classical
  simpa [orderedModes,orderedPivot,modes] using (modes_pivot (r:=r) b a c)

theorem orderedModes_eq {j r : ℕ} (b : W j) (a : Legs b) :
    orderedA j r *ᵥ orderedModes b a = ((4:ℝ)^j) • orderedModes b a := by
  classical
  funext i
  simp only [orderedA,orderedModes,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,
    Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  rw [(vertEquiv j r).sum_comp (fun y => A (vertEquiv j r i) y * eig a.val b y)]
  exact modes_eq b (vertEquiv j r i) a

/-- The nonzero Slater mode product is now in the exact Boolean hole sector. -/
theorem ordered_state (j r : ℕ) (b : W j) :
    ∃ ψ : WF (Fintype.card (Vertex j r)), ψ ≠ 0 ∧ sector (4^j-1) ψ ∧
        hop (orderedA j r) ψ = (((4^j-1:ℕ):ℝ)*(4:ℝ)^j) • ψ := by
  classical
  let L : List (Legs b) := (Finset.univ : Finset (Legs b)).toList
  have hl : L.length = 4^j-1 := by simp [L]
  obtain ⟨ψ,hne,hs,he,_⟩ := fill_modes (orderedA j r) (orderedModes b) ((4:ℝ)^j)
    (orderedPivot b) (orderedModes_eq b) (orderedModes_pivot b) L (Finset.nodup_toList _)
  rw [hl] at hs he
  exact ⟨ψ,hne,hs,he⟩

theorem wave_dot_pos {n : ℕ} (ψ : WF n) (hne : ψ ≠ 0) : 0 < dotF ψ ψ := by
  apply lt_of_le_of_ne (dotF_nonneg ψ)
  intro h; apply hne; funext x
  have H := Finset.single_le_sum (f:=fun a => ψ a * ψ a)
      (fun a _ => mul_self_nonneg (ψ a)) (Finset.mem_univ x)
  change ψ x * ψ x ≤ dotF ψ ψ at H
  rw [← h] at H
  change ψ x=0
  nlinarith [sq_nonneg (ψ x)]

theorem sector_restrict {n h : ℕ} (ψ : WF n) (hs : sector h ψ) :
    liftSector (fun x : SectorCfg n h => ψ x.val) = ψ := by
  funext x
  by_cases hx : weight x=h
  · simp [liftSector,hx]
  · simp [liftSector,hx,hs _ hx]

theorem unstar_sector {n h : ℕ} (ψ : WF n) (hs : sector h ψ) :
    sector (n-h) (unstar ψ) := by
  intro x hx
  have hw := weight_comp_add x
  have h : weight (comp x) ≠ h := by omega
  simp [unstar,hs _ h,signed]

theorem restrict_unstar {n k h : ℕ} (hn : n=k+h) (ψ : WF n) (hs : sector h ψ) :
    ∃ f : SectorCfg n k → ℝ,
      (Lew.Pinning.Wave.wgt f).mass = dotF ψ ψ ∧
      ∀ (T : Finset (Fin n × Fin n)), (∀ e∈T, e.1 ≠ e.2) →
        Lew.Pinning.Wave.num (lewMatrix T Prod.fst Prod.snd) f =
          ∑ e∈T, dotF ψ (holeEdge e.1 e.2 ψ) + (T.card:ℝ)*dotF ψ ψ := by
  classical
  have hk : n-h=k := by omega
  have hsu : sector k (unstar ψ) := by simpa [hk] using unstar_sector ψ hs
  let f : SectorCfg n k → ℝ := fun x => unstar ψ x.val
  have hf : liftSector f = unstar ψ := sector_restrict _ hsu
  have hstar : Lew.Fermion.star (liftSector f) = ψ := by rw [hf,star_unstar]
  have hm : (Lew.Pinning.Wave.wgt f).mass = dotF ψ ψ := by rw [wave_mass,← dotF_star,hstar]
  refine ⟨f,hm,?_⟩
  intro T H
  rw [matrix_num]
  have hp (e : Fin n × Fin n) (he : e ∈ T) :
      Lew.Pinning.Wave.num (particleK e.1 e.2) f =
        dotF ψ (holeEdge e.1 e.2 ψ) + dotF ψ ψ := by
    rw [particleK_num,hm,← dotF_star,star_edge (H e he),hstar]
  rw [Finset.sum_congr rfl hp,Finset.sum_add_distrib]
  simp

/-- Uniform real Rayleigh lower witness for the *particle* matrix in the original k-sector. -/
theorem lew_rayleigh_lower (k : ℕ) (hk : 32 ≤ k) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (_hA : A.IsAdjMatrix)
       (f : SectorCfg n k → ℝ), (Lew.Pinning.Wave.wgt f).mass ≠ 0 ∧
       (k:ℝ)^4 ≤ 8388608 * (Lew.Pinning.Wave.energy
         (lewMatrix (edgeSet A) Prod.fst Prod.snd) f - (edgeSet A).card)^3 := by
  classical
  obtain ⟨j,r,hj,hpad,hw⟩ := choose_padding k hk
  let b : W j := fun _ => 0
  let n := Fintype.card (Vertex j r)
  let A := orderedA j r
  let h := 4^j-1
  have hn : n=k+h := by dsimp only [n,h]; rw [card_vertices]; exact hpad.symm
  obtain ⟨ψ,hne,hs,he⟩ := ordered_state j r b
  obtain ⟨f,hm,hf⟩ := restrict_unstar hn ψ hs
  have hM := wave_dot_pos ψ hne
  refine ⟨n,A,orderedAdj j r,f,by rw [hm];exact hM.ne',?_⟩
  have h4 : 4 ≤ (4:ℕ)^j := by simpa using Nat.pow_le_pow_right (by decide : 0<4) hj
  let q : ℝ := 4^j
  have hq : (4:ℝ) ≤ q := by dsimp [q]; exact_mod_cast h4
  have hh : (h:ℝ) = q-1 := by dsimp [h,q]; rw [Nat.cast_sub (by omega : 1 ≤ (4:ℕ)^j)]; norm_num
  have hh' : ((h-1:ℕ):ℝ) = q-2 := by rw [Nat.cast_sub (by dsimp [h]; omega : 1 ≤ h),hh]; norm_num; ring
  have hW := wave_lower (orderedAdj j r) ψ hs he
  change ((h:ℝ)*q-(h:ℝ)*(h-1:ℕ)/2) * dotF ψ ψ ≤ _ at hW
  rw [hh,hh'] at hW
  have hEnergy : (q-1)*q - (q-1)*(q-2)/2 ≤ Lew.Pinning.Wave.energy
      (lewMatrix (edgeSet A) Prod.fst Prod.snd) f - (edgeSet A).card := by
    unfold Lew.Pinning.Wave.energy
    rw [hf (edgeSet A) (fun e he => ne_of_lt (edgeSet_lt A e he)),hm,add_div]
    have hC : ((edgeSet A).card:ℝ) * dotF ψ ψ / dotF ψ ψ = (edgeSet A).card :=
      mul_div_cancel_right₀ _ hM.ne'
    rw [hC,add_sub_cancel_right]
    exact (le_div_iff₀ hM).mpr hW
  have hG := gain_estimate q _ (by linarith) (by simpa [mul_comm q (q-1)] using hEnergy)
  apply lower_scale_cube (k:ℝ) ((2:ℝ)^j) _ (by positivity)
  · exact_mod_cast hw.le
  · convert hG using 1
    dsimp [q]
    rw [pow_four]
    ring

end
end LewLower
#print axioms LewLower.lew_rayleigh_lower
