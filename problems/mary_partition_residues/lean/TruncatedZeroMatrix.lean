module

public import problems.mary_partition_residues.lean.TruncatedZeroActions

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicZeroOrbit

variable {m e a : ℕ} [NeZero m] [NeZero e]

theorem zero_full_matrix (D : MixedSetup m e a) (hm : 3≤m) (ha : 3≤a)
    (hm8 : m%8=6) :
    ∃ zM zL : ℤ, zM%4=2 ∧ zL%4=1 ∧
      ∀ v : Vec, pairOf (m*(2^a*e)) (2^a) (zeroMat zM zL *ᵥ v) =
        D.zstep (pairOf (m*(2^a*e)) (2^a) v) := by
  obtain ⟨h00,h10,h11,h01⟩ := D.zstep_rep hm (by omega)
  let zM := rep (D.eff 1) 0 1
  let zL := (D.lam.val:ℤ)
  have h4 : 4∣m*2^a := dvd_mul_of_dvd_right
    (by rw [show 4=2^2 by decide];exact pow_dvd_pow _ (by omega)) _
  have hzM : zM%4=2 := by
    have hh := h01.of_dvd (by exact_mod_cast h4 : (4:ℤ)∣((m*2^a:ℕ):ℤ))
    change zM%4=(m:ℤ)%4 at hh
    rw [hh]
    exact_mod_cast (show m%4=2 by omega)
  have hmatrix : rep (D.eff 1)=zeroMat zM zL := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zeroMat,h00,h10,h11,zM,zL]
  refine ⟨zM,zL,hzM,D.lam_mod4_int ha hm8,?_⟩
  intro v
  rw [← hmatrix,rep_action,D.eff_one_zero]

end EvenAry.Truncated.MixedSetup
