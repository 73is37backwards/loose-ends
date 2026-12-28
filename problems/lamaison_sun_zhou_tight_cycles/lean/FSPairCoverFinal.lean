module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSPairCover
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSArithmetic
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle
open Finset
variable {k b : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

theorem fs_projection_sets (hs : fsSlab b k)
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (hq : 1/(3*(k:ℝ)) < mass w K) :
    ∃ S G tiny : Finset (Fin k),
      S.card≤2^b ∧ (univ\G).card≤2^(12*b) ∧ tiny.card≤12 ∧
      (∀ i, i∉S → (9/10:ℝ)<colorMass w (projection K i)) ∧
      (∀ i j, i≠j → i∉S → j∉S →
        (9/10:ℝ)<pairMass w (pairProjection K i j)) ∧
      (∀ i∈G, 1-fsRho b/2<colorMass w (projection K i)) ∧
      (∀ i∉tiny, fsRho b<colorMass w (projection K i)) ∧
      (∀ i∈G,i∉S) := by
  apply fs_projection_sets_aux b (2^(b-2)) (2*2^(10*b)*(120*(b+1)+2)) (fsRho b) hw K
  · have H : 2^b=4*2^(b-2) := by
      rw [show b=2+(b-2) by have := hs.1; omega, pow_add]
      norm_num
    omega
  · exact fs_gbad_card_bound hs.1
  · exact ⟨fs_rho_pos b,fs_rho_le_one b⟩
  · exact (fs_small_pow hs).trans hq
  · exact (fs_gbad_pow hs).trans hq
  · exact (fs_tiny_pow hs).trans hq

end LSZTightCycles.GeneralCycle
