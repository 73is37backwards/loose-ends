module


public import problems.mary_partition_residues.lean.MaryResetAllScalars
public import problems.mary_partition_residues.lean.AllAbstract

@[expose] public section

namespace MaryReset
noncomputable section

def actualAllModel {m D E : ℕ} (hm : 4≤m) (h4 : 4∣m) (hDpos : 0<D)
    (H : SmoothOdd.Supported m D) (hD : D∣(m/2)^E) (hE : 1≤E) :
    AllSmooth.Model m D where
  B := Mary.block m (by omega)
  Valid := fun t => Near (E+1) D (EvenAry.PolyPrefix (Mary.block m (by omega)) t)
  F := Mary.effective m (by omega) (resetLength E)
  E := nextIndex m E
  G := macroScalar m (by omega) E
  T := macroIndex m E
  R := resetIndex m E
  J := pairScalar m (by omega)
  U := fun t j => m*t+(j-1)
  V := fun t j => pairIndex m t (m-1) (m-j)
  h0 := Mary.block_zero m (by omega)
  hv0 := actual_valid_initial (by omega)
  heff := by
    intro t p hp hpd h
    have hj : 1≤p ∧ p≤m := ⟨hp.pos,Nat.le_of_dvd (by omega) (H p hp hpd)⟩
    constructor
    · exact state_reset_even hm h4 hDpos hD hE (dvd_refl D) (m*t+(p-1))
    · simpa [Nat.mul_comm,nextIndex] using state_extend (by omega) (half_pow_to_base h4 hD)
        (dvd_refl D) h p hj
  hemono := fun _ _ _ _ => next_mono (by omega)
  hmacro := fun t h => state_macro hm h4 hDpos hD hE (dvd_refl D) h
  htgrow := fun _ => macro_grows (by omega)
  hreset := by
    intro t h
    exact ⟨state_reset_even hm h4 hDpos hD hE (dvd_refl D) t,
      state_zeros (by omega) (half_pow_to_base h4 hD) (dvd_refl D) h (resetLength E)⟩
  hrgrow := fun _ ht => reset_grows (by omega) hE ht
  hsingle := fun _ j hj hj' h => state_final_single (by omega) h j ⟨hj,hj'⟩
  humono := fun _ _ _ _ => final_single_mono (by omega)
  hpair := fun _ j hj hj' _ h => state_final_pair hm h4 hD (dvd_refl D) h j ⟨hj,hj'⟩
  hvmono := fun _ _ _ _ _ => pair_mono (by omega)
  hFp := fun _ hp hpd => effective_factor hm h4 hE H hp hpd
  hG2 := macro_four hm h4 hE
  hGp := fun p hp hpd hp2 => macro_odd hm hp hp2 (H p hp hpd) hE
  hJ := fun _ hj hj' hodd => pair_mod_two hm h4 ⟨hj,hj'⟩ hodd

theorem actual_all_smooth {m D : ℕ} (hm : 4≤m) (h4 : 4∣m)
    (hDpos : 0<D) (H : SmoothOdd.Supported m D) {r : ℕ} (hr : r<m*D) (N : ℕ) :
    ∃ n>N, Mary.b m (by omega) n%(m*D)=r := by
  let M := actualAllModel hm h4 hDpos H (half_pow_supported hm h4 hDpos H) (by omega : 1≤D)
  obtain ⟨t,ht,htB⟩ := AllSmooth.abstract_unbounded hm h4 hDpos H M r (N+1)
  have htB' : Mary.block m (by omega) t ≡ r [MOD m*D] := htB
  have hh := Nat.mul_le_mul_right t (show 1≤m by omega)
  refine ⟨m*t,by omega,?_⟩
  unfold Nat.ModEq at htB'
  rwa [Nat.mod_eq_of_lt hr] at htB'

end
end MaryReset
