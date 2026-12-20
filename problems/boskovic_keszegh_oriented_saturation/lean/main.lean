module

public import problems.boskovic_keszegh_oriented_saturation.lean.counts
public import problems.boskovic_keszegh_oriented_saturation.lean.deterministic
public import Mathlib.Data.Nat.Sqrt

/-! An eventual universal deficit for non-induced oriented graph saturation. -/

@[expose] public section

namespace OriSat

theorem seed_principle : SeedPrinciple := by
  classical
  intro h k K _hh hk hK
  use max (4*K*k) (max (k*k+2) (max (h+h*h+2)
    (4*OriCount.Budget h k (OriCount.LSize k K*(k+3)))))
  intro n hn
  obtain ⟨T,hA,hC⟩ := OriCount.table_exists (by omega : 0 < K) (by omega : 0 < k)
    (by omega : 4*K*k ≤ n) (by omega : k*k+2 ≤ n) (by omega : h+h*h+2 ≤ n)
    (by omega : 4*OriCount.Budget h k (OriCount.LSize k K*(k+3)) ≤ n)
  refine ⟨_,T,OriCount.kept h T,fun _ hi => OriCount.kept_injective hi,?_,?_⟩
  · intro A hA' v
    exact OriCount.kept_after_hits hC (OriCount.good_boxes_of_not_bad hA A hA' v)
  · intro P hp Q hsub hq2 hq hb
    exact OriCount.kept_no_bad T P Q hb.1 hb.2 hp hq2 hq hsub

theorem universal {h : ℕ} (F : Arcs h) (ho : Oriented F) (ha : F.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Arcs n, Saturated F H ∧
      H.card + (n / (20*(h+1)))^2 < n.choose 2 :=
  universal_of_seed seed_principle F ho ha

end OriSat


namespace OriSat

theorem mul_sqrt_le_div_sq (n K : ℕ) (hK : 0 < K)
    (hn : (2*K)^3*K ≤ n) : n * n.sqrt ≤ (n/K)^2 := by
  let a := n/K
  let D := 2*K
  have ha : D^3 ≤ a := (Nat.le_div_iff_mul_le hK).mpr hn
  have hD : 0 < D := Nat.mul_pos (by decide) hK
  have ha' : 1 ≤ a := (pow_pos hD 3).trans_le ha
  have hn' : n < (a+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
  have hnD : n ≤ D*a := calc
    _ ≤ (a+1)*K := hn'.le
    _ ≤ (2*a)*K := Nat.mul_le_mul_right _ (by omega)
    _ = D*a := by dsimp [D]; ac_rfl
  have hN : n*D^2 ≤ a^2 := calc
    _ ≤ (D*a)*D^2 := Nat.mul_le_mul_right _ hnD
    _ = (D^2*D)*a := by ac_rfl
    _ = D^3*a := congrArg (·*a) (pow_succ D 2).symm
    _ ≤ a^2 := by simpa only [pow_two] using Nat.mul_le_mul_right a ha
  have hSP : (D*n.sqrt)^2 ≤ a^2 := by
    rw [mul_pow,mul_comm (D^2)]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le' n)).trans hN
  have hS : D*n.sqrt ≤ a := (Nat.le_sqrt'.mpr hSP).trans_eq (Nat.sqrt_eq' a)
  calc
    n*n.sqrt ≤ (D*a)*n.sqrt := Nat.mul_le_mul_right _ hnD
    _ = (D*n.sqrt)*a := by ac_rfl
    _ ≤ a^2 := by simpa only [pow_two] using Nat.mul_le_mul_right a hS

theorem uniform_deficit {h : ℕ} (F : Arcs h) (ho : Oriented F) (ha : F.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Arcs n, Saturated F H ∧ H.card + n * n.sqrt < n.choose 2 := by
  obtain ⟨N,hN⟩ := universal F ho ha
  let K := 20*(h+1)
  have hK : 0 < K := Nat.mul_pos (by decide) (by omega)
  refine ⟨max N ((2*K)^3*K),fun n hn => ?_⟩
  obtain ⟨H,hH,hc⟩ := hN n ((le_max_left _ _).trans hn)
  have hq := mul_sqrt_le_div_sq n K hK ((le_max_right _ _).trans hn)
  exact ⟨H,hH,(Nat.add_le_add_left hq _).trans_lt hc⟩

end OriSat
