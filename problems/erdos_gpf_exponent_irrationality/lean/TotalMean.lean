module

public import problems.erdos_gpf_exponent_irrationality.lean.MeanFinite
public import Mathlib.Data.Finset.Prod

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset Filter Topology

/-- The shifted map has asymptotically one input per available exponent. For
fixed K, only the final X/K inputs and inputs whose greatest prime exceeds
X/K can be lost. The latter are uniquely encoded by a prime and a cofactor
less than K. -/
theorem total_mean_finite {X K : ℕ} (hK : 2≤K) (hX : K≤X) :
    X ≤ (inputSet X).card + X/K + primeCount X * (K+1) := by
  classical
  let A := Ico 1 (X+1)
  let C := A.filter (fun n => X-X/K<n)
  let D := A.filter (fun n => X/K<n.maxPrimeFac)
  have hcover : A ⊆ inputSet X ∪ C ∪ D := by
    intro n hn
    have hn' := mem_Ico.mp hn
    simp only [mem_union,inputSet,C,D,mem_filter]
    by_cases hC : X-X/K<n
    · exact Or.inl (Or.inr ⟨hn,hC⟩)
    · by_cases hD : X/K<n.maxPrimeFac
      · exact Or.inr ⟨hn,hD⟩
      · left; left
        refine ⟨hn,?_⟩
        unfold shifted
        have hle : X/K≤X := Nat.div_le_self _ _
        omega
  have hCcard : C.card ≤ X/K := by
    rw [← card_range (X/K)]
    apply card_le_card_of_injOn (fun n:ℕ => n-(X-X/K+1))
    · intro n hn
      simp only [Finset.mem_coe,C,A,mem_filter,mem_Ico] at hn
      have hd : X/K≤X := Nat.div_le_self _ _
      change n-(X-X/K+1)∈range (X/K)
      exact mem_range.mpr (by omega)
    · intro n hn m hm he
      simp only [Finset.mem_coe,C,A,mem_filter,mem_Ico] at hn hm
      change n-(X-X/K+1)=m-(X-X/K+1) at he
      omega
  have hDcard : D.card ≤ primeCount X * (K+1) := by
    unfold primeCount
    rw [← card_range (K+1),← Finset.card_product]
    apply card_le_card_of_injOn (fun n : ℕ => (n.maxPrimeFac,n/n.maxPrimeFac))
    · intro n hn
      simp only [Finset.mem_coe,D,A,mem_filter,mem_Ico] at hn
      have hK0 : 0<K := by omega
      have hd : 1≤X/K := (Nat.le_div_iff_mul_le hK0).mpr (by simpa using hX)
      have hp : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_maxPrimeFac_iff.mp (hd.trans_lt hn.2))
      have hpX : X<n.maxPrimeFac*K := (Nat.div_lt_iff_lt_mul hK0).mp hn.2
      have ha : n/n.maxPrimeFac < K := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
      simp only [Finset.mem_coe,mem_product,mem_primesUpTo,mem_range]
      exact ⟨⟨Nat.maxPrimeFac_le.trans (by omega),hp⟩,by omega⟩
    · intro n hn m hm he
      change (n.maxPrimeFac,n/n.maxPrimeFac)=(m.maxPrimeFac,m/m.maxPrimeFac) at he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      have hn' := Nat.mul_div_cancel' (Nat.maxPrimeFac_dvd (n:=n))
      have hm' := Nat.mul_div_cancel' (Nat.maxPrimeFac_dvd (n:=m))
      change n.maxPrimeFac=m.maxPrimeFac at h1
      change n/n.maxPrimeFac=m/m.maxPrimeFac at h2
      rw [h2,h1] at hn'
      exact hn'.symm.trans hm'
  have h := (card_le_card hcover).trans (card_union_le _ _)
  have h' := (card_union_le (inputSet X) C).trans (Nat.add_le_add_left hCcard _)
  have h'' : A.card ≤ (inputSet X).card + X/K + primeCount X*(K+1) := h.trans (Nat.add_le_add h' hDcard)
  simpa [A] using h''

theorem inputSet_card_le (X : ℕ) : (inputSet X).card ≤ X := by
  unfold inputSet
  simpa using card_filter_le (Ico 1 (X+1)) (fun n => shifted n≤X)

theorem total_mean (hP : PrimeEstimates) : Tendsto (fun X : ℕ => ((inputSet X).card:ℝ)/X) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (1-a)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨K,hK⟩ := exists_nat_gt (max (2:ℝ) (1/ε))
    have hK2' : (2:ℝ)<K := (le_max_left _ _).trans_lt hK
    have hK2 : 2≤K := by exact_mod_cast hK2'.le
    have hK0 : 0<(K:ℝ) := by linarith
    have hKε : (1:ℝ)/K < ε := by
      apply (div_lt_iff₀ hK0).2
      have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK)
      linarith
    obtain ⟨C,hC,hcheb⟩ := hP.cheb
    have hL := tendsto_log_nat.eventually_ge_atTop (2*C*((K:ℝ)+1)/ε)
    filter_upwards [eventually_ge_atTop K,hL] with X hX hlog
    have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
    have hlog0 : 0<Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
    have hcount := total_mean_finite hK2 hX
    have hc : (X:ℝ) ≤ ((inputSet X).card:ℝ)+((X/K:ℕ):ℝ)+(primeCount X:ℝ)*((K:ℝ)+1) := by exact_mod_cast hcount
    have hq : ((X/K:ℕ):ℝ) ≤ (X:ℝ)/K := Nat.cast_div_le
    have hπ : (primeCount X:ℝ)*((K:ℝ)+1) ≤ ε*(X:ℝ)/2 := by
      have h1 := mul_le_mul_of_nonneg_right (hcheb X (hK2.trans hX)) (show 0≤(K:ℝ)+1 by positivity)
      refine h1.trans ?_
      have h2 := (div_le_iff₀ hε).mp hlog
      have hh : C*(X:ℝ)/Real.log X*((K:ℝ)+1) = C*(X:ℝ)*((K:ℝ)+1)/Real.log X := by ring
      rw [hh]
      apply (div_le_iff₀ hlog0).2
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0≤(X:ℝ)/2 by positivity)
      nlinarith
    have hq' : (X:ℝ)/K < ε*(X:ℝ) := by
      have hh := mul_lt_mul_of_pos_right hKε hX0
      convert hh using 1; ring
    apply (lt_div_iff₀ hX0).2
    have hεX : ε*(X:ℝ)>0 := mul_pos hε hX0
    have he : a*(X:ℝ)=(X:ℝ)-2*ε*(X:ℝ) := by dsimp [ε]; ring
    rw [he]
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    have hX0 : 0<(X:ℝ) := by exact_mod_cast hX
    have h : ((inputSet X).card:ℝ)≤X := by exact_mod_cast inputSet_card_le X
    exact ((div_le_iff₀ hX0).mpr (by simpa using h)).trans_lt hb

end ErdosGPF
