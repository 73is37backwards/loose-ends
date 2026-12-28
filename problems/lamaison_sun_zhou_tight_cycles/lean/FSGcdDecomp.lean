module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFullDensity
@[expose] public section
namespace LSZTightCycles.GeneralCycle

theorem fs_gcd_decomposition {k r : ℕ} (hr : 2≤r) (hrk : r≤k-2)
    (hc : ¬Nat.Coprime k r) :
    ∃ d K N : ℕ, d=Nat.gcd k r ∧ 2≤d ∧ k=d*K ∧ k+r=d*N ∧
      2≤K ∧ K<N ∧ N<2*K ∧ Nat.Coprime K N := by
  let d := Nat.gcd k r
  have hk : 0<k := by omega
  have hd0 : 0<d := Nat.gcd_pos_of_pos_left _ hk
  have hd2 : 2≤d := by
    by_contra! h
    exact hc (Nat.coprime_iff_gcd_eq_one.mpr (by change d=1;omega))
  obtain ⟨K,R,hKR,hk',hr'⟩ := Nat.exists_coprime k r
  change k=K*d at hk'
  change r=R*d at hr'
  have hR : 0<R := by
    by_contra! h
    have H : R=0 := by omega
    rw [H,zero_mul] at hr'
    omega
  have hRK : R<K := by
    by_contra! h
    have H := Nat.mul_le_mul_right d h
    omega
  have hK : 2≤K := by omega
  refine ⟨d,K,K+R,rfl,hd2,?_,?_,hK,by omega,by omega,?_⟩
  · simpa only [mul_comm] using hk'
  · rw [hk',hr',Nat.mul_add]
    ring
  · rwa [Nat.add_comm K R,Nat.coprime_add_self_right]

end LSZTightCycles.GeneralCycle
