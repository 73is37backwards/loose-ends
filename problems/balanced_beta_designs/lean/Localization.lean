module
public import problems.balanced_beta_designs.lean.BinomialGCD
@[expose] public section
namespace BalancedBeta
theorem difference_band {F N K T : ℕ}
    (hd : ∀ j≤T, F ∣ (N+j).choose K) :
    ∀ t≤T, t≤K → ∀ j≤T-t, F ∣ (N+j).choose (K-t) := by
  intro t
  induction t with
  | zero => simpa
  | succ t ih =>
    intro ht hK j hj
    have H1 := ih (by omega) (by omega) j (by omega)
    have H2 := ih (by omega) (by omega) (j+1) (by omega)
    have hpos : K-t=(K-(t+1))+1 := by omega
    rw [hpos] at H1 H2
    rw [←Nat.add_assoc,Nat.choose_succ_succ] at H2
    have H3 := Nat.dvd_sub H2 H1
    rwa [Nat.add_sub_cancel_right] at H3
theorem strength_to_band {F k a : ℕ} (ha : a+1≤k)
    (hd : ∀ j≤k-a-1, F ∣ (2*k-j).choose (k-j)) :
    ∀ j, a+1≤j → j≤k → F ∣ (k+a+1).choose j := by
  have H (j : ℕ) (hj : j≤k-a-1) : F ∣ ((k+a+1)+j).choose k := by
    have V := hd (k-a-1-j) (by omega)
    rw [show 2*k-(k-a-1-j)=k+a+1+j by omega,
      show k-(k-a-1-j)=a+1+j by omega] at V
    rw [←Nat.choose_symm (show k≤k+a+1+j by omega),
      show k+a+1+j-k=a+1+j by omega]
    exact V
  intro j hj hjk
  have V := difference_band H (k-j) (by omega) (by omega) 0 (by omega)
  simpa [show k-(k-j)=j by omega] using V
theorem localize_from_strength {F k a : ℕ} (ha : 2*a+1≤k)
    (hd : ∀ j≤k-a-1, F ∣ (2*k-j).choose (k-j)) :
    Squarefree F ∧ ∃ s : ℕ → ℕ, ∀ p, p.Prime → p∣F →
      0<s p ∧ k<p^(s p) ∧ p^(s p)≤k+a+1 := by
  have hb := strength_to_band (by omega : a+1≤k) hd
  have H : 3*(a+1)-1≤k+a+1 := by omega
  have H' : k+a+1-(a+1)=k := by omega
  have hb' : ∀ r, a+1≤r → r≤k+a+1-(a+1) → F∣(k+a+1).choose r := by
    simpa [H'] using hb
  refine ⟨Binomial.squarefree_of_dvd_all_choose H (by omega) hb', ?_⟩
  have he (p : ℕ) (hp : p.Prime) (hpf : p∣F) :
      ∃ s : ℕ, 0<s ∧ k<p^s ∧ p^s≤k+a+1 := by
    have V := (Binomial.prime_dvd_all_choose H (by omega) hp
      (fun r hr1 hr2 => hpf.trans (hb' r hr1 hr2))).1
    simpa [H'] using V
  classical
  refine ⟨fun p => if h : p.Prime ∧ p∣F then Classical.choose (he p h.1 h.2) else 0, ?_⟩
  intro p hp hpf
  simp only [dite_eq_left (show p.Prime ∧ p∣F from ⟨hp,hpf⟩)]
  exact Classical.choose_spec (he p hp hpf)
end BalancedBeta
