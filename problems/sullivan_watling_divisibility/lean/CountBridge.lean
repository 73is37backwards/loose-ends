module


public import problems.sullivan_watling_divisibility.lean.MeanLimit

@[expose] public section
open Finset
open scoped BigOperators
namespace SullivanMeanLimit
def byFirst (q N : ℕ) : Finset ℕ :=
  (range N).filter (fun b => q < b ∧ q.Coprime b ∧ q ∣ N/b)
def rawPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range N) ×ˢ (range N)).filter
    (fun p => 1<p.1 ∧ p.1<p.2 ∧ (N/p.1)*(N/p.2)=N*(N/(Nat.lcm p.1 p.2)))

theorem count_decompose (N M : ℕ) (hNM : N≤M)
    (characterization : ∀ q b, 1 < q → q < b → b < N →
      ((N/q)*(N/b)=N*(N/(Nat.lcm q b)) ↔ q ∣ N ∧ q.Coprime b ∧ q ∣ N/b)) :
    (rawPairs N).card = ∑ i ∈ range M, if (i+2)∣N then (byFirst (i+2) N).card else 0 := by
  let F : ℕ → Finset ℕ := fun i => if (i+2)∣N then byFirst (i+2) N else ∅
  have H : (rawPairs N).card = ((range M).sigma F).card := by
    refine card_bij (fun p _ => (⟨p.1-2,p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨q,b⟩
      simp only [rawPairs,mem_filter,Finset.mem_product,mem_range] at hp
      have hq : 1 < q := hp.2.1
      have hb : q < b := hp.2.2.1
      have hq2 : q-2+2=q := by omega
      obtain ⟨hqd,hcop,hfloor⟩ := (characterization q b hq hb hp.1.2).1 hp.2.2.2
      simp only [mem_sigma,mem_range,F,hq2,hqd,ite_true,byFirst,mem_filter]
      exact ⟨by omega,hp.1.2,hb,hcop,hfloor⟩
    · intro p hp p' hp' he
      rcases p with ⟨q,b⟩
      rcases p' with ⟨q',b'⟩
      simp only [rawPairs,mem_filter,Finset.mem_product,mem_range] at hp hp'
      have h1 := congrArg Sigma.fst he
      have h2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
      simp only at h1 h2
      have hq : q=q' := by omega
      exact Prod.ext hq h2
    · intro p hp
      rcases p with ⟨i,b⟩
      simp only [mem_sigma,mem_range,F] at hp
      by_cases hd : (i+2)∣N
      · simp only [hd,ite_true] at hp
        simp only [byFirst,mem_filter,mem_range] at hp
        have hq : 1 < i+2 := by omega
        have hb : i+2 < b := hp.2.2.1
        have hbN : b < N := hp.2.1
        refine ⟨(i+2,b), ?_, ?_⟩
        · simp only [rawPairs,mem_filter,Finset.mem_product,mem_range]
          exact ⟨⟨by omega,hbN⟩,hq,hb,(characterization (i+2) b hq hb hbN).2 ⟨hd,hp.2.2.2⟩⟩
        · simp
      · simp [hd] at hp
  rw [H,card_sigma]
  apply sum_congr rfl
  intro i hi
  by_cases hd : (i+2)∣N <;> simp [F,hd]
end SullivanMeanLimit

namespace SullivanMeanLimit
noncomputable def countFunction (i k : ℕ) : ℝ :=
  ((byFirst (i+2) ((i+2)*(k+1))).card : ℝ) / ((i+2)*(k+1) : ℕ)

theorem sparse_count (i N : ℕ) (hN : 0 < N) :
    sparse countFunction i N =
      if (i+2)∣N then ((byFirst (i+2) N).card : ℝ) / N else 0 := by
  by_cases hd : (i+2)∣N
  · have H := Nat.div_mul_cancel hd
    have Hpos : 0<N/(i+2) := Nat.div_pos (Nat.le_of_dvd hN hd) (by omega)
    have H' : (i+2)*(N/(i+2)-1+1)=N := by
      rw [show N/(i+2)-1+1=N/(i+2) by omega,mul_comm,H]
    simp [sparse,hd,countFunction,H']
  · simp [sparse,hd]

theorem literal_average_eq (n : ℕ)
    (characterization : ∀ N q b, 1 < q → q < b → b < N →
      ((N/q)*(N/b)=N*(N/(Nat.lcm q b)) ↔ q ∣ N ∧ q.Coprime b ∧ q ∣ N/b)) :
    average countFunction n =
      (n : ℝ)⁻¹ * ∑ k ∈ range n, ((rawPairs (k+1)).card : ℝ) / (k+1 : ℕ) := by
  unfold average
  congr 1
  apply sum_congr rfl
  intro k hk
  have hn : k+1≤n := by simpa [mem_range,Nat.succ_le_iff] using hk
  have H := count_decompose (k+1) n hn (characterization (k+1))
  rw [H]
  simp_rw [sparse_count _ (k+1) (Nat.succ_pos k)]
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp
end SullivanMeanLimit
