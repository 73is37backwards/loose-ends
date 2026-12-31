module
public import problems.erdos_0983.lean.Biclique
public import problems.erdos_0983.lean.FiniteUpper

@[expose] public section

open scoped BigOperators
namespace Erdos983Intermediate.Rectangular

variable {α β : Type*}

private theorem rectangular_neighbor_subsets (L : Finset α) (R : Finset β)
    (E : α → β → Prop) [DecidableRel E] (a : ℕ) :
    ∑ y ∈ R, ((L.filter (fun x => E x y)).card.choose a) =
      ∑ S ∈ L.powersetCard a, (R.filter (fun y => ∀ x ∈ S, E x y)).card := by
  classical
  have hf (y : β) : (L.filter (fun x => E x y)).powersetCard a =
      (L.powersetCard a).filter (fun S => ∀ x ∈ S, E x y) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨⟨fun x hx => (hs hx).1, hc⟩, fun x hx => (hs hx).2⟩
    · rintro ⟨⟨hs, hc⟩, he⟩
      exact ⟨fun x hx => ⟨hs hx, he x hx⟩, hc⟩
  simp_rw [← Finset.card_powersetCard, hf, Finset.card_filter]
  rw [Finset.sum_comm]

/-- A finite elementary common-neighbor counting criterion. `d*N+M*G ≤ edges`
ensures at least `G` right vertices have at least `d` neighbors. -/
theorem exists_rectangular_biclique_of_count (L : Finset α) (R : Finset β)
    (E : α → β → Prop) [DecidableRel E]
    (a b d G : ℕ) (hL : 0 < L.card)
    (hdensity : d * R.card + L.card * G ≤ ∑ y ∈ R, (L.filter (fun x => E x y)).card)
    (hchoose : (b-1) * L.card.choose a < G * d.choose a) :
    ∃ S : Finset α, S ⊆ L ∧ S.card = a ∧
      ∃ T : Finset β, T ⊆ R ∧ T.card = b ∧ ∀ x ∈ S, ∀ y ∈ T, E x y := by
  classical
  let H := R.filter (fun y => d ≤ (L.filter (fun x => E x y)).card)
  have hsum : ∑ y ∈ R, (L.filter (fun x => E x y)).card ≤
      d * R.card + L.card * H.card := by
    calc
      _ ≤ ∑ y ∈ R, (d + if d ≤ (L.filter (fun x => E x y)).card then L.card else 0) := by
        apply Finset.sum_le_sum
        intro y hy
        split_ifs with hdeg
        · have := Finset.card_filter_le L (fun x => E x y)
          omega
        · omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [H, Nat.mul_comm]
  have hG : G ≤ H.card := by
    have hh := le_trans hdensity hsum
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hh) hL
  have hlower : G * d.choose a ≤ ∑ y ∈ R, (L.filter (fun x => E x y)).card.choose a := by
    calc
      _ ≤ H.card * d.choose a := Nat.mul_le_mul_right _ hG
      _ = ∑ _y ∈ H, d.choose a := by simp
      _ ≤ ∑ y ∈ H, (L.filter (fun x => E x y)).card.choose a := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.choose_le_choose a (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y ∈ R, (L.filter (fun x => E x y)).card.choose a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        simp
  by_contra hn
  have hupper : ∑ S ∈ L.powersetCard a, (R.filter (fun y => ∀ x ∈ S, E x y)).card ≤
      (b-1) * L.card.choose a := by
    calc
      _ ≤ ∑ _S ∈ L.powersetCard a, (b-1) := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hS
        by_contra! hbig
        have hle : b ≤ (R.filter (fun y => ∀ x ∈ S, E x y)).card := by omega
        obtain ⟨T, ht, hTc⟩ := Finset.exists_subset_card_eq hle
        have hTR := ht.trans (Finset.filter_subset _ _)
        have hE : ∀ x ∈ S, ∀ y ∈ T, E x y := by
          intro x hx y hy
          exact (Finset.mem_filter.mp (ht hy)).2 x hx
        exact hn ⟨S, hs, hc, T, hTR, hTc, hE⟩
      _ = _ := by simp [Nat.mul_comm]
  rw [rectangular_neighbor_subsets L R E a] at hlower
  omega

/-- Binomial threshold follows from a simpler bound involving powers. -/
theorem rectangular_choose_threshold_of_power (M G d a b : ℕ)
    (H : (b-1) * M^a < G * (d+1-a)^a) :
    (b-1) * M.choose a < G * d.choose a := by
  have hm := Nat.descFactorial_le_pow M a
  have hd := Nat.pow_sub_le_descFactorial d a
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hm hd
  have H' : (b-1) * (a.factorial * M.choose a) < G * (a.factorial * d.choose a) :=
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) (lt_of_lt_of_le H (Nat.mul_le_mul_left _ hd)))
  have H'' : a.factorial * ((b-1) * M.choose a) < a.factorial * (G * d.choose a) := by
    simpa only [Nat.mul_left_comm] using H'
  exact Nat.lt_of_mul_lt_mul_left H''

/-- An integral version of the elementary dense-cell threshold. -/
theorem rectangular_density_gate {D M N E a b : ℕ} (hD : 0 < D) (ha : 0 < a) (_hb : 0 < b)
    (hM : 8*D*a ≤ M)
    (hN : 4*D*((b-1)*(8*D)^a+1) ≤ N)
    (he : M*N ≤ D*E) :
    ∃ d G : ℕ, d*N+M*G ≤ E ∧ (b-1)*M^a < G*(d+1-a)^a := by
  let d := M/(4*D)
  let G := N/(4*D)
  have h4 : 0 < 4*D := by omega
  have hd : 4*D*d ≤ M := by
    simpa [d, Nat.mul_comm] using Nat.div_mul_le_self M (4*D)
  have hG : 4*D*G ≤ N := by
    simpa [G, Nat.mul_comm] using Nat.div_mul_le_self N (4*D)
  have hd2 : 2*a ≤ d := by
    apply (Nat.le_div_iff_mul_le h4).2
    simpa [d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hM
  have hG2 : (b-1)*(8*D)^a+1 ≤ G := by
    apply (Nat.le_div_iff_mul_le h4).2
    simpa [G, Nat.mul_comm] using hN
  have hdivlt : M < 4*D*(d+1) := by
    have H := Nat.mod_add_div M (4*D)
    have H' := Nat.mod_lt M h4
    dsimp [d]
    nlinarith
  have hbridge : M ≤ 8*D*(d+1-a) := by
    have H : d+1 ≤ 2*(d+1-a) := by omega
    have H' := Nat.mul_le_mul_left (4*D) H
    nlinarith
  have hmPow := Nat.pow_le_pow_left hbridge a
  have hsmall : D*(d*N+M*G) ≤ M*N := by
    have H := Nat.mul_le_mul_right N hd
    have J := Nat.mul_le_mul_right M hG
    nlinarith
  refine ⟨d,G,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_left (hsmall.trans he) hD
  · have H : (b-1)*M^a ≤ (b-1)*((8*D)*(d+1-a))^a :=
      Nat.mul_le_mul_left (b-1) hmPow
    rw [mul_pow] at H
    have hpos : 0 < (d+1-a)^a := pow_pos (by omega) _
    have J := Nat.mul_lt_mul_of_pos_right (show (b-1)*(8*D)^a < G by omega) hpos
    exact H.trans_lt (by simpa [Nat.mul_assoc] using J)


/-- The asymmetric dense-cell criterion gives a rectangle of arbitrary
positive side lengths, with complexity exponential only in the first. -/
theorem exists_rectangular_biclique_of_density (L : Finset α) (R : Finset β)
    (E : α → β → Prop) [DecidableRel E] (D a b : ℕ)
    (hD : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (hM : 8*D*a ≤ L.card)
    (hN : 4*D*((b-1)*(8*D)^a+1) ≤ R.card)
    (he : L.card*R.card ≤ D*(∑ y ∈ R, (L.filter (fun x => E x y)).card)) :
    ∃ S : Finset α, S ⊆ L ∧ S.card = a ∧
      ∃ T : Finset β, T ⊆ R ∧ T.card = b ∧ ∀ x ∈ S, ∀ y ∈ T, E x y := by
  obtain ⟨d,G,hd,hpow⟩ := rectangular_density_gate hD ha hb hM hN he
  have hL : 0 < L.card := (by positivity : 0 < 8*D*a).trans_le hM
  exact exists_rectangular_biclique_of_count L R E a b d G hL hd
    (rectangular_choose_threshold_of_power L.card G d a b hpow)

end Erdos983Intermediate.Rectangular
