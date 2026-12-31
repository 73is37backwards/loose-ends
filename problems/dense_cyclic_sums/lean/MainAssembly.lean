module
public import problems.dense_cyclic_sums.lean.NearFullDensity
public import problems.dense_cyclic_sums.lean.SlackMatching
public import problems.dense_cyclic_sums.lean.CyclicCharge
public import problems.dense_cyclic_sums.lean.StatementBridge

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

/-- The uniform output of the explicit near-full absorber construction. -/
def UniformNearfullAbsorption (ε α : ℝ) : Prop :=
  ∃ δ ξ : ℝ, 0<δ ∧ 0<ξ ∧ ∃ N : ℕ,
    ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] (I : DenseInstance G C), N≤Fintype.card G →
    Fintype.card C≤Fintype.card G → I.X.card=I.Y.card → I.X.card=I.Z.card →
    (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card →
    (1-δ)*(Fintype.card G:ℝ)≤I.Y.card → (1-δ)*(Fintype.card G:ℝ)≤I.Z.card →
    ∃ A,UniversalAbsorber I A α ξ

/-- Increasing the support margin or absorber budget cannot destroy the
uniform absorber guarantee. This allows constructions to use small fixed
parameter ranges without changing the universal statement. -/
theorem UniformNearfullAbsorption.mono {ε ε' α α' : ℝ}
    (H : UniformNearfullAbsorption ε α) (he : ε≤ε') (ha : α≤α') :
    UniformNearfullAbsorption ε' α' := by
  obtain ⟨δ,ξ,hδ,hξ,N,hN⟩ := H
  refine ⟨δ,ξ,hδ,hξ,N,?_⟩
  intro G C _ _ _ _ _ I hn hc hXY hXZ hs hy hz
  have hnR : 0≤(Fintype.card G:ℝ) := by positivity
  have hs' : (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card :=
    (mul_le_mul_of_nonneg_right (by linarith : 1/2+ε≤1/2+ε') hnR).trans hs
  obtain ⟨A,hA⟩ := hN I hn hc hXY hXZ hs' hy hz
  exact ⟨A,hA.perfect,hA.small.trans (mul_le_mul_of_nonneg_right ha hnR),hA.absorbs⟩

theorem uniform_absorption_of_small_parameters
    (H : ∀ ε α : ℝ, 0<ε → ε≤1/100 → 0<α → α≤1/100 →
       UniformNearfullAbsorption ε α)
    {ε α : ℝ} (he : 0<ε) (ha : 0<α) : UniformNearfullAbsorption ε α := by
  let e := min ε (1/100)
  let a := min α (1/100)
  exact (H e a (lt_min he (by norm_num)) (min_le_right _ _)
    (lt_min ha (by norm_num)) (min_le_right _ _)).mono (min_le_left _ _) (min_le_left _ _)

/-- Uniform charge-compatible matching with near-full second and third parts. -/
def NearfullSolver (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
    ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
    [AddCommGroup G] (I : DenseInstance G C), N≤Fintype.card G →
    Fintype.card C≤Fintype.card G → I.X.card=I.Y.card → I.X.card=I.Z.card →
    I.charge=0 → (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card →
    (1-δ)*(Fintype.card G:ℝ)≤I.Z.card →
    ∃ M,M⊆I.edges ∧ IsMatching M ∧ M.card=I.X.card

theorem nearfull_solver_of_construction {ε : ℝ} (hε : 0<ε)
    (hNear : ∀ e ξ : ℝ, 0<e → 0<ξ → NearPerfectDensity e ξ)
    (hConstruct : UniformNearfullAbsorption ε (ε/8)) : NearfullSolver ε := by
  obtain ⟨δ₀,ξ,hδ₀,hξ,N₀,hN₀⟩ := hConstruct
  let δ : ℝ := min δ₀ (ε/8)
  have hδ : 0<δ := lt_min hδ₀ (by positivity)
  have hδle : δ≤ε/8 := min_le_right _ _
  obtain ⟨N,hN⟩ := nearfull_of_absorber hε (α:=ε/8) (δ:=δ) (ξ:=ξ)
    (by linarith) (by linarith) (hNear (ε/2) ξ (by positivity) hξ)
  refine ⟨δ,hδ,max N N₀,?_⟩
  intro G C _ _ _ _ _ I hn hc hXY hXZ hcharge hs hz
  have hnR : 0≤(Fintype.card G:ℝ) := by positivity
  have hz₀ : (1-δ₀)*(Fintype.card G:ℝ)≤I.Z.card :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ₀ (ε/8)) 1) hnR).trans hz
  have hy₀ : (1-δ₀)*(Fintype.card G:ℝ)≤I.Y.card := by rwa [←hXY,hXZ]
  have hA := hN₀ I ((le_max_right _ _).trans hn) hc hXY hXZ hs hy₀ hz₀
  exact hN I ((le_max_left _ _).trans hn) hc hXY hXZ hcharge hs hz hA

/-- The two regimes give precisely the source conjecture; no output set is
prescribed in the source. In the near-full regime we first choose a charge-
compatible set of the correct cardinality using `exists_charge_set`. -/
theorem conjecture813_of_solvers (hprob : GlobalMcDiarmid)
    (hNear : ∀ ε ξ : ℝ, 0<ε → 0<ξ → NearPerfectDensity ε ξ)
    (hFull : ∀ ε : ℝ, 0<ε → NearfullSolver ε) : Conjecture813 := by
  intro ε hε
  obtain ⟨δ,hδ,N₀,hN₀⟩ := hFull ε hε
  obtain ⟨N₁,hN₁⟩ := slack_matching hprob hNear hε hδ
  refine ⟨max N₀ N₁,?_⟩
  intro n hn k hk hkn x Y hy hs
  have : NeZero n := ⟨by omega⟩
  have hcard : Fintype.card (ZMod n)=n := ZMod.card n
  have hc : Fintype.card (Fin k)≤Fintype.card (ZMod n) := by simp [hcard]; omega
  by_cases hslack : (k:ℝ)≤(1-δ)*(n:ℝ)
  · let I : DenseInstance (ZMod n) (Fin k) := ⟨x,univ,Y,univ⟩
    have hXY : I.X.card=I.Y.card := by simp [I,hy]
    have hsI : (1/2+ε)*(Fintype.card (ZMod n):ℝ)≤I.support.card := by
      simpa [I,DenseInstance.support,hcard] using hs
    obtain ⟨M,hM,hm,hsize⟩ := hN₁ I (by rw [hcard]; exact (le_max_right _ _).trans hn)
      hc rfl hXY hsI (by simpa [I,hy,hcard] using hslack)
    have hsize' : M.card=Fintype.card (Fin k) := by simpa [I] using hsize
    exact full_matching_orders I rfl (by simp [I,hy]) M hM hm hsize'
  · obtain ⟨Z,hZ,hcharge⟩ := exists_charge_set n k hk hkn
      ((∑ i : Fin k, x i)+(∑ y ∈ Y, y))
    let I : DenseInstance (ZMod n) (Fin k) := ⟨x,univ,Y,Z⟩
    have hXY : I.X.card=I.Y.card := by simp [I,hy]
    have hXZ : I.X.card=I.Z.card := by simp [I,hZ]
    have hch : I.charge=0 := by simp [I,DenseInstance.charge,hcharge]
    have hsI : (1/2+ε)*(Fintype.card (ZMod n):ℝ)≤I.support.card := by
      simpa [I,DenseInstance.support,hcard] using hs
    have hz : (1-δ)*(Fintype.card (ZMod n):ℝ)≤I.Z.card := by
      simpa [I,hZ,hcard] using (le_of_lt (lt_of_not_ge hslack))
    obtain ⟨M,hM,hm,hsize⟩ := hN₀ I (by rw [hcard]; exact (le_max_left _ _).trans hn)
      hc hXY hXZ hch hsI hz
    have hsize' : M.card=Fintype.card (Fin k) := by simpa [I] using hsize
    exact full_matching_orders I rfl (by simp [I,hy]) M hM hm hsize'

/-- Compose the two proved mechanisms. The rounding and construction
arguments are supplied by their respective modules in the final theorem. -/
theorem conjecture813_from_construction (hprob : GlobalMcDiarmid)
    (hNear : ∀ ε ξ : ℝ, 0<ε → 0<ξ → NearPerfectDensity ε ξ)
    (hConstruct : ∀ ε : ℝ, 0<ε → UniformNearfullAbsorption ε (ε/8)) : Conjecture813 :=
  conjecture813_of_solvers hprob hNear fun ε hε =>
    nearfull_solver_of_construction hε hNear (hConstruct ε hε)

end DenseCyclicSums
