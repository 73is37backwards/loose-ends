module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FourierEnergy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter Finset Set
namespace Occupancy
noncomputable section
open ErdosHall

/-- All constants needed for the cutoff grid and integrable Fourier tail. -/
structure EnergyParameters (M ε : ℝ) where
  α : ℝ
  α' : ℝ
  δ : ℝ
  J : ℕ
  hα : 0≤α
  hα' : α<α'
  hβ : 1<α*Real.log 3
  hδ : 0<δ
  hδ1 : δ<1
  hJcut : α≤(α'-α)*(J:ℝ)
  hJ1 : 2*M≤(J:ℝ)
  hJ2 : (1-δ)*M≤(1-δ-α')*(J:ℝ)
  hgap : 0≤1-δ-α'
  htail : (Real.exp (-(δ^2/4)))^J/(1-Real.exp (-(δ^2/4)))≤ε/2

theorem energy_parameters_exist (M ε : ℝ) (_hM:0≤M) (hε:0<ε) :
    Nonempty (EnergyParameters M ε) := by
  have hlog : 1<Real.log 3 := by
    rw [←Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) Real.exp_one_lt_three
  let α := (1+(Real.log 3)⁻¹)/2
  let α' := (1+α)/2
  let δ := (1-α')/2
  have hlog0 : 0<Real.log 3 := by linarith
  have hlogInv : (Real.log 3)⁻¹<1 := inv_lt_one_iff₀.mpr (Or.inr hlog)
  have hα : 0≤α := by dsimp [α]; positivity
  have hα1 : α<1 := by dsimp [α]; linarith
  have hα' : α<α' := by dsimp [α']; linarith
  have hα'1 : α'<1 := by dsimp [α']; linarith
  have hβ : 1<α*Real.log 3 := by
    dsimp [α]
    rw [div_mul_eq_mul_div,add_mul,inv_mul_cancel₀ hlog0.ne']
    linarith
  have hδ:0<δ := by dsimp [δ]; linarith
  have hδ1:δ<1 := by dsimp [δ]; linarith
  have hgap:0<1-δ-α' := by dsimp [δ]; linarith
  obtain ⟨J₀,hJ₀⟩ := exists_nat_ge (max (2*M) (max (α/(α'-α)) ((1-δ)*M/(1-δ-α'))))
  let ρ := Real.exp (-(δ^2/4))
  have hρ0 : 0≤ρ := Real.exp_nonneg _
  have hρ1 : ρ<1 := by
    dsimp [ρ]
    rw [←Real.exp_zero,Real.exp_lt_exp]
    nlinarith [sq_pos_of_pos hδ]
  have hlim : Tendsto (fun n:ℕ=>ρ^n/(1-ρ)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).div_const (1-ρ)
  obtain ⟨J₁,hJ₁⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε/2) (by linarith))
  let J := max J₀ J₁
  have hj : (J₀:ℝ)≤(J:ℝ) := by exact_mod_cast le_max_left J₀ J₁
  have hJmax := hJ₀.trans hj
  have htail : ρ^J/(1-ρ)≤ε/2 := (hJ₁ J (le_max_right _ _)).le
  refine ⟨⟨α,α',δ,J,hα,hα',hβ,hδ,hδ1,?_,?_,?_,hgap.le,htail⟩⟩
  · exact (div_le_iff₀ (by linarith : 0<α'-α)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hJmax)) |>.trans_eq (mul_comm _ _)
  · exact (le_max_left _ _).trans hJmax
  · exact (div_le_iff₀ hgap).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hJmax)) |>.trans_eq (mul_comm _ _)

def energyCut {M ε:ℝ} (p:EnergyParameters M ε) : ℝ := Real.exp ((p.J:ℝ)+1)
def energyC0 (H T : ℝ) : ℝ := max 0 (Real.log (T*H))
def energyK {M ε:ℝ} (p:EnergyParameters M ε) (H T C:ℝ) : ℝ :=
  Real.exp (p.α*Real.log 3*energyC0 H T+2*C)
def energyConstant {M ε:ℝ} (p:EnergyParameters M ε) (H T C:ℝ) : ℝ :=
  2*(energyCut p+energyK p H T C/(p.α*Real.log 3-1))/ε

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem uniform_energy_bad (B : Ω→ι→Bool) (q ell : ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀i,0≤q i) (hq1:∀i,q i≤1)
    (hChernoff:ChernoffLower B q ell)
    (H T M C ε t : ℝ) (hH:0<H) (hT:0<T) (hM:0≤M) (hε:0<ε) (ht:0<t)
    (p:EnergyParameters M ε)
    (hlargeH:H*energyCut p≤t) (hlargeT:energyCut p/t≤T)
    (hmean:∀j∈gridIndices t H p.J,|meanAbove q ell (gridCut t j)-(j:ℝ)|≤M)
    (hcos:∀θ,0<θ→θ≤T→max H θ⁻¹≤t→
      cosineSum q ell (max H θ⁻¹) θ≤C ∧ cosineSum q ell (max H θ⁻¹) (2*θ)≤C) :
    eventProb (univ.filter (fun ω=>energyConstant p H T C/t<halfEnergy B ell ω T))≤ε := by
  let E := gridGood B ell t H p.α' p.J
  have hbad : eventProb (univ\E)≤ε/2 :=
    (grid_bad_geometric B q ell t H p.α' M p.δ p.J hChernoff p.hδ p.hδ1 hM p.hJ1 p.hJ2 p.hgap hmean).trans p.htail
  have hA : 1≤energyCut p := by
    unfold energyCut
    rw [←Real.exp_zero,Real.exp_le_exp]
    positivity
  have hK : 0≤energyK p H T C := Real.exp_nonneg _
  have hhigh : ∀θ∈Icc (energyCut p/t) T,
      maskedMean B ell E θ≤energyK p H T C*(θ*t)^(-(p.α*Real.log 3)) := by
    intro θ hθ
    have hθ0 : 0<θ := (div_pos (by linarith) ht).trans_le hθ.1
    have hcut : energyCut p≤θ*t := (div_le_iff₀ ht).mp hθ.1
    have hcut' : 1≤θ*t := hA.trans hcut
    have hHle : H≤t := by nlinarith [mul_le_mul_of_nonneg_left hA hH.le]
    have hθle : θ⁻¹≤t := by
      rw [←one_div]
      exact (div_le_iff₀ hθ0).mpr (by simpa [mul_comm] using hcut')
    have hcos' := hcos θ hθ0 hθ.2 (max_le hHle hθle)
    exact masked_char_expect B q ell hprod hq0 hq1 E (max H θ⁻¹) θ t p.α
      (energyC0 H T) C hθ0 ht p.hα hcos'.1 hcos'.2
      (fun ω hω=>grid_good_all_cuts B ell t H T p.α p.α' (energyC0 H T) p.J ω
        ht hH hT p.hα p.hα' p.hJcut hlargeH (le_max_left _ _) (le_max_right _ _)
        hω θ hθ.1 hθ.2)
  have hc := masked_energy_bound B ell E (energyK p H T C) (p.α*Real.log 3)
    t (energyCut p) T hK p.hβ ht hA hlargeT hhigh
  let D := energyCut p+energyK p H T C/(p.α*Real.log 3-1)
  have hD : 0<D := by
    dsimp [D]
    have h := div_nonneg hK (by linarith [p.hβ] : 0≤p.α*Real.log 3-1)
    linarith
  have Hbad := energy_bad_probability B ell E T D t ε hT.le hD ht hε hbad hc
  have he : energyConstant p H T C/t=2*D/(ε*t) := by
    unfold energyConstant D
    ring
  simpa only [he] using Hbad

#print axioms energy_parameters_exist
#print axioms uniform_energy_bad

end
end Occupancy

