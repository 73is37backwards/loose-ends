module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
@[expose] public section
namespace ErdosSarkozySharp
open Filter Real Finset
open scoped Topology BigOperators

noncomputable def primeCut (z:ℝ) : ℕ := ⌊exp (exp z)⌋₊

theorem ell_top : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem ell_strictMono {m n:ℕ} (hm:2≤m) (hmn:m<n) : ell m<ell n := by
  have hmR:(1:ℝ)<m := by exact_mod_cast (show 1<m by omega)
  exact Real.log_lt_log (Real.log_pos hmR) (Real.log_lt_log (by linarith : 0<(m:ℝ)) (by exact_mod_cast hmn))

theorem ell_inj {m n:ℕ} (hm:2≤m) (hn:2≤n) (h:ell m=ell n) : m=n := by
  rcases lt_trichotomy m n with h1|h1|h1
  · exact (ne_of_lt (ell_strictMono hm h1) h).elim
  · exact h1
  · exact (ne_of_gt (ell_strictMono hn h1) h).elim

theorem primeCut_ge_two {z:ℝ} (hz:0≤z) : 2≤primeCut z := by
  unfold primeCut
  apply Nat.le_floor
  have h := Real.add_one_le_exp (1:ℝ)
  have h' := Real.exp_le_exp.mpr (Real.one_le_exp_iff.mpr hz)
  exact_mod_cast h.trans h'

theorem primeCut_iff {p:ℕ} {z:ℝ} (hp:2≤p) (_hz:0≤z) : p≤primeCut z ↔ ell p≤z := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hp1 : 0<log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  unfold primeCut ell
  rw [Nat.le_floor_iff (by positivity)]
  constructor
  · intro h
    have H := Real.log_le_log hp0 h
    rw [Real.log_exp] at H
    have J := Real.log_le_log hp1 H
    simpa only [Real.log_exp] using J
  · intro h
    have H := Real.exp_le_exp.mpr h
    rw [Real.exp_log hp1] at H
    have J := Real.exp_le_exp.mpr H
    rw [Real.exp_log hp0] at J
    exact J

theorem ell_cut_error {z:ℝ} (hz:0≤z) :
    |ell (primeCut z)-z|≤log 2+|ell 2| := by
  let p:=primeCut z
  have hp0 : 2≤p := primeCut_ge_two hz
  have hU : ell p≤z := (primeCut_iff hp0 hz).mp le_rfl
  have hpR : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hZ : 2≤exp (exp z) := by
    have h := Real.add_one_le_exp 1
    have h' := Real.exp_le_exp.mpr (Real.one_le_exp_iff.mpr hz)
    linarith
  have hpL : exp (exp z)/2≤(p:ℝ) := by
    have J := Nat.lt_floor_add_one (a:=exp (exp z))
    change exp (exp z)<(p:ℝ)+1 at J
    linarith
  have hlogL : exp z-log 2≤log (p:ℝ) := by
    have H := Real.log_le_log (by positivity : 0<exp (exp z)/2) hpL
    simpa [Real.log_div,Real.log_exp] using H
  have hlogP : 0<log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have hl : ell (2:ℕ)≤ell p := by
    rcases hp0.eq_or_lt with he|he
    · rw [←he]
    · exact (ell_strictMono (by norm_num) he).le
  have hL : z-ell p≤log 2+|ell 2| := by
    by_cases h:2≤exp z
    · have h2 : log 2≤1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2) |>.trans_eq (by norm_num)
      have H : exp z/2≤log (p:ℝ) := by linarith
      have J := Real.log_le_log (by positivity : 0<exp z/2) H
      rw [Real.log_div (by positivity) (by norm_num),Real.log_exp] at J
      change z-log 2≤ell p at J
      linarith [abs_nonneg (ell 2)]
    · have H := Real.log_le_log (Real.exp_pos z) (le_of_not_ge h)
      rw [Real.log_exp] at H
      linarith [neg_abs_le (ell 2)]
  change |ell p-z|≤_
  rw [abs_of_nonpos (sub_nonpos.mpr hU)]
  linarith

theorem prime_cut_harmonic_uniform (hm:PublishedMertens) :
    ∃ C:ℝ,0≤C ∧ ∀ z:ℝ,0≤z→
      |∑ p∈(primeCut z).primesLE.filter (fun p=>3≤p), (1:ℝ)/p - z|≤C := by
  obtain ⟨C,hC,hM⟩ := hm.1
  refine ⟨C+log 2+|ell 2|+1,by positivity,?_⟩
  intro z hz
  have hp := primeCut_ge_two hz
  have hM' := hM _ hp
  have hcut := ell_cut_error hz
  let P := (primeCut z).primesLE
  have h2 : 2∈P := Nat.mem_primesLE.mpr ⟨hp,Nat.prime_two⟩
  have hEq : P.filter (fun p=>3≤p)=P.erase 2 := by
    ext p
    simp only [mem_filter,mem_erase]
    have H : p∈P→2≤p := fun h=>(Nat.mem_primesLE.mp h).2.two_le
    constructor
    · intro h; exact ⟨by omega,h.1⟩
    · intro h; exact ⟨h.2,by have := H h.2; omega⟩
  have hsum : ∑ p∈P.erase 2,(1:ℝ)/p = primeHarmonic (primeCut z)-1/2 := by
    have J := sum_erase_add P (fun p:ℕ=>(1:ℝ)/p) h2
    unfold primeHarmonic
    change _ = (∑ p∈P,(1:ℝ)/p)-1/2
    norm_num at J
    simp only [one_div]
    linarith
  rw [show (primeCut z).primesLE.filter (fun p=>3≤p)=P.erase 2 from hEq,hsum]
  exact abs_le.mpr ⟨by have H:=abs_le.mp hM'; have J:=abs_le.mp hcut; linarith,
    by have H:=abs_le.mp hM'; have J:=abs_le.mp hcut; linarith⟩

#print axioms prime_cut_harmonic_uniform
#print axioms primeCut_iff
end ErdosSarkozySharp
