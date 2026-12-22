module

public import problems.zelinsky_ancestor_density.lean.AsymWeight

@[expose] public section

open Real Nat Finset
namespace ZelinskyAncestor
theorem window_exists (t:ℕ) (l:ℝ) (ht:2≤t) (hl:2*(t:ℝ)^16≤l) :
    ∃ a b:ℕ, t^16≤a ∧ b-a≤t^12 ∧
      ∀ e:ℕ, ¬e+1∈Icc a b → (t:ℝ)^12/4≤|(e:ℝ)-l| := by
  let H := (t:ℝ)^12/4
  let a := ⌊l-H⌋₊
  let b := ⌊l+H+1⌋₊
  have htR : (2:ℝ)≤t := by exact_mod_cast ht
  have hHnon : 0≤H := by dsimp [H]; positivity
  have hpow : (t:ℝ)^12≤(t:ℝ)^16 := pow_le_pow_right₀ (by linarith) (by decide)
  have ht16 : 0≤(t:ℝ)^16 := by positivity
  have hlow : (t:ℝ)^16≤l-H := by dsimp [H]; linarith
  have hlnon : 0≤l-H := ht16.trans hlow
  have ha : t^16≤a := (Nat.le_floor_iff hlnon).2 (by exact_mod_cast hlow)
  have hlup : 0≤l+H+1 := by linarith
  have hwa : l-H < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hwb : (b:ℝ)≤l+H+1 := Nat.floor_le hlup
  have ht12 : (4:ℝ)≤(t:ℝ)^12 := by
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ (t:ℝ)^2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hwidth : b-a≤t^12 := by
    have hh : (b:ℝ)≤(a:ℝ)+(t:ℝ)^12 := by dsimp [H] at *; linarith
    have hh' : b≤a+t^12 := by exact_mod_cast hh
    omega
  refine ⟨a,b,ha,hwidth,?_⟩
  intro e he
  by_contra hn
  have hh : |(e:ℝ)-l| < H := lt_of_not_ge hn
  have h1 := (abs_lt.mp hh).1
  have h2 := (abs_lt.mp hh).2
  apply he
  apply mem_Icc.mpr
  constructor
  · have hh' : (a:ℝ)≤e+1 := (Nat.floor_le hlnon).trans (by linarith)
    exact_mod_cast hh'
  · apply (Nat.le_floor_iff hlup).2
    push_cast
    linarith

theorem weighted_total_scale (t N : ℕ) (l K : ℝ) (ht : 2≤t)
    (hl : 2*(t:ℝ)^16≤l) (hK : l≤K*(t:ℝ)^16) (hKpos : 0 < K)
    (d s : ℕ→ℕ) (hdec : ∀ e, 0 < d e ∧ e+1=d e*(s e)^2) :
    ∑ e∈range N, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤
      (3+36*(64*K)^3)/(t:ℝ)^18 := by
  obtain ⟨a,b,ha,hab,hwindow⟩ := window_exists t l ht hl
  exact weighted_total t a b N l K ht ha hab (by linarith [show 0≤(t:ℝ)^16 by positivity]) hK hKpos hwindow d s hdec
#print axioms weighted_total_scale
end ZelinskyAncestor
