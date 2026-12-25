module

public import problems.steinerberger_sphere_sequence.lean.SphereDigital

@[expose] public section


noncomputable section
namespace SphereSequence
open CubeCharts Set Metric

lemma delta_zero_third (m:ℕ) : ∃ a:ℤ, delta (2^m) 0=(a:ℚ)/3 := by
  refine ⟨((2^m)*2:ℕ)-(3:ℤ)*⌊(((2^m)*2:ℕ):ℚ)/3⌋,?_⟩
  unfold delta Int.fract
  push_cast
  ring

lemma foldedGrid_zero_lattice (m:ℕ) {x:ℚ} (h:foldedGrid (2^m) (delta (2^m) 0) x) :
    ∃ a:ℤ, x=(a:ℚ)/(3*((2^m:ℕ):ℚ)) := by
  obtain ⟨a,ha⟩:=delta_zero_third m
  obtain ⟨i,hi,hx|hx⟩:=h
  · refine ⟨(3:ℤ)*(i:ℤ)+a,?_⟩
    rw [hx,ha]; push_cast; ring
  · refine ⟨(3:ℤ)*(i:ℤ)+3-a,?_⟩
    rw [hx,ha]; push_cast; ring

lemma parameter_prefix_lattice (m k:ℕ) (hk:k<4^(m+1)) :
    (∃ a:ℤ, (parameterReal k).1=(a:ℝ)/(3*((2^m:ℕ):ℝ))) ∧
    (∃ b:ℤ, (parameterReal k).2=(b:ℝ)/(3*((2^m:ℕ):ℝ))) := by
  obtain ⟨h₁,h₂⟩:=(parameter_block 0 m (parameter k)).mp ⟨k,hk,by simp⟩
  simp only [raw_zero] at h₁ h₂
  obtain ⟨a,ha⟩:=foldedGrid_zero_lattice m h₁
  obtain ⟨b,hb⟩:=foldedGrid_zero_lattice m h₂
  exact ⟨⟨a,by change ((parameter k).1:ℝ)=_; exact_mod_cast ha⟩,⟨b,by change ((parameter k).2:ℝ)=_; exact_mod_cast hb⟩⟩

lemma lattice_margin {D x:ℝ} (hD:0<D) (hpos:0<x) (hlt:x<1) (hDint:∃ d:ℤ,D=d)
    (hlat:∃ a:ℤ,x=(a:ℝ)/D) : 1/D≤x ∧ x≤1-1/D := by
  obtain ⟨d,rfl⟩:=hDint
  obtain ⟨a,ha⟩:=hlat
  rw [ha] at hpos hlt ⊢
  have hap:0<(a:ℝ) := (div_pos_iff_of_pos_right hD).mp hpos
  -- direct division comparison gives the integer bounds
  have hap':(0:ℤ)<a := by exact_mod_cast hap
  have haD: (a:ℝ)<(d:ℝ) := by simpa using (div_lt_iff₀ hD).mp hlt
  have haD':a<d := by exact_mod_cast haD
  have h₁: (1:ℝ)≤a := by exact_mod_cast (show (1:ℤ)≤a by omega)
  have h₂: (a:ℝ)≤(d:ℝ)-1 := by exact_mod_cast (show a≤d-1 by omega)
  constructor
  · exact div_le_div_of_nonneg_right h₁ hD.le
  · apply (div_le_iff₀ hD).mpr
    convert h₂ using 1
    field_simp

lemma parameter_prefix_margin (m k:ℕ) (hk:k<4^(m+1)) :
    let t:=1/(3*((2^m:ℕ):ℝ))
    t≤(parameterReal k).1 ∧ (parameterReal k).1≤1-t ∧
      t≤(parameterReal k).2 ∧ (parameterReal k).2≤1-t := by
  have h := parameterReal_interior k
  obtain ⟨h₁,h₂⟩:=parameter_prefix_lattice m k hk
  have hD:∃ d:ℤ,(3*((2^m:ℕ):ℝ))=(d:ℝ) := ⟨3*((2^m:ℕ):ℤ),by push_cast;ring⟩
  exact ⟨(lattice_margin (by positivity) h.1 h.2.1 hD h₁).1,
    (lattice_margin (by positivity) h.1 h.2.1 hD h₁).2,
    (lattice_margin (by positivity) h.2.2.1 h.2.2.2 hD h₂).1,
    (lattice_margin (by positivity) h.2.2.1 h.2.2.2 hD h₂).2⟩

lemma lattice_separated {D x y:ℝ} (hD:0<D) (hneq:x≠y)
    (hx:∃ a:ℤ,x=(a:ℝ)/D) (hy:∃ b:ℤ,y=(b:ℝ)/D) : 1/D≤|x-y| := by
  obtain ⟨a,rfl⟩:=hx
  obtain ⟨b,rfl⟩:=hy
  have hn:a-b≠0 := by intro H; apply hneq; rw [sub_eq_zero.mp H]
  have h : (1:ℤ)≤|a-b| := Int.one_le_abs hn
  have h' :(1:ℝ)≤|(a:ℝ)-(b:ℝ)| := by exact_mod_cast h
  rw [←sub_div,abs_div,abs_of_pos hD]
  exact div_le_div_of_nonneg_right h' hD.le

lemma parameter_prefix_separation (m k l:ℕ) (hk:k<4^(m+1)) (hl:l<4^(m+1)) (hne:k≠l) :
    1/(3*((2^m:ℕ):ℝ)) ≤ ‖parameterReal k-parameterReal l‖ := by
  have H := parameter_prefix_lattice m k hk
  have H' := parameter_prefix_lattice m l hl
  rw [Prod.norm_def]
  by_cases h : (parameterReal k).1=(parameterReal l).1
  · have h₂ : (parameterReal k).2≠(parameterReal l).2 := by
      intro he; exact hne (parameterReal_injective (Prod.ext h he))
    exact (lattice_separated (by positivity) h₂ H.2 H'.2).trans (le_max_right _ _)
  · exact (lattice_separated (by positivity) h H.1 H'.1).trans (le_max_left _ _)

end SphereSequence
#print axioms SphereSequence.parameter_prefix_margin
#print axioms SphereSequence.parameter_prefix_separation
