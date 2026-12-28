module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSScale
@[expose] public section
namespace LSZTightCycles.GeneralCycle
set_option maxRecDepth 8192

theorem fs_scale_strong_width (b i : ℕ) (hb : 512≤b) :
    3*2^(b+3)≤fsScale b i := by
  have H := fs_R_large b hb
  have HP : (2:ℕ)^(b+3)=8*2^b := by rw [pow_add]; norm_num; omega
  rw [HP]
  have HI : 1≤(4:ℕ)^i := Nat.one_le_pow _ _ (by norm_num)
  unfold fsScale
  nlinarith

theorem fs_scale_separated (b i j : ℕ) (hij : i<j) :
    4*fsScale b i≤fsScale b j := by
  have H : (4:ℕ)^(i+1)≤4^j := Nat.pow_le_pow_right (by norm_num) hij
  rw [pow_succ] at H
  unfold fsScale
  nlinarith

theorem fs_scale_even (b i : ℕ) (hb : 512≤b) : Even (fsScale b i) := by
  have h : 0<2*b := by omega
  unfold fsScale fsR
  rw [show 2*b=(2*b-1)+1 by omega,pow_succ]
  refine ⟨4^i*2^(2*b-1),?_⟩
  ring

def fsScaleHit (b k i x : ℕ) : Prop :=
  ∃ t s : ℕ, fsScale b i≤t ∧ t≤fsScale b i+2^(b+3) ∧ Even t ∧
    t/2≤ s ∧ s<3*t/2 ∧ (x=k-s ∨ x=1+s)

theorem fs_scale_hit_unique {b k i j x : ℕ} (hs : fsSlab b k)
    (hi : i≤12) (hj : j≤12)
    (hix : fsScaleHit b k i x) (hjx : fsScaleHit b k j x) :
    i=j := by
  obtain ⟨t,s,ht0,ht1,hte,hs0,hs1,hx⟩ := hix
  obtain ⟨u,v,hu0,hu1,hue,hv0,hv1,hy⟩ := hjx
  have htcap := fs_scale_interval_upper b i t hs.1 hi ht1
  have hucap := fs_scale_interval_upper b j u hs.1 hj hu1
  have htK := fs_large_t_small hs htcap
  have huK := fs_large_t_small hs hucap
  have hk := fs_k_large hs
  have htt := Nat.two_mul_div_two_of_even hte
  have huu := Nat.two_mul_div_two_of_even hue
  have hsw := fs_scale_strong_width b i hs.1
  have hvw := fs_scale_strong_width b j hs.1
  have hslt : 2*s<4*fsScale b i := by omega
  have hvlt : 2*v<4*fsScale b j := by omega
  have hsge : fsScale b i≤2*s := by omega
  have hvge : fsScale b j≤2*v := by omega
  have hsame : s=v → i=j := by
    intro he
    rcases lt_trichotomy i j with hij|hij|hij
    · have H := fs_scale_separated b i j hij
      omega
    · exact hij
    · have H := fs_scale_separated b j i hij
      omega
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · apply hsame; omega
  · omega
  · omega
  · apply hsame; omega

theorem fs_scale_no_tiny {b k : ℕ} (hs : fsSlab b k)
    (tiny : Finset ℕ) (htiny : tiny.card≤12) :
    ∃ i≤12,∀ x∈tiny, ¬fsScaleHit b k i x := by
  classical
  by_contra! h
  have H : ∀ i : Fin 13,∃ x, x∈tiny ∧ fsScaleHit b k i x := by
    intro i
    exact h i (by have H := i.isLt; omega)
  choose f hf hHit using H
  let F : Fin 13 → ↥tiny := fun i => ⟨f i,hf i⟩
  have hF : Function.Injective F := by
    intro i j hij
    apply Fin.ext
    have he : f i=f j := congrArg Subtype.val hij
    have hj := hHit j
    rw [←he] at hj
    exact fs_scale_hit_unique hs (by have H := i.isLt; omega) (by have H := j.isLt; omega) (hHit i) hj
  have HC := Fintype.card_le_of_injective F hF
  simp at HC
  omega

theorem fs_scale_choice {b k : ℕ} (hs : fsSlab b k)
    (S tiny : Finset ℕ) (hS : S.card≤2^b) (htiny : tiny.card≤12) :
    ∃ t, 2≤t ∧ Even t ∧ t≤2^(2*b+25) ∧
      3*t/2+1∉S ∧ k-3*t/2∉S ∧
      ∀ s, t/2≤ s → s<3*t/2 → k-s∉tiny ∧ 1+s∉tiny := by
  classical
  obtain ⟨i,hi,htiny'⟩ := fs_scale_no_tiny hs tiny htiny
  let Q : ℕ := 2^(b+2)
  let t : Fin Q → ℕ := fun z => fsScale b i+2*z
  have ht0 : ∀ z, fsScale b i≤t z := by intro z; dsimp [t]; omega
  have ht1 : ∀ z, t z≤fsScale b i+2^(b+3) := by
    intro z
    have hz := z.isLt
    have H : (2:ℕ)^(b+3)=2*Q := by
      unfold Q
      rw [show b+3=b+2+1 by omega,pow_succ]
      omega
    rw [H]
    dsimp [t]
    omega
  have hte : ∀ z, Even (t z) := fun z => (fs_scale_even b i hs.1).add (even_two_mul (z:ℕ))
  have htcap : ∀ z, t z≤2^(2*b+25) := fun z => fs_scale_interval_upper b i _ hs.1 hi (ht1 z)
  have htK : ∀ z, 6*t z<k := fun z => fs_large_t_small hs (htcap z)
  have hlarge : ∀ z, 2≤t z := by
    intro z
    have H := fs_scale_width b i hs.1
    have H' : (2:ℕ)^1≤2^(b+3) := fs_nat_pow_le _ _ (by omega)
    exact (by norm_num : 2≤2^1).trans (H'.trans (H.trans (ht0 z)))
  have he : ∃ z, 3*t z/2+1∉S ∧ k-3*t z/2∉S := by
    by_contra! h
    let F : Fin Q → ↥S × Bool := fun z =>
      if hz : 3*t z/2+1∈S then (⟨3*t z/2+1,hz⟩,true)
      else (⟨k-3*t z/2,h z hz⟩,false)
    have hF : Function.Injective F := by
      intro z w he
      by_cases hz : 3*t z/2+1∈S <;> by_cases hw : 3*t w/2+1∈S
      · have he' : 3*t z/2+1=3*t w/2+1 := by simpa [F,hz,hw] using congrArg (fun x : ↥S × Bool => x.1.val) he
        apply Fin.ext
        dsimp [t] at he'
        omega
      · have he' := congrArg Prod.snd he
        simp [F,hz,hw] at he'
      · have he' := congrArg Prod.snd he
        simp [F,hz,hw] at he'
      · have he' : k-3*t z/2=k-3*t w/2 := by simpa [F,hz,hw] using congrArg (fun x : ↥S × Bool => x.1.val) he
        have hzK := htK z
        have hwK := htK w
        apply Fin.ext
        dsimp [t] at he' hzK hwK
        omega
    have HC := Fintype.card_le_of_injective F hF
    simp [Q, Fintype.card_prod] at HC
    rw [pow_add] at HC
    norm_num at HC
    have HP : (0:ℕ)<2^b := by positivity
    omega
  obtain ⟨z,hz1,hz2⟩ := he
  refine ⟨t z,hlarge z,hte z,htcap z,hz1,hz2,?_⟩
  intro s hs0 hs1
  constructor
  · intro hm
    exact htiny' (k-s) hm ⟨t z,s,ht0 z,ht1 z,hte z,hs0,hs1,Or.inl rfl⟩
  · intro hm
    exact htiny' (1+s) hm ⟨t z,s,ht0 z,ht1 z,hte z,hs0,hs1,Or.inr rfl⟩

end LSZTightCycles.GeneralCycle
