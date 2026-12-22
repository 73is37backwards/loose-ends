module

public import problems.lev_ap_covering.lean.QuotientBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace LevCover

noncomputable section

def spanCovers {p : ℕ} (A : Finset (ZMod p)) (l : ℕ) : Prop :=
  ∃ b δ : ZMod p, δ ≠ 0 ∧ ∀ a ∈ A, ∃ k : ℕ, k ≤ l ∧ a=b+δ*(k:ZMod p)

theorem allSpan {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    spanCovers A (p-1) := by
  refine ⟨0,1,one_ne_zero,?_⟩
  intro a _ha
  have hp := a.val_lt
  exact ⟨a.val,by omega,by simp⟩

theorem spanExists (p n : ℕ) [Fact p.Prime] :
    ∃ l : ℕ, ∀ A : Finset (ZMod p), A.card=n → spanCovers A l :=
  ⟨p-1,fun A _ => allSpan A⟩

def worstSpan (p n : ℕ) [Fact p.Prime] : ℕ := by
  classical
  exact Nat.find (spanExists p n)

theorem worstSpan_spec (p n : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (h : A.card=n) :
    spanCovers A (worstSpan p n) := by
  classical
  exact Nat.find_spec (spanExists p n) A h

theorem worstSpan_min (p n l : ℕ) [Fact p.Prime]
    (h : ∀ A : Finset (ZMod p), A.card=n → spanCovers A l) :
    worstSpan p n ≤ l := by
  classical
  exact Nat.find_min' (spanExists p n) h

theorem worstSpan_two (p : ℕ) [Fact p.Prime] : worstSpan p 2 = 1 := by
  classical
  have hup : worstSpan p 2 ≤ 1 := by
    apply worstSpan_min
    intro A hA
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hA
    refine ⟨x,y-x,sub_ne_zero.mpr hxy.symm,?_⟩
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨1,by omega,by ring⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hA : ({0,1} : Finset (ZMod p)).card=2 := by simp
  obtain ⟨b,δ,hδ,hcov⟩ := worstSpan_spec p 2 {0,1} hA
  by_contra hn
  have hl : worstSpan p 2=0 := by omega
  obtain ⟨i,hi,he⟩ := hcov 0 (by simp)
  obtain ⟨j,hj,hf⟩ := hcov 1 (by simp)
  have hi0 : i=0 := by omega
  have hj0 : j=0 := by omega
  simp [hi0] at he
  simp [hj0] at hf
  exact one_ne_zero (hf.trans he.symm)

def scale (d p : ℕ) : ℝ := ((p:ℝ)^(d-1)/(d+1)) ^ (1/(d:ℝ))

theorem scale_pos {d p : ℕ} (hp : 0<p) : 0<scale d p := by
  unfold scale
  positivity

theorem scale_power {d p : ℕ} (hd : 0<d) (hp : 0<p) :
    (scale d p)^d = (p:ℝ)^(d-1)/(d+1) := by
  have hbase : 0≤(p:ℝ)^(d-1)/(d+1) := by positivity
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
  rw [show (1/(d:ℝ))*(d:ℝ)=1 by field_simp, Real.rpow_one]

theorem scale_formula {d p : ℕ} (hd : 0<d) (hp : 0<p) :
    scale d p = ((d:ℝ)+1)^(-(1/(d:ℝ))) * (p:ℝ)^(1-1/(d:ℝ)) := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpR : 0≤(p:ℝ) := by positivity
  unfold scale
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_natCast,
      ← Real.rpow_mul hpR,Real.rpow_neg (by positivity)]
  have he : ((d-1:ℕ):ℝ)*(1/(d:ℝ))=1-1/(d:ℝ) := by
    rw [Nat.cast_sub hd]
    push_cast
    field_simp
  rw [he]
  ring

theorem scale_small {d p : ℕ} (hd : 0<d) (hp : 0<p) (hbig : 4^d<p) :
    4*scale d p < (p:ℝ) := by
  have hps : (0:ℝ)<p := by exact_mod_cast hp
  have hpw : (4*scale d p)^d < (p:ℝ)^d := by
    rw [mul_pow,scale_power hd hp]
    have hpow : (0:ℝ)<(p:ℝ)^(d-1) := by positivity
    have hbigR : (4:ℝ)^d < p := by exact_mod_cast hbig
    have hden : 1≤(d:ℝ)+1 := by
      have hd0 : (0:ℝ)≤d := by positivity
      linarith
    calc
      (4:ℝ)^d*((p:ℝ)^(d-1)/(d+1)) ≤ (4:ℝ)^d*(p:ℝ)^(d-1) :=
        mul_le_mul_of_nonneg_left (div_le_self hpow.le hden) (by positivity)
      _ < (p:ℝ)*(p:ℝ)^(d-1) := mul_lt_mul_of_pos_right hbigR hpow
      _ = (p:ℝ)^d := by
        rw [← pow_succ',show d-1+1=d by omega]
  by_contra! h
  have hh := pow_le_pow_left₀ (by positivity : 0≤(p:ℝ)) h d
  exact (not_lt_of_ge hh) hpw

theorem near_entries {d p : ℕ} (hd : 0<d) {M : Fin d→Fin d→ℤ} {s ε : ℝ}
    (hs : 0<s) (_he : 0<ε) (he1 : ε≤1) (hsP : 4*s < (p:ℝ))
    (hnear : Near M s ε) :
    (∀ i, 0<M i i ∧ M i i < (p:ℤ)) ∧
    (∀ i j, i≠j → 0<M i i-M j i ∧ M i i-M j i < (p:ℤ)) := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hδ : ε/(8*(d:ℝ)) ≤ (1/8:ℝ) := by
    rw [div_le_iff₀ (by positivity : 0<8*(d:ℝ))]
    have h1 : (1:ℝ)≤d := by exact_mod_cast hd
    linarith
  have hb (i j : Fin d) : |(M i j:ℝ)/s-unitEntry i j|≤(1/8:ℝ) :=
    (hnear i j).trans hδ
  have diag (i : Fin d) : (15/8:ℝ)*s ≤ (M i i:ℝ) ∧ (M i i:ℝ) ≤ (17/8:ℝ)*s := by
    have h := abs_le.mp (hb i i)
    simp [unitEntry] at h
    constructor
    · have h' : (15/8:ℝ)≤(M i i:ℝ)/s := by linarith
      exact (le_div_iff₀ hs).mp h'
    · have h' : (M i i:ℝ)/s≤(17/8:ℝ) := by linarith
      exact (div_le_iff₀ hs).mp h'
  have off (i j : Fin d) (hij : i≠j) : (7/8:ℝ)*s ≤ (M i j:ℝ) ∧ (M i j:ℝ) ≤ (9/8:ℝ)*s := by
    have h := abs_le.mp (hb i j)
    simp [unitEntry,hij] at h
    constructor
    · have h' : (7/8:ℝ)≤(M i j:ℝ)/s := by linarith
      exact (le_div_iff₀ hs).mp h'
    · have h' : (M i j:ℝ)/s≤(9/8:ℝ) := by linarith
      exact (div_le_iff₀ hs).mp h'
  constructor
  · intro i
    obtain ⟨h1,h2⟩ := diag i
    constructor
    · exact_mod_cast (show (0:ℝ)<(M i i:ℝ) by linarith)
    · exact_mod_cast (show (M i i:ℝ)<(p:ℝ) by linarith)
  · intro i j hij
    obtain ⟨h1,h2⟩ := diag i
    obtain ⟨h3,h4⟩ := off j i hij.symm
    constructor
    · exact_mod_cast (show (0:ℝ)<(M i i:ℝ)-(M j i:ℝ) by linarith)
    · exact_mod_cast (show (M i i:ℝ)-(M j i:ℝ)<(p:ℝ) by linarith)

theorem basis_lower {d p : ℕ} [Fact p.Prime] (hd : 0<d) {M : Fin d→Fin d→ℤ} {s ε : ℝ}
    (hs : 0<s) (he : 0<ε) (he1 : ε≤1) (hsP : 4*s<(p:ℝ))
    (hnear : Near M s ε)
    (e : ((Fin d→ℤ) ⧸ basisLattice M) ≃+ (Fin (d-1)→ZMod p)) :
    2*(1-ε)*s ≤ (worstSpan p (d+1):ℝ) := by
  classical
  obtain ⟨hc,hpZ⟩ := quotient_type_bridge M hd e
  obtain ⟨hdiag,hdiff⟩ := near_entries hd hs he he1 hsP hnear
  obtain ⟨a,ha,hinj,hline⟩ := image_generator M hd hc hdiag hdiff
  have ham : a∈modImage M := (hline a).mpr ⟨1,by ext i; simp [mulVec]⟩
  let A : Finset (ZMod p) := insert 0 (Finset.univ.image a)
  have hn : (0:ZMod p)∉Finset.univ.image a := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact ha i hi
  have hA : A.card=d+1 := by
    change (insert 0 (Finset.univ.image a)).card=d+1
    rw [Finset.card_insert_of_notMem hn,Finset.card_image_of_injective _ hinj]
    simp
  let l := worstSpan p (d+1)
  obtain ⟨b,δ,hδ,hcov⟩ := worstSpan_spec p (d+1) A hA
  have haug (i : Option (Fin d)) : extendZero a i∈A := by
    cases i <;> simp [extendZero,A]
  have hh : cover a b δ (l+1) := by
    have hk : ∀i : Option (Fin d), ∃ k : ℕ, k≤l ∧ extendZero a i=b+δ*(k:ZMod p) :=
      fun i => hcov _ (haug i)
    choose k hk1 hk2 using hk
    exact ⟨k,fun i => Nat.lt_succ_of_le (hk1 i),hk2⟩
  obtain ⟨z,hz,hpair⟩ := ap_lift M a hd ha ham hpZ hδ hh
  have hH : (0:ℝ)≤(l:ℝ)/s := by positivity
  have hpairN (i j : Option (Fin d)) :
      |extendZero (realvec (matVec M z)) i / s -
        extendZero (realvec (matVec M z)) j / s| ≤ (l:ℝ)/s := by
    rw [←sub_div,abs_div,abs_of_pos hs]
    apply div_le_div_of_nonneg_right _ hs.le
    have h := hpair i j
    push_cast at h
    linarith
  have hf := stability hd hs he he1 hH hnear hz hpairN
  exact (le_div_iff₀ hs).mp hf

-- Explicit basis-form consequence of the published Hecke equidistribution theorem.
def HeckeApprox (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ P : ℕ, ∀ p≥P, ∀ _hp : p.Prime,
    ∃ M : Fin d→Fin d→ℤ, Near M (scale d p) ε ∧
      Nonempty (((Fin d→ℤ) ⧸ basisLattice M) ≃+ (Fin (d-1)→ZMod p))

-- The upper half is the existing bound from Lev's Theorem 1.
def LevUpper (d : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, 6^d < p*(d+1) →
    letI : Fact p.Prime := ⟨hp⟩
    (worstSpan p (d+1):ℝ)<2*scale d p

theorem asymptotic (d : ℕ) (hd : 2≤d) (hHecke : HeckeApprox d) (hLev : LevUpper d) :
    ∀ ε : ℝ, 0<ε → ∃ P : ℕ, ∀ p≥P, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      |(worstSpan p (d+1):ℝ)/(2*scale d p)-1|≤ε := by
  intro ε he
  let η := min ε (1:ℝ)
  have hη : 0<η := lt_min he (by norm_num)
  have hη1 : η≤1 := min_le_right _ _
  have hηe : η≤ε := min_le_left _ _
  obtain ⟨P,hP⟩ := hHecke η hη
  refine ⟨max P (max (4^d+1) (6^d+1)),?_⟩
  intro p hpBound hp
  let : Fact p.Prime := ⟨hp⟩
  have hpP : P≤p := le_trans (le_max_left _ _) hpBound
  have hp4 : 4^d<p := by
    have h1 := le_trans (le_max_left (4^d+1) (6^d+1)) (le_max_right P (max (4^d+1) (6^d+1)))
    omega
  have hp6 : 6^d<p := by
    have h1 := le_trans (le_max_right (4^d+1) (6^d+1)) (le_max_right P (max (4^d+1) (6^d+1)))
    omega
  have hmul : 6^d < p*(d+1) := lt_of_lt_of_le hp6 (by nlinarith)
  obtain ⟨M,hn,⟨e⟩⟩ := hP p hpP hp
  have hs := scale_pos (d:=d) hp.pos
  have hl := basis_lower (show 0<d by omega) hs hη hη1 (scale_small (show 0<d by omega) hp.pos hp4) hn e
  have hu := hLev p hp hmul
  have hden : 0<2*scale d p := by positivity
  have hlow : 1-η≤(worstSpan p (d+1):ℝ)/(2*scale d p) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hhigh : (worstSpan p (d+1):ℝ)/(2*scale d p)<1 := by
    apply (div_lt_iff₀ hden).mpr
    simpa using hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms crit_pair
#print axioms stability
#print axioms quotient_type_bridge
#print axioms image_generator
#print axioms ap_lift
#print axioms worstSpan_two
#print axioms scale_formula
#print axioms basis_lower
#print axioms asymptotic

end
end LevCover
