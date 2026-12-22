module

public import problems.mary_partition_residues.lean.TruncatedSetup

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

namespace MixedSetup
variable {m e a : ℕ} [NeZero e]

abbrev Pair (_D : MixedSetup m e a) := MixedPair m (2^a) e

def emb (D : MixedSetup m e a) (s : D.Pair) : State m ((2^a)*e) D.n :=
  embed m (2^a) e D.n D.cop D.H s

def act (D : MixedSetup m e a) (hm : 2≤m) (t : ℕ) : State m ((2^a)*e) D.n :=
  actualState m ((2^a)*e) D.n (Mary.block m hm) t

def eff (D : MixedSetup m e a) (j : ℕ) : D.Pair →+ D.Pair :=
  effectivePairHom m (2^a) e D.n D.N (j-1) D.cop D.H (by have := D.hn; omega)

def zstep (D : MixedSetup m e a) (s : D.Pair) : D.Pair :=
  pairZeroMixed m (2^a) e D.cop D.lam s

def Reach0 (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) : Prop :=
  ∃ t, D.act hm t=D.emb s

def Reach (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) : Prop :=
  ∃ t, 0<t ∧ D.act hm t=D.emb s

omit [NeZero e] in
theorem reach0_init (D : MixedSetup m e a) (hm : 2≤m) : D.Reach0 hm (1,0) := by
  refine ⟨0,?_⟩
  rw [act,actualState_init m _ D.n _ (Mary.block_zero m hm),emb]
  ext i
  · rfl
  · simp [embed,crtLift_zero]

theorem act_eff (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (j t : ℕ)
    (hj : 1≤j ∧ j≤m) (ht : D.act hm t=D.emb s) :
    D.act hm (m^D.N*(m*t+(j-1)))=D.emb (D.eff j s) := by
  unfold act at ht ⊢
  unfold emb at ht
  unfold emb eff
  rw [effectivePair_embed m _ _ D.n D.N (j-1) D.cop D.H (by have := D.hn; omega)
    D.line D.oddReset D.projection,
    ← ht,← actualState_digit hm (Mary.block_succ m hm) _ D.n D.nilMixed
      (by have := D.hn; omega) t (j-1) (by omega),
    actualState_zero_iterate hm (Mary.block_succ m hm) _ D.n D.nilMixed]

theorem reach0_eff (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach0 hm s)
    (j : ℕ) (hj : 1≤j ∧ j≤m) : D.Reach0 hm (D.eff j s) := by
  obtain ⟨t,ht⟩ := hs
  exact ⟨_,act_eff D hm s j t hj ht⟩

theorem reach_eff (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach hm s)
    (j : ℕ) (hj : 1≤j ∧ j≤m) : D.Reach hm (D.eff j s) := by
  obtain ⟨t,htp,ht⟩ := hs
  refine ⟨m^D.N*(m*t+(j-1)),?_,act_eff D hm s j t hj ht⟩
  positivity

theorem reach_eff_from0 (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach0 hm s)
    (j : ℕ) (hj : 1<j ∧ j≤m) : D.Reach hm (D.eff j s) := by
  obtain ⟨t,ht⟩ := hs
  refine ⟨m^D.N*(m*t+(j-1)),?_,act_eff D hm s j t ⟨by omega,hj.2⟩ ht⟩
  have : 0<j-1 := by omega
  positivity

theorem act_zero (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (t : ℕ)
    (ht : D.act hm t=D.emb s) :
    D.act hm (m*t)=D.emb (D.zstep s) := by
  unfold act at ht ⊢
  unfold emb at ht
  unfold emb zstep
  rw [← zero_embed m _ _ D.n D.cop D.H (by have := D.hn; omega)
    D.H0 D.nil2 D.lam D.eigen,← ht,
    ← actualState_zero hm (Mary.block_succ m hm) _ D.n D.nilMixed (by have := D.hn; omega)]

theorem reach_zero (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach hm s) :
    D.Reach hm (D.zstep s) := by
  obtain ⟨t,htp,ht⟩ := hs
  exact ⟨m*t,by positivity,act_zero D hm s t ht⟩

theorem reach0_zero (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach0 hm s) :
    D.Reach0 hm (D.zstep s) := by
  obtain ⟨t,ht⟩ := hs
  exact ⟨m*t,act_zero D hm s t ht⟩

theorem act_projection (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (t : ℕ)
    (ht : D.act hm t=D.emb s) :
    D.act hm (m^D.N*t)=D.emb s := by
  unfold act at ht ⊢
  unfold emb at ht
  rw [← actualState_zero_iterate hm (Mary.block_succ m hm) _ D.n D.nilMixed
    (by have := D.hn; omega),ht,emb,
    embed_fixed m _ _ D.n D.N D.cop D.H (by have := D.hn; omega)
      D.H0 D.nil2 D.lam D.eigen D.lamUnit D.projection]

theorem reach_unbounded (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach hm s) :
    ∀ K : ℕ, ∃ t, K<t ∧ D.act hm t=D.emb s := by
  intro K
  induction K with
  | zero => exact hs
  | succ K ih =>
    obtain ⟨t,htp,ht⟩ := ih
    refine ⟨m^D.N*t,?_,act_projection D hm s t ht⟩
    have hmN : 1<m^D.N := one_lt_pow₀ (by omega) (by have := D.hN; omega)
    have hlt : t<m^D.N*t := by
      simpa using Nat.mul_lt_mul_of_pos_right hmN (by omega : 0<t)
    omega

theorem reach_unbounded_b (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair)
    (hs : D.Reach hm s) (K : ℕ) :
    ∃ t : ℕ, K<t ∧ (Mary.b m hm t:ZMod (m*(2^a*e)))=s.1 := by
  obtain ⟨t,ht,he⟩ := reach_unbounded D hm s hs K
  refine ⟨m*t,?_,?_⟩
  · have := Nat.le_mul_of_pos_left t (by omega : 0<m)
    omega
  · exact congrArg Prod.fst he

end MixedSetup

/-- Forward closure under a bijection on a finite set automatically gives inverse closure. -/
theorem inverse_closed {A : Type*} [Finite A] (P : A→Prop) (f : A→A)
    (hf : Function.Bijective f) (hP : ∀ s,P s→P (f s)) (s : A) (hs : P (f s)) : P s := by
  let g : Function.End A := f
  let : Finite (Function.End A) := inferInstanceAs (Finite (A→A))
  obtain ⟨N,hN,he⟩ := FiniteProjection.exists_large_idempotent_pow g 0
  have he' : ∀ x, f^[N] (f^[N] x)=f^[N] x := by
    intro x
    exact congrFun he x
  have hfix (x : A) : f^[N] x=x := (hf.injective.iterate N) (he' x)
  have hcl (n : ℕ) (x : A) (hx : P x) : P (f^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hP _ ih
  have hh := hcl (N-1) (f s) hs
  rw [← Function.iterate_succ_apply,show (N-1).succ=N by omega,hfix] at hh
  exact hh

end EvenAry.Truncated
