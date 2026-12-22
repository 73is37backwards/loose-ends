module

public import problems.mary_partition_residues.lean.BinaryScalarAssembly
public import problems.mary_partition_residues.lean.TruncatedSetup
public import problems.mary_partition_residues.lean.Odd2ScalarSeeds

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
variable {a : ℕ}

abbrev binS (D : MixedSetup 2 1 a) := State 2 (2^a*1) D.n

def binProj (D : MixedSetup 2 1 a) : D.binS →+ D.binS :=
  iterHom (stepHom 2 (2^a*1) D.n 0 (by have := D.hn; omega)) D.N

def binRaw (D : MixedSetup 2 1 a) (w : List ℕ) : D.binS→+D.binS :=
  Odd2Scalar.wordHom (fun r=>stepHom 2 (2^a*1) D.n r (by have := D.hn; omega)) w

def binE (D : MixedSetup 2 1 a) : D.binS→+D.binS := D.binProj.comp (D.binRaw [1])
def binW (D : MixedSetup 2 1 a) : D.binS→+D.binS := D.binProj.comp (D.binRaw [1,0,1,1])
def binSeed (D : MixedSetup 2 1 a) : D.binS := D.binE (1,0)

def terminalWord : Fin 4→List ℕ := fun i=>if i=0 then [] else if i=1 then [1] else if i=2 then [0] else [1,1,0]

def binTerminal (D : MixedSetup 2 1 a) (j : Fin 4) : D.binS→+ZMod (2*(2^a*1)) :=
  (AddMonoidHom.fst _ _).comp (D.binRaw (terminalWord j))

def binActual (D : MixedSetup 2 1 a) (t : ℕ) : D.binS :=
  actualState 2 (2^a*1) D.n (Mary.block 2 (by decide)) t

def indexWord (t : ℕ) (w : List ℕ) : ℕ := w.foldl (fun u r=>2*u+r) t

def binReach (D : MixedSetup 2 1 a) (s : D.binS) : Prop :=
  ∃ t>0,D.binActual t=s ∧ D.binProj s=s

theorem raw_actual (D : MixedSetup 2 1 a) (w : List ℕ) (hw : ∀ r∈w,r<2) (t : ℕ) :
    D.binActual (indexWord t w)=D.binRaw w (D.binActual t) := by
  induction w generalizing t with
  | nil => rfl
  | cons r w ih =>
    have hr := hw r (by simp)
    have hw' : ∀ r∈w,r<2 := fun r hr=>hw r (by simp [hr])
    change D.binActual (indexWord (2*t+r) w)=D.binRaw w (stepHom 2 (2^a*1) D.n r (by have := D.hn; omega) (D.binActual t))
    rw [ih hw']
    unfold binActual
    rw [actualState_digit (by decide : 2≤2) (Mary.block_succ 2 (by decide)) (2^a*1) D.n D.nilMixed
      (by have := D.hn; omega) t r hr]
    rfl

theorem proj_actual (D : MixedSetup 2 1 a) (t : ℕ) :
    D.binActual (2^D.N*t)=D.binProj (D.binActual t) := by
  unfold binActual binProj
  rw [iterHom_apply]
  exact (actualState_zero_iterate (by decide : 2≤2) (Mary.block_succ 2 (by decide))
    (2^a*1) D.n D.nilMixed (by have := D.hn; omega) t D.N).symm

theorem proj_idem (D : MixedSetup 2 1 a) (s : D.binS) : D.binProj (D.binProj s)=D.binProj s := by
  unfold binProj
  rw [iterHom_apply,iterHom_apply]
  have h := D.projection
  exact h s

theorem indexWord_pos {t : ℕ} (ht : 0<t) (w : List ℕ) : 0 < indexWord t w := by
  induction w generalizing t with
  | nil => exact ht
  | cons r w ih =>
    change 0 < indexWord (2*t+r) w
    exact ih (by omega)

theorem indexWord_le (t : ℕ) (w : List ℕ) : t ≤ indexWord t w := by
  induction w generalizing t with
  | nil => exact le_rfl
  | cons r w ih =>
    change t ≤ indexWord (2*t+r) w
    exact (by omega : t≤2*t+r).trans (ih _)

theorem reach_seed (D : MixedSetup 2 1 a) : D.binReach D.binSeed := by
  have hinit : D.binActual 0=(1,0) := actualState_init 2 (2^a*1) D.n _ (Mary.block_zero 2 (by decide))
  refine ⟨2^D.N,by positivity,?_,?_⟩
  · have hr := raw_actual D [1] (by simp) 0
    change D.binActual 1=D.binRaw [1] (D.binActual 0) at hr
    rw [←mul_one (2^D.N),proj_actual,hr,hinit]
    rfl
  · exact D.proj_idem _

theorem reach_projected_word (D : MixedSetup 2 1 a) (s : D.binS) (hs : D.binReach s)
    (w : List ℕ) (hw : ∀ r∈w,r<2) :
    D.binReach (D.binProj (D.binRaw w s)) := by
  obtain ⟨t,ht,hte,_⟩ := hs
  refine ⟨2^D.N*indexWord t w,Nat.mul_pos (by positivity) (indexWord_pos ht w),?_,D.proj_idem _⟩
  rw [proj_actual,raw_actual D w hw,hte]

theorem reach_E (D : MixedSetup 2 1 a) (s : D.binS) (hs : D.binReach s) :
    D.binReach (D.binE s) := D.reach_projected_word s hs [1] (by simp)

theorem reach_W (D : MixedSetup 2 1 a) (s : D.binS) (hs : D.binReach s) :
    D.binReach (D.binW s) := D.reach_projected_word s hs [1,0,1,1] (by simp)

theorem terminalWord_valid (j : Fin 4) : ∀ r∈terminalWord j,r<2 := by
  fin_cases j <;> simp [terminalWord]

theorem bin_reach_unbounded (D : MixedSetup 2 1 a) (s : D.binS) (hs : D.binReach s) :
    ∀ K : ℕ, ∃ t>K,D.binActual t=s := by
  obtain ⟨t,ht,hte,hfixed⟩ := hs
  intro K
  induction K with
  | zero => exact ⟨t,ht,hte⟩
  | succ K ih =>
    obtain ⟨u,hu,huv⟩ := ih
    refine ⟨2^D.N*u,?_,?_⟩
    · have hN : 1<2^D.N := one_lt_pow₀ (by decide) (by have := D.hN; omega)
      have hh := Nat.mul_lt_mul_of_pos_right hN (by omega : 0<u)
      simp only [one_mul] at hh
      omega
    · rw [proj_actual,huv,hfixed]

/-- Every binTerminal read from a reachable stable state is attained by arbitrarily
large literal binary partition arguments. -/
theorem terminal_unbounded (D : MixedSetup 2 1 a) (s : D.binS) (hs : D.binReach s)
    (j : Fin 4) (K : ℕ) :
    ∃ n>K,(Mary.b 2 (by decide) n:ZMod (2*(2^a*1)))=
      (D.binTerminal j s:ZMod (2*(2^a*1))) := by
  -- The displayed codomain is definitionally 2^(a+1) after rewriting powers.
  obtain ⟨t,ht,hv⟩ := D.bin_reach_unbounded s hs K
  refine ⟨2*indexWord t (terminalWord j),?_,?_⟩
  · have hh := indexWord_le t (terminalWord j)
    omega
  · have hr := D.raw_actual (terminalWord j) (terminalWord_valid j) t
    rw [hv] at hr
    have hh := congrArg Prod.fst hr
    unfold binTerminal
    rw [AddMonoidHom.comp_apply]
    change (Mary.b 2 (by decide) (2*indexWord t (terminalWord j)):ZMod (2*(2^a*1))) = (D.binRaw (terminalWord j) s).1
    rw [Mary.block_eq_div,show 2*indexWord t (terminalWord j)/2=indexWord t (terminalWord j) by
      exact Nat.mul_div_cancel_left _ (by decide)]
    exact hh

end EvenAry.Truncated.MixedSetup
