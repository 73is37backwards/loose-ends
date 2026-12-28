module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAnchorSelect
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle Finset

def fsLengthPos (d N K c a : ℕ) (neg : Bool) (x : ℕ) : ℕ :=
  fsChain d N K c a (if neg then N-x else x)

theorem fsLengthPos_lt {d N K c a x : ℕ} (hN : 0<N) (hc : c<d) (neg : Bool) :
    fsLengthPos d N K c a neg x<d*N := fsChain_lt hN hc

theorem fsLengthPos_inj {d N K c a M : ℕ} (hK : Nat.Coprime K N) (hc : c<d)
    (hM : 0<M) (h2M : 2*M<N) (neg : Bool) :
    Set.InjOn (fsLengthPos d N K c a neg) (Icc M (2*M)) := by
  intro x hx y hy he
  have HX := mem_Icc.mp hx
  have HY := mem_Icc.mp hy
  cases neg
  · exact fsChain_injective hK hc (by omega) (by omega) he
  · have H : N-x=N-y := fsChain_injective hK hc (by omega) (by omega) he
    omega

def fsSpaced (n L : ℕ) (E : Finset ℕ) : Prop :=
  (∀ x∈E,x<n) ∧ (∀ x∈E,∀ y∈E,x≠y → y∉fsCyclicBall n (2*L) x)

theorem fsSpaced_insert {n L x : ℕ} {E : Finset ℕ}
    (hR : 2*L<n) (hx : x<n) (hE : fsSpaced n L E)
    (havoid : ∀ e∈E,x∉fsCyclicBall n (2*L) e) :
    fsSpaced n L (insert x E) := by
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    · exact hE.1 y hy
  · intro y hy z hz hne
    rcases mem_insert.mp hy with hy'|hy
    · subst y
      rcases mem_insert.mp hz with hz'|hz
      · exact (hne hz'.symm).elim
      · intro hm
        exact havoid z hz (fsCyclicBall_symm hR hx (hE.1 z hz) hm)
    · rcases mem_insert.mp hz with hz'|hz
      · subst z
        exact havoid y hy
      · exact hE.2 y hy z hz hne

def fsSmallA (d N : ℕ) : ℕ := fsPhys d N 0 0
def fsSmallB (d N L : ℕ) : ℕ := fsPhys d N 1 (4*L+2)
def fsSmallAH (d N K α : ℕ) : ℕ := fsLengthPos d N K 0 0 true α
def fsSmallBH (d N K β : ℕ) : ℕ := fsLengthPos d N K 0 0 false β
def fsSmallAB (d N K L γ : ℕ) : ℕ := fsLengthPos d N K 1 (4*L+2) true γ
def fsSmallBB (d N K L ζ : ℕ) : ℕ := fsLengthPos d N K 1 (4*L+2) false ζ

def fsSmallSeams (d N K L α β γ ζ : ℕ) : Finset ℕ :=
  {fsSmallAH d N K α,fsSmallBH d N K β,fsSmallAB d N K L γ,fsSmallBB d N K L ζ,
   fsSmallA d N,fsSmallB d N L}

theorem fsSmallSeams_card_le (d N K L α β γ ζ : ℕ) :
    (fsSmallSeams d N K L α β γ ζ).card≤6 := by
  unfold fsSmallSeams
  calc
    _ ≤ _ + 1 := card_insert_le _ _
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ ((_ + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ (((_ + 1) + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ ((((_ + 1) + 1) + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
    _ = 6 := by simp

theorem fsAvoid_notMem {n L x : ℕ} {E : Finset ℕ} (hx : x<n)
    (havoid : ∀ e∈E,x∉fsCyclicBall n (2*L) e) : x∉E := by
  intro hm
  have H := fsCyclicBall_mem_forward (n:=n) (x:=x) (R:=2*L) (t:=0) (by omega)
  rw [Nat.add_zero,Nat.mod_eq_of_lt hx] at H
  exact havoid x hm H

set_option maxHeartbeats 1000000 in
theorem fsSmallAnchorSelect {d N K k L M : ℕ} (hd : 2≤d)
    (hKN : K<N) (hNK : N<2*K) (hK : Nat.Coprime K N) (hk : K≤k)
    (hM : 0<M) (h2M : 2*M<N) (hspace : d*(4*L+2)<N)
    (S : Finset ℕ) (hbudget : 1000*(L+S.card+1)<M) :
    ∃ α β γ ζ : ℕ,
      α∈Icc M (2*M) ∧ β∈Icc M (2*M) ∧ γ∈Icc M (2*M) ∧ ζ∈Icc M (2*M) ∧
      k-α*K/N∉fsRankBall 5 S ∧ γ*K/N∉fsRankBall 5 S ∧
      fsSpaced (d*N) L (fsSmallSeams d N K L α β γ ζ) ∧
      (fsSmallSeams d N K L α β γ ζ).card=6 := by
  have hN : 0<N := by omega
  have h0 : 0<d := by omega
  have h1 : 1<d := by omega
  have hR : 2*L<d*N := by
    have H := Nat.mul_le_mul_right (4*L+2) (by omega : 1≤d)
    have H' := Nat.mul_le_mul_right N (by omega : 1≤d)
    simp only [one_mul] at H H'
    omega
  let A := fsSmallA d N
  let B := fsSmallB d N L
  let E0 : Finset ℕ := {A,B}
  have hA : A<d*N := fsPhys_lt hN h0
  have hB : B<d*N := fsPhys_lt hN h1
  have hsep : B∉fsCyclicBall (d*N) (2*L) A := by
    simpa only [A,B,fsSmallA,fsSmallB,fsNeutralWrap,Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      using (fsNeutralWrap_separated (off:=0) hspace h0 h1 (by decide : (0:ℕ)≠1))
  have he0 : fsSpaced (d*N) L E0 := by
    change fsSpaced (d*N) L (insert A ({B}:Finset ℕ))
    apply fsSpaced_insert (E:=({B}:Finset ℕ)) (x:=A) hR hA
    · constructor
      · intro x hx
        have hx' : x=B := mem_singleton.mp hx
        rw [hx']; exact hB
      · intro x hx y hy hn
        exact (hn ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
    · intro e he hm
      have he' : e=B := mem_singleton.mp he
      subst e
      exact hsep (fsCyclicBall_symm hR hB hA hm)
  have hcard0eq : E0.card=2 := by
    have H : A≠B := by
      intro he
      have hh := fsCyclicBall_mem_forward (n:=d*N) (R:=2*L) (x:=A) (t:=0) (by omega)
      rw [Nat.add_zero,Nat.mod_eq_of_lt hA] at hh
      exact hsep (by simpa only [←he] using hh)
    change (insert A ({B}:Finset ℕ)).card=2
    rw [card_insert_of_notMem (by simpa using H),card_singleton]
  have hcard0 : E0.card≤2 := hcard0eq.le
  have budget (E : Finset ℕ) (hE : E.card≤6) (U : Finset ℕ) (hU : U.card≤S.card) :
      E.card*(2*(2*L+1))+2*U.card*(2*5+1)<M+1 := by
    have H1 := Nat.mul_le_mul_right (2*(2*L+1)) hE
    have H2 := Nat.mul_le_mul_right (2*5+1) (Nat.mul_le_mul_left 2 hU)
    omega
  obtain ⟨α,hα,hαavoid,hαrank⟩ :=
    fsChooseActiveLength (M:=M) (L:=L) (R:=5) hKN hNK h2M hk E0 S
      (fsSmallAH d N K) (fsLengthPos_inj (a:=0) hK h0 hM h2M true) true (d*N)
      (budget E0 (by omega) S le_rfl)
  let E1 := insert (fsSmallAH d N K α) E0
  have he1 : fsSpaced (d*N) L E1 :=
    fsSpaced_insert hR (fsLengthPos_lt (K:=K) (a:=0) (x:=α) hN h0 true) he0 hαavoid
  have hc1eq : E1.card=3 := by
    change (insert (fsSmallAH d N K α) E0).card=3
    have H : fsSmallAH d N K α∉E0 := fsAvoid_notMem (fsLengthPos_lt (K:=K) (a:=0) (x:=α) hN h0 true) hαavoid
    rw [card_insert_of_notMem H,hcard0eq]
  have hc1 : E1.card≤3 := hc1eq.le
  obtain ⟨β,hβ,hβavoid,_⟩ :=
    fsChooseActiveLength (M:=M) (L:=L) (R:=5) hKN hNK h2M hk E1 (∅ : Finset ℕ)
      (fsSmallBH d N K) (fsLengthPos_inj (a:=0) hK h0 hM h2M false) false (d*N)
      (budget E1 (by omega) ∅ (by simp))
  let E2 := insert (fsSmallBH d N K β) E1
  have he2 : fsSpaced (d*N) L E2 :=
    fsSpaced_insert hR (fsLengthPos_lt (K:=K) (a:=0) (x:=β) hN h0 false) he1 hβavoid
  have hc2eq : E2.card=4 := by
    change (insert (fsSmallBH d N K β) E1).card=4
    have H : fsSmallBH d N K β∉E1 := fsAvoid_notMem (fsLengthPos_lt (K:=K) (a:=0) (x:=β) hN h0 false) hβavoid
    rw [card_insert_of_notMem H,hc1eq]
  have hc2 : E2.card≤4 := hc2eq.le
  obtain ⟨γ,hγ,hγavoid,hγrank⟩ :=
    fsChooseActiveLength (M:=M) (L:=L) (R:=5) hKN hNK h2M hk E2 S
      (fsSmallAB d N K L) (fsLengthPos_inj (a:=4*L+2) hK h1 hM h2M true) false (d*N)
      (budget E2 (by omega) S le_rfl)
  let E3 := insert (fsSmallAB d N K L γ) E2
  have he3 : fsSpaced (d*N) L E3 :=
    fsSpaced_insert hR (fsLengthPos_lt (K:=K) (a:=4*L+2) (x:=γ) hN h1 true) he2 hγavoid
  have hc3eq : E3.card=5 := by
    change (insert (fsSmallAB d N K L γ) E2).card=5
    have H : fsSmallAB d N K L γ∉E2 := fsAvoid_notMem (fsLengthPos_lt (K:=K) (a:=4*L+2) (x:=γ) hN h1 true) hγavoid
    rw [card_insert_of_notMem H,hc2eq]
  have hc3 : E3.card≤5 := hc3eq.le
  obtain ⟨ζ,hζ,hζavoid,_⟩ :=
    fsChooseActiveLength (M:=M) (L:=L) (R:=5) hKN hNK h2M hk E3 (∅ : Finset ℕ)
      (fsSmallBB d N K L) (fsLengthPos_inj (a:=4*L+2) hK h1 hM h2M false) false (d*N)
      (budget E3 (by omega) ∅ (by simp))
  have he4 := fsSpaced_insert hR (fsLengthPos_lt (K:=K) (a:=4*L+2) (x:=ζ) hN h1 false) he3 hζavoid
  refine ⟨α,β,γ,ζ,hα,hβ,hγ,hζ,hαrank,hγrank,?_⟩
  have hEq : insert (fsSmallBB d N K L ζ) E3=fsSmallSeams d N K L α β γ ζ := by
    ext x
    simp [E3,E2,E1,E0,A,B,fsSmallSeams,or_assoc,or_left_comm,or_comm]
  rw [←hEq]
  refine ⟨he4,?_⟩
  have H : fsSmallBB d N K L ζ∉E3 := fsAvoid_notMem (fsLengthPos_lt (K:=K) (a:=4*L+2) (x:=ζ) hN h1 false) hζavoid
  rw [card_insert_of_notMem H,hc3eq]

end LSZTightCycles.ShortCycle
