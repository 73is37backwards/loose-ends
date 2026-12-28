module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAnchorSelect
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle Finset

def fsSmallOffset (N K _α β γ ζ q : ℕ) (f g h : Bool) : ℕ :=
  γ*K/N + q*K + (if f then (N-γ-ζ)*K/N else 0) +
    (if g then β*K/N else 0) + (if h then ζ*K/N else 0)

def fsSmallOffsets (d N K α β γ ζ : ℕ) : Finset ℕ :=
  ((range (d+1)) ×ˢ ((univ : Finset Bool) ×ˢ
    ((univ : Finset Bool) ×ˢ (univ : Finset Bool)))).image
      (fun p => fsSmallOffset N K α β γ ζ p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem fsSmallOffset_mem {d N K α β γ ζ q : ℕ} (hq : q≤d) (f g h : Bool) :
    fsSmallOffset N K α β γ ζ q f g h∈fsSmallOffsets d N K α β γ ζ := by
  apply mem_image.mpr
  refine ⟨(q,f,g,h),?_,rfl⟩
  simp [hq]

theorem fsSmallOffsets_card (d N K α β γ ζ : ℕ) :
    (fsSmallOffsets d N K α β γ ζ).card≤8*(d+1) := by
  unfold fsSmallOffsets
  apply card_image_le.trans
  simp [card_product]
  omega

def fsShiftForbidden (S O : Finset ℕ) : Finset ℕ :=
  O.biUnion (fun c => S.image (fun x => x-c))

theorem fsShiftForbidden_card (S O : Finset ℕ) :
    (fsShiftForbidden S O).card≤O.card*S.card := by
  unfold fsShiftForbidden
  calc
    _ ≤ ∑ c∈O,(S.image fun x => x-c).card := card_biUnion_le
    _ ≤ ∑ _c∈O,S.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp

theorem fsShiftForbidden_avoid {S O : Finset ℕ} {R z c : ℕ}
    (hc : c∈O) (hz : z∉fsRankBall R (fsShiftForbidden S O)) :
    z+c∉fsRankBall R S := by
  intro H
  obtain ⟨x,hx,hxz⟩ := mem_biUnion.mp H
  obtain ⟨h1,h2⟩ := mem_Icc.mp hxz
  have H' : x-c∈fsShiftForbidden S O := mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨x,hx,rfl⟩⟩
  exact hz (fsRankBall_mem H' (by omega) (by omega))

theorem fsSmallZSelect {d N K k L α β γ ζ : ℕ} (hd : 0<d)
    (hK : Nat.Coprime K N) (hKN : K<N) (hNK : N<2*K) (hk : K≤k)
    (hβ : β+2*(N/4)<N) (S E : Finset ℕ)
    (hbudget : E.card*(2*(2*L+1))+2*(8*(d+1)*S.card)*(2*10+1)<N/4+1) :
    ∃ z∈Icc (N/4) (2*(N/4)),
      (∀ e∈E,fsChain d N K 0 0 (β+z)∉fsCyclicBall (d*N) (2*L) e) ∧
      (∀ c∈fsSmallOffsets d N K α β γ ζ, z*K/N+c∉fsRankBall 10 S) := by
  let O := fsSmallOffsets d N K α β γ ζ
  let U := fsShiftForbidden S O
  let f := fun z => fsChain d N K 0 0 (β+z)
  have hcU : U.card≤8*(d+1)*S.card :=
    (fsShiftForbidden_card S O).trans (Nat.mul_le_mul_right _ (fsSmallOffsets_card d N K α β γ ζ))
  have hsize : E.card*(2*(2*L+1))+2*U.card*(2*10+1)<N/4+1 := by
    apply lt_of_le_of_lt ?_ hbudget
    gcongr
  have hf : Set.InjOn f (Icc (N/4) (2*(N/4))) := by
    intro x hx y hy he
    have Hx := (mem_Icc.mp hx).2
    have Hy := (mem_Icc.mp hy).2
    have H : β+x=β+y := fsChain_injective hK hd (by omega) (by omega) he
    omega
  obtain ⟨z,hz,hz1,hz2⟩ := fsChooseActiveLength (M:=N/4) (L:=L) (R:=10)
    hKN hNK (by omega) hk E U f hf false (d*N) hsize
  refine ⟨z,hz,hz1,?_⟩
  intro c hc
  exact fsShiftForbidden_avoid hc hz2

end LSZTightCycles.ShortCycle
