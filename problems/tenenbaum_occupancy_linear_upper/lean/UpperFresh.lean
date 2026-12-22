module

public import problems.tenenbaum_occupancy_linear_upper.lean.UpperLR
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshConditioning

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators Classical
noncomputable section

theorem expect_equiv_map {α β:Type*} [Fintype α] [Fintype β]
    (e:α≃β) (f:β→ℝ) : expect (fun x=>f (e x))=expect f := by
  unfold ErdosHall.expect
  rw [Fintype.card_congr e,Fintype.sum_equiv e (fun x=>f (e x)) f (fun _=>rfl)]

theorem expect_product_fst {α β:Type*} [Fintype α] [Fintype β]
    [Nonempty β] (f:α→ℝ) : expect (fun x:α×β=>f x.1)=expect f := by
  unfold ErdosHall.expect
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,nsmul_eq_mul,card_univ]
  rw [←mul_sum,mul_comm (Fintype.card α:ℝ),←div_div]
  have h : (Fintype.card β:ℝ)≠0 := by positivity
  rw [mul_comm (Fintype.card β:ℝ),mul_div_cancel_right₀ _ h]

def restrictTilt {P R:Finset ℕ} (h:R⊆P) (ω:TiltBits P) : TiltBits R :=
  fun i=>ω ⟨i.val,h i.property⟩

def splitTilt {P R:Finset ℕ} (h:R⊆P) : TiltBits P≃ TiltBits R×TiltBits (P\R) where
  toFun ω := (restrictTilt h ω,restrictTilt sdiff_subset ω)
  invFun x i := if hi:i.val∈R then x.1 ⟨i.val,hi⟩ else x.2 ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩
  left_inv ω := by
    funext i
    dsimp [restrictTilt]
    split <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      simp [restrictTilt,i.property]
    · funext i
      have hi:=(mem_sdiff.mp i.property).2
      simp [restrictTilt,hi]

theorem expect_restrictPrime {P R:Finset ℕ} (h:R⊆P) (hp:∀i:P,0 < i.val)
    (f:PrimeBits R→ℝ) : expect (fun ω:PrimeBits P=>f (restrictBits h ω))=expect f := by
  let : Nonempty (PrimeBits (P\R)) := ⟨fun i=>⟨0,hp ⟨i.val,(mem_sdiff.mp i.property).1⟩⟩⟩
  change expect (fun ω:PrimeBits P=> f ((splitBits h ω).1))=_
  rw [expect_equiv_map (splitBits h) (fun x=>f x.1),expect_product_fst]

theorem expect_restrictTilt {P R:Finset ℕ} (h:R⊆P) (f:TiltBits R→ℝ) :
    expect (fun ω:TiltBits P=>f (restrictTilt h ω))=expect f := by
  let : Nonempty (TiltBits (P\R)) := ⟨fun i=>⟨0,by omega⟩⟩
  change expect (fun ω:TiltBits P=> f ((splitTilt h ω).1))=_
  rw [expect_equiv_map (splitTilt h) (fun x=>f x.1),expect_product_fst]

def upperFreshRaw (i:ℕ) : Finset ℕ := lowerPrimes (i+1)\lowerPrimes i

theorem upperFresh_subset {i T:ℕ} (hi:i<T) : upperFreshRaw i⊆lowerPrimes T :=
  sdiff_subset.trans (lowerPrimes_mono (by omega))

theorem prefixPrime_fresh_image {T i:ℕ} (hi:i<T) (ω:PrimeBits (lowerPrimes T)) :
    (prefixPrime (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω).image Subtype.val =
      (selectedIndices (restrictBits (upperFresh_subset hi) ω)).image Subtype.val := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    have H := (mem_filter.mp ha).1
    have Hr : a.val∈upperFreshRaw i := by
      unfold upperFreshRaw
      simpa [tiltPrefix] using H
    exact mem_image.mpr ⟨⟨a.val,Hr⟩,by simpa [selectedIndices,chosen,restrictBits] using (mem_filter.mp ha).2,rfl⟩
  · intro hp
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    let b:↑(lowerPrimes T):=⟨a.val,upperFresh_subset hi a.property⟩
    refine mem_image.mpr ⟨b,mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · simpa [tiltPrefix,b,upperFreshRaw] using a.property
    · simpa [selectedIndices,chosen,restrictBits,b] using ha

theorem prefixTilt_fresh_image {T i:ℕ} (hi:i<T) (ω:TiltBits (lowerPrimes T)) :
    (prefixTilt (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω).image Subtype.val =
      (tiltSelected (restrictTilt (upperFresh_subset hi) ω)).image Subtype.val := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    have H := (mem_filter.mp ha).1
    have Hr : a.val∈upperFreshRaw i := by unfold upperFreshRaw; simpa [tiltPrefix] using H
    exact mem_image.mpr ⟨⟨a.val,Hr⟩,by simpa [tiltSelected,tiltChosen,restrictTilt] using (mem_filter.mp ha).2,rfl⟩
  · intro hp
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    let b:↑(lowerPrimes T):=⟨a.val,upperFresh_subset hi a.property⟩
    refine mem_image.mpr ⟨b,mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · simpa [tiltPrefix,b,upperFreshRaw] using a.property
    · simpa [tiltSelected,tiltChosen,restrictTilt,b] using ha

theorem old_mask_subset {T i:ℕ} {A:Finset (lowerPrimes T)} (hA:A⊆tiltPrefix (lowerPrimes T) i) :
    A.image Subtype.val⊆lowerPrimes i := by
  intro p hp
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
  exact (mem_filter.mp (hA ha)).2

theorem maskLogCount_exp {P:Finset ℕ} (A:Finset P) (i:ℕ) :
    Real.exp (maskLogCount i A)=(2:ℝ)^(A.image Subtype.val).card/Real.exp (i:ℝ) := by
  unfold maskLogCount
  rw [Real.exp_sub,mul_comm (Real.log 2),Real.exp_nat_mul,Real.exp_log (by norm_num:0<(2:ℝ)),
    card_image_of_injective _ Subtype.val_injective]

#print axioms expect_restrictPrime
#print axioms expect_restrictTilt
#print axioms prefixPrime_fresh_image
#print axioms prefixTilt_fresh_image
end
end Occupancy

