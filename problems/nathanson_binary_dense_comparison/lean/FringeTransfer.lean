module

public import problems.nathanson_binary_dense_comparison.lean.ModularCore
public import problems.nathanson_binary_dense_comparison.lean.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset Function
namespace DenseBinary
noncomputable section
set_option maxHeartbeats 500000

def reflectN (N : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun x=>N-x)
def weightedImage (u v : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (A.product B).image (fun xy=>u*xy.1+v*xy.2)
def normImage (u v : ℕ) (neg : Bool) (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  weightedImage u v A (if neg then reflectN N A else A)
def holes (N u v : ℕ) (neg : Bool) (A : Finset ℕ) : Finset ℕ :=
  range ((u+v)*N+1) \ normImage u v neg N A

def low2 {K : Type*} [Field K] [DecidableEq K] (u v : K) (neg : Bool)
    (L R : Finset K) : Finset K := image2 u v L (if neg then R else L)

def fringePattern (q K N : ℕ) (A : Finset ℕ) (L R : Finset (ZMod q)) : Prop :=
  ∀ x ≤ K, (x∈A ↔ (x:ZMod q)∈L) ∧ (N-x∈A ↔ (x:ZMod q)∈R)

def fullStrips (K J N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x, K<x → x≤J → x∈A ∧ N-x∈A

theorem mem_weightedImage {u v t : ℕ} {A B : Finset ℕ} :
    t∈weightedImage u v A B ↔ ∃ x∈A, ∃ y∈B, u*x+v*y=t := by
  simp [weightedImage,and_assoc]

theorem reflectN_subset {N : ℕ} (A : Finset ℕ) : reflectN N A ⊆ range (N+1) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (by omega)

theorem mem_reflectN {N x : ℕ} {A : Finset ℕ} (hA : A⊆range (N+1)) (hx : x≤N) :
    x∈reflectN N A ↔ N-x∈A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    have := mem_range.mp (hA hy)
    rwa [←he, Nat.sub_sub_self (by omega)]
  · intro h
    exact mem_image.mpr ⟨N-x,h, Nat.sub_sub_self hx⟩

theorem reflectN_involutive {N : ℕ} {A : Finset ℕ} (hA:A⊆range (N+1)) :
    reflectN N (reflectN N A)=A := by
  ext x
  by_cases hx : x≤N
  · rw [mem_reflectN (reflectN_subset A) hx, mem_reflectN hA (by omega),
      Nat.sub_sub_self hx]
  · constructor
    · intro h
      have := mem_range.mp (reflectN_subset (reflectN N A) h)
      omega
    · intro h
      have := mem_range.mp (hA h)
      omega

theorem weightedImage_subset {N u v : ℕ} {A B : Finset ℕ}
    (hA:A⊆range (N+1)) (hB:B⊆range (N+1)) :
    weightedImage u v A B ⊆ range ((u+v)*N+1) := by
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_weightedImage.mp ht
  have hx' : x≤N := by have := mem_range.mp (hA hx); omega
  have hy' : y≤N := by have := mem_range.mp (hB hy); omega
  apply mem_range.mpr
  rw [Nat.add_mul]
  have H := Nat.add_le_add (Nat.mul_le_mul_left u hx') (Nat.mul_le_mul_left v hy')
  omega

theorem normImage_subset {N u v : ℕ} {A : Finset ℕ} (neg : Bool)
    (hA:A⊆range (N+1)) :
    normImage u v neg N A ⊆ range ((u+v)*N+1) := by
  unfold normImage
  cases neg
  · exact weightedImage_subset hA hA
  · exact weightedImage_subset hA (reflectN_subset A)

theorem weightedImage_reflection {N u v : ℕ} {A B : Finset ℕ}
    (hA:A⊆range (N+1)) (hB:B⊆range (N+1)) {t : ℕ}
    (ht:t≤(u+v)*N) :
    (u+v)*N-t∈weightedImage u v (reflectN N A) (reflectN N B) ↔
      t∈weightedImage u v A B := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := mem_weightedImage.mp h
    have hx' : x≤N := by have := mem_range.mp (reflectN_subset A hx); omega
    have hy' : y≤N := by have := mem_range.mp (reflectN_subset B hy); omega
    refine mem_weightedImage.mpr ⟨N-x,(mem_reflectN hA hx').mp hx,
      N-y,(mem_reflectN hB hy').mp hy,?_⟩
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    have Hx := Nat.mul_le_mul_left u hx'
    have Hy := Nat.mul_le_mul_left v hy'
    rw [Nat.add_mul] at he ht
    omega
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := mem_weightedImage.mp h
    have hx' : x≤N := by have := mem_range.mp (hA hx); omega
    have hy' : y≤N := by have := mem_range.mp (hB hy); omega
    refine mem_weightedImage.mpr ⟨N-x,mem_image.mpr ⟨x,hx,rfl⟩,
      N-y,mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.add_mul]
    have Hx := Nat.mul_le_mul_left u hx'
    have Hy := Nat.mul_le_mul_left v hy'
    omega

theorem normImage_reflection {N u v : ℕ} {A : Finset ℕ}
    (hA:A⊆range (N+1)) (neg : Bool) {t : ℕ} (ht:t≤(u+v)*N) :
    (u+v)*N-t∈normImage u v neg N (reflectN N A) ↔ t∈normImage u v neg N A := by
  cases neg
  · exact weightedImage_reflection hA hA ht
  · unfold normImage
    simp only [ite_true]
    simpa only [reflectN_involutive hA] using
      (weightedImage_reflection hA (reflectN_subset A) ht)

theorem fringePattern_reflection {q K N : ℕ} {A : Finset ℕ} {L R : Finset (ZMod q)}
    (hA:A⊆range (N+1)) (hK:K≤N) (hf:fringePattern q K N A L R) :
    fringePattern q K N (reflectN N A) R L := by
  intro x hx
  have hxN : x≤N := hx.trans hK
  rw [mem_reflectN hA hxN,mem_reflectN hA (by omega),Nat.sub_sub_self hxN]
  exact ⟨(hf x hx).2,(hf x hx).1⟩

theorem fullStrips_reflection {K J N : ℕ} {A : Finset ℕ}
    (hA:A⊆range (N+1)) (hJ:J≤N) (hs:fullStrips K J N A) :
    fullStrips K J N (reflectN N A) := by
  intro x hx hx'
  have hxN : x≤N := hx'.trans hJ
  rw [mem_reflectN hA hxN,mem_reflectN hA (by omega),Nat.sub_sub_self hxN]
  exact (hs x hx hx').symm

/-- Complete residues on prescribed fringes lift through the interior of the
repeated block. -/
theorem weighted_fringe_lift {q M u v t : ℕ} [Fact q.Prime]
    (hu:0<u) (hv:0<v) (hc:Nat.Coprime u v) (hM:u≤M-1 ∧ v≤M-1)
    (X Y : Finset ℕ) (L R : Finset (ZMod q))
    (hX:∀ x≤q*M-1, (x:ZMod q)∈L → x∈X)
    (hY:∀ y≤q*M-1, (y:ZMod q)∈R → y∈Y)
    (hres:∀ z : ZMod q,z∈image2 (u:ZMod q) (v:ZMod q) L R)
    (ht:q*(u*v+u+v)≤t) (ht':t≤(u+v)*(q*M-1)-q*(u*v+u+v)) :
    t∈weightedImage u v X Y := by
  have hq : 0<q := (Fact.out : q.Prime).pos
  have hM0 : 0<M := by omega
  have hK0 : 1≤q*M := Nat.mul_pos hq hM0
  obtain ⟨i,hi,j,hj,hij⟩ := mem_image2.mp (hres (t:ZMod q))
  have hiV : i.val<q := ZMod.val_lt i
  have hjV : j.val<q := ZMod.val_lt j
  have hdiv : (q:ℤ) ∣ (t:ℤ)-((u:ℤ)*i.val+v*j.val) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hij,sub_self]
  have hM' : (u:ℤ)≤(M:ℤ)-1 ∧ (v:ℤ)≤(M:ℤ)-1 := by
    constructor <;> omega
  have htI : (q:ℤ)*((u:ℤ)*v+u+v)≤t := by exact_mod_cast ht
  have ht'I : (t:ℤ)≤((u:ℤ)+v)*((q:ℤ)*M-1)-q*((u:ℤ)*v+u+v) := by
    have h : t+q*(u*v+u+v)≤(u+v)*(q*M-1) := by omega
    have H : (t:ℤ)+q*((u:ℤ)*v+u+v)≤((u:ℤ)+v)*((q:ℤ)*M-1) := by
      exact_mod_cast (show t+q*(u*v+u+v)≤(u+v)*(q*M-1) from h)
    omega
  obtain ⟨x,y,hx0,hx1,hy0,hy1,hxd,hyd,he⟩ :=
    residue_block_lift u v hu hv hc q M i.val j.val t (by exact_mod_cast hq) hM'
      ⟨by positivity,by exact_mod_cast hiV⟩ ⟨by positivity,by exact_mod_cast hjV⟩
      hdiv htI ht'I
  have hx : x.toNat≤q*M-1 := by omega
  have hy : y.toNat≤q*M-1 := by omega
  have hxres : (x.toNat:ZMod q)=i := by
    have h : ((x:ℤ):ZMod q)=((i.val:ℤ):ZMod q) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by simpa using dvd_neg.mpr hxd)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h
    rw [←Int.toNat_of_nonneg hx0,Int.cast_natCast] at h
    exact h
  have hyres : (y.toNat:ZMod q)=j := by
    have h : ((y:ℤ):ZMod q)=((j.val:ℤ):ZMod q) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by simpa using dvd_neg.mpr hyd)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h
    rw [←Int.toNat_of_nonneg hy0,Int.cast_natCast] at h
    exact h
  refine mem_weightedImage.mpr ⟨x.toNat,hX _ hx (hxres ▸ hi),y.toNat,hY _ hy (hyres ▸ hj),?_⟩
  rw [←Int.toNat_of_nonneg hx0,←Int.toNat_of_nonneg hy0] at he
  exact_mod_cast he

/-- Full strips represent the intervening weighted interval. -/
theorem weighted_strip_lift {K J u v t : ℕ} (hu:0<u) (hv:0<v) (hc:Nat.Coprime u v)
    (hJ:u≤J-K-1 ∧ v≤J-K-1) (X Y : Finset ℕ)
    (hX:∀ x,K<x → x≤J → x∈X) (hY:∀ y,K<y → y≤J → y∈Y)
    (ht:(u+v)*(K+1)+u*v≤t) (ht':t≤(u+v)*J-u*v) :
    t∈weightedImage u v X Y := by
  let H : ℤ := (J:ℤ)-K-1
  let T : ℤ := (t:ℤ)-((u:ℤ)+v)*(K+1)
  have hH : (u:ℤ)≤H ∧ (v:ℤ)≤H := by dsimp [H]; constructor <;> omega
  have htI : (u:ℤ)*v≤T := by
    have H' : ((u:ℤ)+v)*(K+1)+(u:ℤ)*v≤t := by exact_mod_cast ht
    dsimp [T]; omega
  have ht'I : T≤((u:ℤ)+v)*H-u*v := by
    have h : t+u*v≤(u+v)*J := by omega
    have H' : (t:ℤ)+(u:ℤ)*v≤((u:ℤ)+v)*J := by exact_mod_cast h
    dsimp [T,H]
    nlinarith
  obtain ⟨x,y,hx0,hx1,hy0,hy1,he⟩ := interval_full u v hu hv hc H T htI ht'I hH
  have hxJ : K+1+x.toNat≤J := by dsimp [H] at hx1; omega
  have hyJ : K+1+y.toNat≤J := by dsimp [H] at hy1; omega
  refine mem_weightedImage.mpr ⟨K+1+x.toNat,hX _ (by omega) hxJ,
    K+1+y.toNat,hY _ (by omega) hyJ,?_⟩
  have e : (u:ℤ)*(K+1+x.toNat)+(v:ℤ)*(K+1+y.toNat)=t := by
    rw [Int.toNat_of_nonneg hx0,Int.toNat_of_nonneg hy0]
    dsimp [T] at he
    linear_combination he
  exact_mod_cast e

theorem norm_fringe_lift {q M K N u v t : ℕ} [Fact q.Prime]
    (hu:0<u) (hv:0<v) (hc:Nat.Coprime u v) (hM:u≤M-1 ∧ v≤M-1)
    (hK:K=q*M-1) (hKN:K≤N) (A : Finset ℕ) (neg : Bool)
    (L R : Finset (ZMod q)) (hA:A⊆range (N+1))
    (hf:fringePattern q K N A L R)
    (hres:∀ z : ZMod q,z∈low2 (u:ZMod q) (v:ZMod q) neg L R)
    (ht:q*(u*v+u+v)≤t) (ht':t≤(u+v)*K-q*(u*v+u+v)) :
    t∈normImage u v neg N A := by
  subst K
  cases neg
  · exact weighted_fringe_lift hu hv hc hM A A L L
      (fun x hx hm=>(hf x hx).1.mpr hm) (fun y hy hm=>(hf y hy).1.mpr hm)
      hres ht ht'
  · exact weighted_fringe_lift hu hv hc hM A (reflectN N A) L R
      (fun x hx hm=>(hf x hx).1.mpr hm)
      (fun y hy hm=>(mem_reflectN hA (hy.trans hKN)).mpr ((hf y hy).2.mpr hm))
      hres ht ht'

theorem norm_strip_lift {K J N u v t : ℕ}
    (hu:0<u) (hv:0<v) (hc:Nat.Coprime u v)
    (hJ:u≤J-K-1 ∧ v≤J-K-1) (hJN:J≤N) (A : Finset ℕ) (neg : Bool)
    (hA:A⊆range (N+1)) (hs:fullStrips K J N A)
    (ht:(u+v)*(K+1)+u*v≤t) (ht':t≤(u+v)*J-u*v) :
    t∈normImage u v neg N A := by
  cases neg
  · exact weighted_strip_lift hu hv hc hJ A A
      (fun x hx hj=>(hs x hx hj).1) (fun x hx hj=>(hs x hx hj).1) ht ht'
  · exact weighted_strip_lift hu hv hc hJ A (reflectN N A)
      (fun x hx hj=>(hs x hx hj).1)
      (fun x hx hj=>(mem_reflectN hA (hj.trans hJN)).mpr (hs x hx hj).2)
      ht ht'

def fringeExceptions (q u v K : ℕ) : Finset ℕ :=
  range (q*(u*v+u+v)) ∪
    Ico ((u+v)*K-q*(u*v+u+v)+1) ((u+v)*(K+1)+u*v)

theorem fringeExceptions_card {q u v K : ℕ} (hD:q*(u*v+u+v)≤(u+v)*K) :
    (fringeExceptions q u v K).card≤2*(q*(u*v+u+v))+(u+v)+u*v+1 := by
  unfold fringeExceptions
  refine (card_union_le _ _).trans ?_
  rw [card_range,Nat.card_Ico]
  rw [Nat.mul_add (u+v) K 1,Nat.mul_one]
  omega

theorem lower_fringe_outside_exceptions {q M K J N u v t : ℕ} [Fact q.Prime]
    (hu:0<u) (hv:0<v) (hc:Nat.Coprime u v) (hM:u≤M-1 ∧ v≤M-1)
    (hK:K=q*M-1) (hKN:K≤N) (hJ:u≤J-K-1 ∧ v≤J-K-1) (hJN:J≤N)
    (A : Finset ℕ) (neg : Bool) (L R : Finset (ZMod q)) (hA:A⊆range (N+1))
    (hf:fringePattern q K N A L R) (hs:fullStrips K J N A)
    (hres:∀ z : ZMod q,z∈low2 (u:ZMod q) (v:ZMod q) neg L R)
    (ht:t≤(u+v)*J-u*v) (hgood:t∉fringeExceptions q u v K) :
    t∈normImage u v neg N A := by
  simp only [fringeExceptions,mem_union,mem_range,mem_Ico,not_or] at hgood
  by_cases htK : t≤(u+v)*K-q*(u*v+u+v)
  · exact norm_fringe_lift hu hv hc hM hK hKN A neg L R hA hf hres
      (Nat.le_of_not_gt hgood.1) htK
  · exact norm_strip_lift hu hv hc hJ hJN A neg hA hs (by omega) ht

/-- All but a bounded number of image points occur once both prescribed fringes
and the central coverage event hold. The bound is independent of M,J,N. -/
theorem good_fringe_holes_bound {q M K J N u v : ℕ} [Fact q.Prime]
    (hu:0<u) (hv:0<v) (hc:Nat.Coprime u v) (hM:u≤M-1 ∧ v≤M-1)
    (hK:K=q*M-1) (hD:q*(u*v+u+v)≤(u+v)*K)
    (hJ:u≤J-K-1 ∧ v≤J-K-1) (hJN:2*J≤N)
    (A : Finset ℕ) (neg : Bool) (L R : Finset (ZMod q)) (hA:A⊆range (N+1))
    (hf:fringePattern q K N A L R) (hs:fullStrips K J N A)
    (hlow:∀ z : ZMod q,z∈low2 (u:ZMod q) (v:ZMod q) neg L R)
    (hhigh:∀ z : ZMod q,z∈low2 (u:ZMod q) (v:ZMod q) neg R L)
    (hmiddle:∀ t, (u+v)*J-u*v≤t →
      t≤(u+v)*N-((u+v)*J-u*v) → t∈normImage u v neg N A) :
    (holes N u v neg A).card≤2*(2*(q*(u*v+u+v))+(u+v)+u*v+1) := by
  let E := fringeExceptions q u v K
  have hKN : K≤N := by omega
  have hJ' : J≤N := by omega
  have hsub : holes N u v neg A ⊆ E ∪ reflectN ((u+v)*N) E := by
    intro t ht
    obtain ⟨htR,htnot⟩ := mem_sdiff.mp ht
    have htN : t≤(u+v)*N := by have := mem_range.mp htR; omega
    by_cases htl : t≤(u+v)*J-u*v
    · by_contra hn
      have htE : t∉E := fun h=>hn (mem_union_left _ h)
      exact htnot (lower_fringe_outside_exceptions hu hv hc hM hK hKN hJ hJ'
        A neg L R hA hf hs hlow htl htE)
    · by_cases hth : t≤(u+v)*N-((u+v)*J-u*v)
      · exact False.elim (htnot (hmiddle t (by omega) hth))
      · by_contra hn
        let t' := (u+v)*N-t
        have ht'E : t'∉E := by
          intro h
          apply hn
          refine mem_union_right _ (mem_image.mpr ⟨t',h,?_⟩)
          dsimp [t']
          omega
        have ht' : t'≤(u+v)*J-u*v := by dsimp [t']; omega
        have hmem : t'∈normImage u v neg N (reflectN N A) :=
          lower_fringe_outside_exceptions hu hv hc hM hK hKN hJ hJ'
            (reflectN N A) neg R L (reflectN_subset A)
            (fringePattern_reflection hA hKN hf) (fullStrips_reflection hA hJ' hs)
            hhigh ht' ht'E
        exact htnot ((normImage_reflection hA neg htN).mp hmem)
  calc
    _ ≤ (E ∪ reflectN ((u+v)*N) E).card := card_le_card hsub
    _ ≤ E.card+(reflectN ((u+v)*N) E).card := card_union_le _ _
    _ ≤ E.card+E.card := Nat.add_le_add_left card_image_le _
    _ ≤ _ := by
      have H := fringeExceptions_card hD
      change E.card≤_ at H
      omega

/-- Any omitted modular residue produces M distinct missing image values,
using only coordinates inside the prescribed fringes. -/
theorem missing_fringe_holes {q M K N u v : ℕ} [Fact q.Prime]
    (hu:0<u) (hv:0<v) (hK:q*M-1≤K) (hKN:K≤N)
    (A : Finset ℕ) (neg : Bool) (L R : Finset (ZMod q)) (hA:A⊆range (N+1))
    (hf:fringePattern q K N A L R)
    (z : ZMod q) (hz:z∉low2 (u:ZMod q) (v:ZMod q) neg L R) :
    M≤(holes N u v neg A).card := by
  have hq : 0<q := (Fact.out : q.Prime).pos
  let a : Fin M→ℕ := fun i=>z.val+q*i.val
  have ha : Injective a := by
    intro i j h
    apply Fin.ext
    have H : q*i.val=q*j.val := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hq H
  have hsub : univ.image a ⊆ holes N u v neg A := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have htK : a i≤K := by
      have hzv := ZMod.val_lt z
      have H := Nat.mul_le_mul_left q (show i.val+1≤M by omega)
      rw [Nat.mul_add,Nat.mul_one] at H
      dsimp [a]
      omega
    have htN : a i≤N := htK.trans hKN
    refine mem_sdiff.mpr ⟨mem_range.mpr ?_,?_⟩
    · have hN : N≤(u+v)*N := by
        simpa using Nat.mul_le_mul_right N (show 1≤u+v by omega)
      omega
    · intro hmem
      obtain ⟨x,hx,y,hy,he⟩ := mem_weightedImage.mp hmem
      have hxK : x≤K := by
        have H : x≤u*x := by simpa using Nat.mul_le_mul_right x (show 1≤u by omega)
        omega
      have hyK : y≤K := by
        have H : y≤v*y := by simpa using Nat.mul_le_mul_right y (show 1≤v by omega)
        omega
      have hxf := (hf x hxK).1.mp hx
      have hyf : (y:ZMod q)∈if neg then R else L := by
        cases neg
        · exact (hf y hyK).1.mp hy
        · exact (hf y hyK).2.mp ((mem_reflectN hA (hyK.trans hKN)).mp hy)
      apply hz
      refine mem_image2.mpr ⟨(x:ZMod q),hxf,(y:ZMod q),hyf,?_⟩
      have H : (u:ZMod q)*(x:ZMod q)+(v:ZMod q)*(y:ZMod q)=(a i:ZMod q) := by
        simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun n:ℕ => (n:ZMod q)) he
      rw [H]
      simp [a]
  have H := card_le_card hsub
  rwa [card_image_of_injective _ ha,card_univ,Fintype.card_fin] at H

/-- Cardinal comparison is exactly reversed hole comparison for equal total
coefficient weight. -/
theorem image_card_gt_of_holes_lt {N u v a b : ℕ} {A : Finset ℕ}
    (hA:A⊆range (N+1)) (neg neg' : Bool) (hS:u+v=a+b)
    (hh:(holes N u v neg A).card<(holes N a b neg' A).card) :
    (normImage a b neg' N A).card<(normImage u v neg N A).card := by
  have h1 := card_sdiff_add_card_eq_card (normImage_subset (u:=u) (v:=v) neg hA)
  have h2 := card_sdiff_add_card_eq_card (normImage_subset (u:=a) (v:=b) neg' hA)
  change (holes N u v neg A).card+(normImage u v neg N A).card=(range ((u+v)*N+1)).card at h1
  change (holes N a b neg' A).card+(normImage a b neg' N A).card=(range ((a+b)*N+1)).card at h2
  rw [hS] at h1
  omega

#print axioms good_fringe_holes_bound
#print axioms missing_fringe_holes
#print axioms image_card_gt_of_holes_lt
/-- The actual signed binary image on integer input values. -/
def literalImage (u v : ℕ) (neg : Bool) (A : Finset ℕ) : Finset ℤ :=
  (A.product A).image (fun xy=>(u:ℤ)*xy.1+(if neg then -(v:ℤ) else (v:ℤ))*xy.2)

theorem mem_literalImage {u v : ℕ} {neg : Bool} {A : Finset ℕ} {z : ℤ} :
    z∈literalImage u v neg A ↔
      ∃ x∈A, ∃ y∈A,(u:ℤ)*x+(if neg then -(v:ℤ) else (v:ℤ))*y=z := by
  simp [literalImage,and_assoc]

/-- Reflection and a constant translation preserve the image cardinality
of the signed form. -/
theorem normImage_card_literal {N u v : ℕ} (neg : Bool) {A : Finset ℕ}
    (hA:A⊆range (N+1)) :
    (normImage u v neg N A).card=(literalImage u v neg A).card := by
  let shift : ℤ := if neg then (v:ℤ)*N else 0
  let f : ℕ→ℤ := fun t=>(t:ℤ)-shift
  have hf : Injective f := by
    intro x y he
    change (x:ℤ)-shift=(y:ℤ)-shift at he
    omega
  have heq : (normImage u v neg N A).image f = literalImage u v neg A := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,he⟩ := mem_weightedImage.mp ht
      cases neg
      · refine mem_literalImage.mpr ⟨x,hx,y,hy,?_⟩
        have h : (u:ℤ)*x+(v:ℤ)*y=t := by exact_mod_cast he
        simpa [f,shift] using h
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
        refine mem_literalImage.mpr ⟨x,hx,w,hw,?_⟩
        have hwN : w≤N := by have := mem_range.mp (hA hw); omega
        have h : (u:ℤ)*x+(v:ℤ)*((N-w:ℕ):ℤ)=t := by exact_mod_cast he
        rw [Int.natCast_sub hwN] at h
        simp only [f,shift,ite_true]
        nlinarith
    · intro hz
      obtain ⟨x,hx,y,hy,he⟩ := mem_literalImage.mp hz
      cases neg
      · refine mem_image.mpr ⟨u*x+v*y,mem_weightedImage.mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
        simpa [f,shift] using he
      · refine mem_image.mpr ⟨u*x+v*(N-y),
          mem_weightedImage.mpr ⟨x,hx,N-y,mem_image.mpr ⟨y,hy,rfl⟩,rfl⟩,?_⟩
        have hyN : y≤N := by have := mem_range.mp (hA hy); omega
        simp only [f,shift,ite_true,Nat.cast_add,Nat.cast_mul,Int.natCast_sub hyN]
        simp only [ite_true] at he
        nlinarith
  rw [←heq,card_image_of_injective _ hf]

#print axioms normImage_card_literal
end
end DenseBinary
