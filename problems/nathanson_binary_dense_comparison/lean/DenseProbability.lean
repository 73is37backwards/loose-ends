module

public import problems.nathanson_binary_dense_comparison.lean.Interval
public import problems.nathanson_binary_dense_comparison.lean.Matching
public import problems.nathanson_binary_dense_comparison.lean.FringeTransfer
public import problems.nathanson_binary_dense_comparison.lean.TailBounds
public import problems.nathanson_binary_dense_comparison.lean.FringeProbability
public import problems.nathanson_binary_dense_comparison.lean.Coupling

@[expose] public section

namespace DenseBinary
open Finset Function NathansonComparison DenseBinary.Fringe
noncomputable section
set_option maxHeartbeats 1500000
local instance denseBoxPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Uniform subsets as fair bit vectors, with coordinates indexed by [0,N]. -/
def bitSet (N : ℕ) (ω : Fin (N+1)→Bool) : Finset ℕ :=
  (univ.filter (fun i=>ω i=true)).image Fin.val

theorem mem_bitSet {N : ℕ} {ω : Fin (N+1)→Bool} {x : ℕ} :
    x∈bitSet N ω ↔ ∃ i : Fin (N+1),i.val=x ∧ ω i=true := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact ⟨i,he,(mem_filter.mp hi).2⟩
  · rintro ⟨i,he,hi⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,he⟩

theorem bitSet_subset (N : ℕ) (ω : Fin (N+1)→Bool) :
    bitSet N ω⊆range (N+1) := by
  intro x hx
  obtain ⟨i,rfl,_⟩ := mem_bitSet.mp hx
  exact mem_range.mpr i.isLt

theorem mem_bitSet_of_true {N : ℕ} {ω : Fin (N+1)→Bool} {i : Fin (N+1)}
    (hi : ω i=true) : i.val∈bitSet N ω :=
  mem_bitSet.mpr ⟨i,rfl,hi⟩

theorem true_of_mem_bitSet {N : ℕ} {ω : Fin (N+1)→Bool} {i : Fin (N+1)}
    (hi : i.val∈bitSet N ω) : ω i=true := by
  obtain ⟨j,hj,hjω⟩ := mem_bitSet.mp hi
  rwa [show j=i from Fin.ext hj] at hjω

/-- Matching bound for any random transformation of bits that preserves
present bits in the allowed central box.  The integer C is the left cutoff
(length of the excluded part of either end of the ground set). -/
theorem miss_bound_box (N u v C t : ℕ) (hu : 0<u) (hv : 0<v) (hc : Nat.Coprime u v)
    (hN : 2*C≤N) (ht : (u+v)*C≤t) (ht' : t≤(u+v)*(N-C))
    (negative : Bool)
    (P : (Fin (N+1)→Bool)→Fin (N+1)→Bool)
    (hP : ∀ ω i, C ≤ i.val → i.val≤N-C → ω i=true → P ω i=true) :
    let H:=N-2*C
    let T:=t-(u+v)*C
    let r:=min T (min ((u+v)*H-T) (min u v*H))/(4*u*v)
    prob (fun ω : Fin (N+1)→Bool=>t∉normImage u v negative N (bitSet N (P ω))) ≤ (3/4:ℝ)^r := by
  classical
  let H := N-2*C
  let T := t-(u+v)*C
  let W := min T (min ((u+v)*H-T) (min u v*H))
  let r := W/(4*u*v)
  have hH : (2*C+H)=N := by omega
  have hT : T+(u+v)*C=t := by omega
  have hTH : T≤(u+v)*H := by
    have H1 : N-C=H+C := by omega
    rw [H1,mul_add] at ht'
    omega
  have hrW : 4*r*u*v≤W := by
    dsimp [r]
    have h := Nat.div_mul_le_self W (4*u*v)
    nlinarith
  have hm0 : 4*r*u*v≤T := hrW.trans (min_le_left _ _)
  have hm1 : 4*r*u*v≤(u+v)*H-T := hrW.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm2 : 4*r*u*v≤u*H := by
    refine hrW.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    exact Nat.mul_le_mul_right _ (min_le_left _ _)
  have hm3 : 4*r*u*v≤v*H := by
    refine hrW.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    exact Nat.mul_le_mul_right _ (min_le_right _ _)
  obtain ⟨a,b,ha,hb,hab⟩ := bounded_solutions u v hu hv hc (H:ℤ) (T:ℤ) (4*r)
    (by exact_mod_cast hm0) (by exact_mod_cast hm1) (by exact_mod_cast hm2) (by exact_mod_cast hm3)
  have hA (i : Fin (4*r)) : (a i).toNat≤H := by
    have H1 := (hab i).2.1
    omega
  have hB (i : Fin (4*r)) : (b i).toNat≤H := by
    have H1 := (hab i).2.2.2.1
    omega
  let X : Fin (4*r)→Fin (N+1) := fun i=>⟨C+(a i).toNat,by have := hA i; omega⟩
  let Y : Fin (4*r)→Fin (N+1) := fun i=>⟨if negative then N-(C+(b i).toNat) else C+(b i).toNat,by
    have := hB i
    split <;> omega⟩
  have hX : Injective X := by
    intro i j h
    apply ha
    have H1 := congrArg Fin.val h
    change C+(a i).toNat=C+(a j).toNat at H1
    have Hi := (hab i).1
    have Hj := (hab j).1
    omega
  have hY : Injective Y := by
    intro i j h
    apply hb
    have H1 := congrArg Fin.val h
    change (if negative then N-(C+(b i).toNat) else C+(b i).toNat)=
      (if negative then N-(C+(b j).toNat) else C+(b j).toNat) at H1
    have Hi := (hab i).2.2.1
    have Hj := (hab j).2.2.1
    have HBi := hB i
    have HBj := hB j
    cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] at H1 <;> omega
  have hXbounds (i : Fin (4*r)) : C≤(X i).val ∧ (X i).val≤N-C := by
    change C≤C+(a i).toNat ∧ C+(a i).toNat≤N-C
    have := hA i
    omega
  have hYbounds (i : Fin (4*r)) : C≤(Y i).val ∧ (Y i).val≤N-C := by
    change C≤(if negative then N-(C+(b i).toNat) else C+(b i).toNat) ∧
      (if negative then N-(C+(b i).toNat) else C+(b i).toNat)≤N-C
    have := hB i
    cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have representation (i : Fin (4*r)) (ω : Fin (N+1)→Bool)
      (hx : ω (X i)=true) (hy : ω (Y i)=true) :
      t∈normImage u v negative N (bitSet N (P ω)) := by
    have hpx : (X i).val∈bitSet N (P ω) := mem_bitSet_of_true <|
      hP ω (X i) (hXbounds i).1 (hXbounds i).2 hx
    have hpy : (Y i).val∈bitSet N (P ω) := mem_bitSet_of_true <|
      hP ω (Y i) (hYbounds i).1 (hYbounds i).2 hy
    have heq : u*(C+(a i).toNat)+v*(C+(b i).toNat)=t := by
      have ha0 := (hab i).1
      have hb0 := (hab i).2.2.1
      have heqZ := (hab i).2.2.2.2
      have Heq : u*(a i).toNat+v*(b i).toNat=T := by
        exact_mod_cast (show (u:ℤ)*((a i).toNat:ℤ)+v*((b i).toNat:ℤ)=T by simpa [Int.toNat_of_nonneg ha0,Int.toNat_of_nonneg hb0] using heqZ)
      nlinarith
    unfold normImage weightedImage
    apply mem_image.mpr
    refine ⟨((X i).val,C+(b i).toNat),?_,?_⟩
    · apply mem_product.mpr
      refine ⟨hpx,?_⟩
      cases negative
      · simpa [Y] using hpy
      · simp only [ite_true]
        unfold reflectN
        apply mem_image.mpr
        refine ⟨(Y i).val,hpy,?_⟩
        change N-(N-(C+(b i).toNat))=C+(b i).toNat
        have := hB i
        omega
    · exact heq
  obtain ⟨Q,hQ,hQr,hdis⟩ := matching_four X Y hX hY univ r (by simp)
  let S : Q→Finset (Fin (N+1)) := fun i=>{X i,Y i}
  have hS : Pairwise (fun i j=>Disjoint (S i) (S j)) := by
    intro i j hij
    apply hdis i i.property j j.property
    intro h
    exact hij (Subtype.ext h)
  have hcS (i : Q) : (S i).card≤2 := by
    exact (card_insert_le _ _).trans (by simp)
  change prob (fun ω : Fin (N+1)→Bool=>t∉normImage u v negative N (bitSet N (P ω)))≤(3/4:ℝ)^r
  calc
    _ ≤ prob (fun ω : Fin (N+1)→Bool=>∀ i : Q,¬∀ z∈S i,ω z=true) := by
      apply prob_mono
      intro ω h i hi
      apply h
      exact representation i ω (hi _ (by simp [S])) (hi _ (by simp [S]))
    _ ≤ (1-(1/2:ℝ)^2)^(Fintype.card Q) := prob_no_patterns_le S (fun _ _=>true) hS 2 hcS
    _ = _ := by rw [Fintype.card_coe,hQr]; norm_num

/-- Event that all targets in the middle after excluding a box-end cutoff
are represented. -/
def middleFullBox (N u v C T : ℕ) (negative : Bool)
    (A : Finset ℕ) : Prop :=
  ∀ j∈Icc T ((u+v)*(N-2*C)-T),
    (u+v)*C+j∈normImage u v negative N A

theorem middle_failure_le (N u v C T : ℕ) (hu : 0<u) (hv : 0<v) (hc : Nat.Coprime u v)
    (hN : 2*C≤N) (negative : Bool)
    (P : (Fin (N+1)→Bool)→Fin (N+1)→Bool)
    (hP : ∀ ω i, C ≤ i.val → i.val≤N-C → ω i=true → P ω i=true) :
    let H:=N-2*C
    let d:=4*u*v
    prob (fun ω : Fin (N+1)→Bool=> ¬middleFullBox N u v C T negative (bitSet N (P ω))) ≤
      2*d*(3/4:ℝ)^(T/d)/(1-3/4)+(((u+v)*H:ℕ)+1)*(3/4:ℝ)^((min u v*H)/d) := by
  classical
  let H := N-2*C
  let B := (u+v)*H
  let d := 4*u*v
  let M := min u v*H
  let I := Icc T (B-T)
  let fail : I→(Fin (N+1)→Bool)→Prop :=
    fun j ω => (u+v)*C+j.val∉normImage u v negative N (bitSet N (P ω))
  have hfail (j : I) : prob (fail j) ≤ (3/4:ℝ)^(min j.val (min (B-j.val) M)/d) := by
    have hj := mem_Icc.mp j.property
    have hjB : j.val≤B := by omega
    have hT : (u+v)*C+j.val≤(u+v)*(N-C) := by
      have H1 : N-C=H+C := by omega
      rw [H1,mul_add]
      simpa [Nat.add_comm] using add_le_add_right hjB ((u+v)*C)
    have HH := miss_bound_box N u v C ((u+v)*C+j.val) hu hv hc hN
      (by omega) hT negative P hP
    simpa [fail,H,B,d,M] using HH
  have heq : prob (fun ω : Fin (N+1)→Bool=> ¬middleFullBox N u v C T negative (bitSet N (P ω))) =
      prob (fun ω => ∃ j : I,fail j ω) := by
    apply prob_congr
    intro ω
    simp [middleFullBox,fail,I,B,H,not_forall,exists_prop,and_assoc]
  rw [heq]
  calc
    _ ≤ ∑ j : I,prob (fail j) := prob_exists_le fail
    _ ≤ ∑ j : I,(3/4:ℝ)^(min j.val (min (B-j.val) M)/d) := sum_le_sum fun j _=>hfail j
    _ = ∑ j∈Icc T (B-T),(3/4:ℝ)^(min j (min (B-j) M)/d) := by
      exact Finset.sum_coe_sort I (fun j : ℕ=>(3/4:ℝ)^(min j (min (B-j) M)/d))
    _ ≤ _ := fringe_tail_sum (3/4:ℝ) (by norm_num) (by norm_num) d (by positivity) B T M

/-- All indices within the two extended fringe strips are prescribed. -/
def fixedSlots (N J : ℕ) : Finset (Fin (N+1)) :=
  univ.filter (fun i=>i.val≤J ∨ N-i.val≤J)

def fixedBits (q N K : ℕ) (L R : Finset (ZMod q)) (i : Fin (N+1)) : Bool :=
  if i.val≤K then decide ((i.val:ZMod q)∈L) else
  if N-i.val≤K then decide (((N-i.val:ℕ):ZMod q)∈R) else true

theorem fixedSlots_card_le (N J : ℕ) : (fixedSlots N J).card≤2*(J+1) := by
  let A : Finset (Fin (N+1)) := univ.filter (fun i=>i.val≤J)
  let B : Finset (Fin (N+1)) := univ.filter (fun i=>N-i.val≤J)
  have he : fixedSlots N J=A∪B := by ext i; simp [fixedSlots,A,B]
  have hA : A.card≤J+1 := by
    have H := card_le_card_of_injOn (s:=A) (t:=range (J+1)) Fin.val
      (fun i hi=>mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
      (fun i _ j _ h=>Fin.ext h)
    simpa using H
  have hB : B.card≤J+1 := by
    have H := card_le_card_of_injOn (s:=B) (t:=range (J+1)) (fun i=>N-i.val)
      (fun i hi=>mem_range.mpr (by change N-i.val<J+1; have := (mem_filter.mp hi).2; omega))
      (fun i _ j _ h=>Fin.ext (by change N-i.val=N-j.val at h; have hi := i.isLt; have hj := j.isLt; omega))
    simpa using H
  rw [he]
  have := card_union_le A B
  omega

theorem override_forces_fringe (q N K J : ℕ) (hKJ : K≤J) (hJN : 2*J<N)
    (L R : Finset (ZMod q)) (ω : Fin (N+1)→Bool) :
    let P:=overrideBits (fixedSlots N J) (fixedBits q N K L R) ω
    fringePattern q K N (bitSet N P) L R ∧ fullStrips K J N (bitSet N P) := by
  dsimp
  constructor
  · intro x hx
    let i : Fin (N+1) := ⟨x,by omega⟩
    let j : Fin (N+1) := ⟨N-x,by omega⟩
    have hi : i∈fixedSlots N J := by simp [fixedSlots,i,show x≤J by omega]
    have hj : j∈fixedSlots N J := mem_filter.mpr ⟨mem_univ _,Or.inr (by dsimp [j]; omega)⟩
    have hix : i.val≤K := hx
    have hjx : ¬j.val≤K := by dsimp [j]; omega
    have hji : N-j.val=x := by dsimp [j]; omega
    constructor
    · change i.val∈bitSet N _ ↔ (x:ZMod q)∈L
      rw [show (i.val∈bitSet N (overrideBits (fixedSlots N J) (fixedBits q N K L R) ω)) ↔
        overrideBits (fixedSlots N J) (fixedBits q N K L R) ω i=true from
          ⟨true_of_mem_bitSet,mem_bitSet_of_true⟩]
      simp [overrideBits,hi,fixedBits,hix,i]
    · change j.val∈bitSet N _ ↔ (x:ZMod q)∈R
      rw [show (j.val∈bitSet N (overrideBits (fixedSlots N J) (fixedBits q N K L R) ω)) ↔
        overrideBits (fixedSlots N J) (fixedBits q N K L R) ω j=true from
          ⟨true_of_mem_bitSet,mem_bitSet_of_true⟩]
      simp only [overrideBits,hj,ite_true,fixedBits,hjx,ite_false,hji,hx,decide_eq_true_eq]
  · intro x hx hJ
    let i : Fin (N+1) := ⟨x,by omega⟩
    let j : Fin (N+1) := ⟨N-x,by omega⟩
    have hi : i∈fixedSlots N J := by simp [fixedSlots,i,hJ]
    have hj : j∈fixedSlots N J := mem_filter.mpr ⟨mem_univ _,Or.inr (by dsimp [j]; omega)⟩
    have hix : ¬i.val≤K := by dsimp [i]; omega
    have hix' : ¬N-i.val≤K := by dsimp [i]; omega
    have hjx : ¬j.val≤K := by dsimp [j]; omega
    have hjx' : ¬N-j.val≤K := by dsimp [j]; omega
    exact ⟨mem_bitSet_of_true (i:=i) (by simp [overrideBits,hi,fixedBits,hix,hix']),
      mem_bitSet_of_true (i:=j) (by simp [overrideBits,hj,fixedBits,hjx,hjx'])⟩

theorem override_preserves_middle (q N K J : ℕ) (L R : Finset (ZMod q))
    (ω : Fin (N+1)→Bool) (i : Fin (N+1)) :
    K+1 ≤ i.val → i.val≤N-(K+1) → ω i=true →
      overrideBits (fixedSlots N J) (fixedBits q N K L R) ω i=true := by
  intro hi hj hω
  have hix : ¬i.val≤K := by omega
  have hjx : ¬N-i.val≤K := by omega
  by_cases h : i∈fixedSlots N J
  · simp [overrideBits,h,fixedBits,hix,hjx]
  · simp [overrideBits,h,hω]

#print axioms miss_bound_box
#print axioms middle_failure_le
#print axioms fixedSlots_card_le
#print axioms override_forces_fringe
#print axioms override_preserves_middle
end
end DenseBinary
