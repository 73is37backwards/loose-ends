module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

open Finset Function
namespace CrootBSG
noncomputable section

abbrev Cube (n L:ℕ) := Fin n → Fin L

def digitSum {n:ℕ} (L:ℕ) (a:Fin n→ℤ):ℤ := ∑ i,a i*((L+1:ℕ):ℤ)^i.val

def encode {n L:ℕ} (a:Cube n L):ℤ := ∑ i,(a i).val * ((L+1:ℕ):ℤ)^i.val

def negBasis {n:ℕ} (L:ℕ)(i:Fin n):ℤ := -((L+1:ℕ):ℤ)^i.val

def A (n L:ℕ):Finset ℤ := univ.image (encode : Cube n L→ℤ)

def B (n L:ℕ):Finset ℤ := univ.image (negBasis L : Fin n→ℤ)

/-- Split off the least significant digit. -/
theorem digitSum_succ {n L : ℕ} (a:Fin (n+1)→ℤ) :
    digitSum L a = a 0 + ((L+1:ℕ):ℤ)*digitSum L (fun i:Fin n => a i.succ) := by
  unfold digitSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Signed digits in the full interval [-1,L-1] have unique base-(L+1)
expansions. No assumption on the most significant digit is necessary. -/
theorem signed_digits_injective (n L:ℕ) (a b:Fin n→ℤ)
    (ha : ∀ i,-1≤a i ∧ a i≤(L:ℤ)-1) (hb : ∀ i,-1≤b i ∧ b i≤(L:ℤ)-1)
    (h : digitSum L a = digitSum L b) : a=b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [digitSum_succ,digitSum_succ] at h
    let r : ℤ := ((L+1:ℕ):ℤ)
    let t := digitSum L (fun i:Fin n=>a i.succ)
    let s := digitSum L (fun i:Fin n=>b i.succ)
    have hr : r=(L:ℤ)+1 := by simp [r]
    have hrpos : 0<r := by omega
    change a 0+r*t=b 0+r*s at h
    have H : a 0-b 0=r*(s-t) := by linarith
    have hzero : s-t=0 := by
      by_contra hn
      have hh := ha 0
      have hh' := hb 0
      rcases lt_or_gt_of_ne hn with hneg|hpos
      · have hk : s-t≤ -1 := by omega
        have hm := mul_le_mul_of_nonneg_left hk hrpos.le
        rw [←H] at hm
        linarith
      · have hk : 1≤s-t := by omega
        have hm := mul_le_mul_of_nonneg_left hk hrpos.le
        rw [←H] at hm
        linarith
    have hhead : a 0=b 0 := by rw [hzero,mul_zero] at H; omega
    have htail : t=s := by omega
    have he := ih (fun i:Fin n=>a i.succ) (fun i:Fin n=>b i.succ)
      (fun i=>ha i.succ) (fun i=>hb i.succ) htail
    funext i
    refine Fin.cases hhead (fun j=>congrFun he j) i

theorem encode_injective (n L:ℕ) (_hL:2≤L) : Injective (encode : Cube n L→ℤ) := by
  intro a b eq
  have ha (i : Fin n) : (-1:ℤ)≤(a i).val ∧ ((a i).val:ℤ)≤(L:ℤ)-1 := by omega
  have hb (i : Fin n) : (-1:ℤ)≤(b i).val ∧ ((b i).val:ℤ)≤(L:ℤ)-1 := by omega
  have eq' := signed_digits_injective n L (fun i=>((a i).val:ℤ)) (fun i=>((b i).val:ℤ)) ha hb eq
  funext i
  apply Fin.ext
  exact_mod_cast congrFun eq' i

/-- The basis codes are distinct. -/
theorem negBasis_injective (n L:ℕ) (hL:2≤L) : Injective (negBasis L : Fin n→ℤ) := by
  intro i j h
  have hr : (1:ℤ)<((L+1:ℕ):ℤ) := by omega
  have h' : (((L+1:ℕ):ℤ)^i.val)=((L+1:ℕ):ℤ)^j.val := neg_injective h
  apply Fin.ext
  exact (pow_right_injective₀ (lt_trans zero_lt_one hr) (ne_of_gt hr)) h'

/-- Decreasing a positive digit produces another cube point. -/
theorem encode_add_basis_mem_A {n L:ℕ} (a:Cube n L) (i:Fin n) (ha : 0<(a i).val) :
    encode a + negBasis L i ∈ A n L := by
  classical
  let a' : Cube n L := fun j=>if j=i then ⟨(a i).val-1,by omega⟩ else a j
  refine mem_image.mpr ⟨a',mem_univ _,?_⟩
  unfold encode negBasis
  rw [←sub_eq_add_neg]
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ (mem_univ i)]
  have he : (∑ j ∈ (univ : Finset (Fin n)).erase i, ((a' j).val:ℤ)*((L+1:ℕ):ℤ)^j.val) =
      ∑ j ∈ (univ : Finset (Fin n)).erase i, ((a j).val:ℤ)*((L+1:ℕ):ℤ)^j.val := by
    apply sum_congr rfl
    intro j hj
    simp [a',(mem_erase.mp hj).1]
  rw [he]
  have hi : ((a' i).val:ℤ)=((a i).val:ℤ)-1 := by simp [a',Nat.cast_sub (by omega : 1≤(a i).val)]
  rw [hi]
  ring

/-- Signed digit representation after moving along a negative basis vector. -/
def shiftedDigits {n L:ℕ} (a:Cube n L) (i:Fin n) (j:Fin n):ℤ :=
  ((a j).val:ℤ)-(if j=i then 1 else 0)

theorem digitSum_shifted {n L:ℕ} (a:Cube n L) (i:Fin n) :
    digitSum L (shiftedDigits a i) = encode a + negBasis L i := by
  classical
  unfold digitSum shiftedDigits encode negBasis
  rw [←sub_eq_add_neg]
  simp [sub_mul,sum_sub_distrib,ite_mul]

/-- Exterior edges have one negative digit, thus unique representations. -/
theorem exterior_injective {n L:ℕ} (_hL:2≤L) :
    Set.InjOn (fun p:Cube n L × Fin n=>encode p.1 + negBasis L p.2)
      {p | (p.1 p.2).val=0} := by
  classical
  intro p hp q hq h
  change (p.1 p.2).val=0 at hp
  change (q.1 q.2).val=0 at hq
  have bounds (a:Cube n L) (i:Fin n) (j:Fin n) : -1≤shiftedDigits a i j ∧ shiftedDigits a i j≤(L:ℤ)-1 := by
    unfold shiftedDigits
    split <;> omega
  have H := signed_digits_injective n L (shiftedDigits p.1 p.2) (shiftedDigits q.1 q.2)
    (bounds _ _) (bounds _ _) (by rwa [digitSum_shifted,digitSum_shifted])
  have hi : p.2=q.2 := by
    by_contra hne
    have he := congrFun H p.2
    simp [shiftedDigits,hp,hne] at he
  apply Prod.ext
  · funext j
    apply Fin.ext
    have hj := congrFun H j
    simp only [shiftedDigits,hi] at hj
    exact_mod_cast (sub_left_inj.mp hj)
  · exact hi

/-- A zero digit produces a sum outside the cube encoding. -/
theorem exterior_not_mem_A {n L:ℕ} (a : Cube n L) (i:Fin n) (ha : (a i).val=0) :
    encode a+negBasis L i∉A n L := by
  classical
  intro h
  obtain ⟨b,_,hb⟩ := mem_image.mp h
  have hb' (j:Fin n) : (-1:ℤ)≤(b j).val ∧ ((b j).val:ℤ)≤(L:ℤ)-1 := by omega
  have ha' (j:Fin n) : -1≤shiftedDigits a i j ∧ shiftedDigits a i j≤(L:ℤ)-1 := by unfold shiftedDigits; split <;> omega
  have he := signed_digits_injective n L (fun j=>(b j).val) (shiftedDigits a i) hb' ha' (by rw [digitSum_shifted]; exact hb)
  have he' := congrFun he i
  simp [shiftedDigits,ha] at he'

/-- The sums on the good edges are precisely the encoded cube points. -/
theorem sum_mem_A_iff {n L:ℕ} (a : Cube n L) (i : Fin n) :
    encode a + negBasis L i ∈ A n L ↔ 0<(a i).val := by
  constructor
  · intro hm
    by_contra hn
    exact exterior_not_mem_A a i (by omega) hm
  · exact encode_add_basis_mem_A a i

/-- An exterior sum has exactly one cube-point/basis-vector representation,
not merely one among exterior pairs. -/
theorem exterior_unique {n L:ℕ} (hL:2≤L) (a b : Cube n L) (i j : Fin n)
    (ha : (a i).val=0) (he : encode a+negBasis L i=encode b+negBasis L j) :
    a=b ∧ i=j := by
  have hb : (b j).val=0 := by
    by_contra hn
    have H := encode_add_basis_mem_A b j (by omega)
    exact exterior_not_mem_A a i ha (by rwa [he])
  have heq : (a,i)=(b,j) := exterior_injective hL (x₁:= (a,i)) (x₂:= (b,j)) ha hb he
  exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩


theorem card_A (n L:ℕ) (hL:2≤L) : (A n L).card=L^n := by
  unfold A
  rw [card_image_of_injective _ (encode_injective n L hL),card_univ]
  simp [Cube]

theorem card_B (n L:ℕ) (hL:2≤L) : (B n L).card=n := by
  unfold B
  rw [card_image_of_injective _ (negBasis_injective n L hL),card_univ,Fintype.card_fin]


#print axioms signed_digits_injective
#print axioms encode_injective
#print axioms negBasis_injective
#print axioms encode_add_basis_mem_A
#print axioms exterior_injective
#print axioms exterior_not_mem_A
#print axioms sum_mem_A_iff
#print axioms exterior_unique
#print axioms card_A
#print axioms card_B
end
end CrootBSG
