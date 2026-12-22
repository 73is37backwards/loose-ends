module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section
open Finset Function
open scoped BigOperators
namespace ErdosHall
noncomputable section
set_option maxHeartbeats 500000

def residue (m : ℕ) (hm : 0<m) (n : ℕ) : Fin m :=
  ⟨n%m,Nat.mod_lt _ hm⟩

/-- Finite CRT on the residue representatives, with no probabilistic assumption. -/
def crtResidueEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι→ℕ) (hm : ∀ i,0<m i)
    (hc : Pairwise (fun i j => (m i).Coprime (m j))) :
    Fin (∏ i,m i) ≃ (∀ i,Fin (m i)) := by
  let f : Fin (∏ i,m i) → (∀ i,Fin (m i)) :=
    fun z i=>residue (m i) (hm i) z.val
  have hs : Surjective f := by
    intro b
    let x := Nat.chineseRemainderOfFinset (fun i=>(b i).val) m univ
      (fun i _=>(hm i).ne') (fun i _ j _ h=>hc h)
    have hx : x.val<∏ i,m i := Nat.chineseRemainderOfFinset_lt_prod
      (fun i=>(b i).val) m (fun i _=>(hm i).ne') (fun i _ j _ h=>hc h)
    refine ⟨⟨x.val,hx⟩,?_⟩
    funext i
    apply Fin.ext
    have H := x.property i (mem_univ i)
    change x.val % m i = (b i).val % m i at H
    simpa [f,residue,Nat.mod_eq_of_lt (b i).isLt] using H
  exact Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2
    ⟨hs,by simp [Fintype.card_pi]⟩)

@[simp] theorem crtResidueEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι→ℕ) (hm : ∀ i,0<m i)
    (hc : Pairwise (fun i j => (m i).Coprime (m j)))
    (z : Fin (∏ i,m i)) (i : ι) :
    crtResidueEquiv m hm hc z i=residue (m i) (hm i) z.val := rfl

theorem crt_residue_natural {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι→ℕ) (hm : ∀ i,0<m i)
    (hc : Pairwise (fun i j => (m i).Coprime (m j))) (n : ℕ) :
    let M:=∏ i,m i
    let hM : 0<M := prod_pos (fun i _=>hm i)
    crtResidueEquiv m hm hc (residue M hM n)=fun i=>residue (m i) (hm i) n := by
  dsimp only
  funext i
  apply Fin.ext
  change n%(∏ i,m i)%m i=n%m i
  exact Nat.mod_mod_of_dvd _ (dvd_prod_of_mem m (mem_univ i))

theorem prime_power_coprime {ι : Type*} (p cap : ι→ℕ)
    (hp : ∀ i,(p i).Prime) (hinj : Injective p) :
    Pairwise (fun i j => (p i ^ (cap i+1)).Coprime (p j ^ (cap j+1))) := by
  intro i j h
  exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun he=>h (hinj he))

/-- The arithmetic residue test is exact for every exponent up to the cap. -/
theorem dvd_residue_iff (p cap k n : ℕ) (hp : 0<p) (hk:k≤cap+1) :
    p^k ∣ (residue (p^(cap+1)) (pow_pos hp _) n).val ↔ p^k∣n := by
  have hdiv : p^k∣p^(cap+1) := pow_dvd_pow p hk
  change p^k∣n%p^(cap+1) ↔ p^k∣n
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  rw [Nat.mod_mod_of_dvd _ hdiv]

/-- On positive integers, valuation k is equivalent to an exact local residue test. -/
theorem factorization_residue_exact (p cap k n : ℕ) (hp : p.Prime)
    (hn:n≠0) (hk:k≤cap) :
    n.factorization p=k ↔
      p^k∣(residue (p^(cap+1)) (pow_pos hp.pos _) n).val ∧
      ¬p^(k+1)∣(residue (p^(cap+1)) (pow_pos hp.pos _) n).val := by
  rw [dvd_residue_iff p cap k n hp.pos (by omega),
    dvd_residue_iff p cap (k+1) n hp.pos (by omega)]
  rw [hp.pow_dvd_iff_le_factorization hn,hp.pow_dvd_iff_le_factorization hn]
  omega

/-- Uniform local tail has exactly the anticipated number of residues. -/
def tailEvent (p cap k : ℕ) : Finset (Fin (p^(cap+1))) :=
  univ.filter (fun x=>p^k∣x.val)

def exactEvent (p cap k : ℕ) : Finset (Fin (p^(cap+1))) :=
  tailEvent p cap k \ tailEvent p cap (k+1)

theorem multiple_card (a b : ℕ) (ha : 0<a) :
    ((range (a*b)).filter (fun x=>a∣x)).card=b := by
  have heq : (range (a*b)).filter (fun x=>a∣x)=(range b).image (fun x=>a*x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      obtain ⟨k,rfl⟩ := hd
      exact mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hx)),rfl⟩
    · rintro hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) ha),dvd_mul_right a k⟩
  rw [heq,card_image_of_injective _ (fun x y h=>Nat.eq_of_mul_eq_mul_left ha h),card_range]

theorem tailEvent_card (p cap k : ℕ) (hp : 0<p) (hk:k≤cap+1) :
    (tailEvent p cap k).card=p^(cap+1-k) := by
  have hM : p^(cap+1)=p^k*p^(cap+1-k) := by
    rw [←pow_add]
    congr 1
    omega
  have heq : (tailEvent p cap k).image Fin.val =
      (range (p^(cap+1))).filter (fun x=>p^k∣x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr a.isLt,(mem_filter.mp ha).2⟩
    · intro hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨⟨x,mem_range.mp hx⟩,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  have H := congrArg Finset.card heq
  rw [card_image_of_injective _ Fin.val_injective] at H
  calc
    _ = _ := H
    _ = _ := by rw [hM,multiple_card _ _ (pow_pos hp _)]

theorem tailEvent_subset (p cap k : ℕ) :
    tailEvent p cap (k+1) ⊆ tailEvent p cap k := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(pow_dvd_pow p (by omega)).trans (mem_filter.mp hx).2⟩

theorem tailEvent_mass (p cap k : ℕ) (hp : 0<p) (hk:k≤cap+1) :
    ((tailEvent p cap k).card:ℝ)/(Fintype.card (Fin (p^(cap+1))):ℝ)=
      1/(p:ℝ)^k := by
  rw [tailEvent_card p cap k hp hk,Fintype.card_fin]
  push_cast
  have he : (p:ℝ)^(cap+1)=(p:ℝ)^k*(p:ℝ)^(cap+1-k) := by
    rw [←pow_add]; congr 1; omega
  rw [he]
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  field_simp

theorem exactEvent_mass (p cap k : ℕ) (hp : 0<p) (hk:k≤cap) :
    ((exactEvent p cap k).card:ℝ)/(Fintype.card (Fin (p^(cap+1))):ℝ)=
      (1-1/(p:ℝ))/(p:ℝ)^k := by
  rw [exactEvent,card_sdiff_of_subset (tailEvent_subset p cap k),
    Nat.cast_sub (card_le_card (tailEvent_subset p cap k)),sub_div,
    tailEvent_mass p cap k hp (by omega),tailEvent_mass p cap (k+1) hp (by omega),
    pow_succ]
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  field_simp

/-- Bounded local valuations on a representative, with zero denoting overflow. -/
def truncVal (p cap : ℕ) (r : Fin (p^(cap+1))) : ℕ :=
  if r.val=0 then cap+1 else r.val.factorization p

theorem truncVal_residue (p cap n : ℕ) (hp : p.Prime) (hn:n≠0) :
    truncVal p cap (residue (p^(cap+1)) (pow_pos hp.pos _) n) =
      min (cap+1) (n.factorization p) := by
  let a := residue (p^(cap+1)) (pow_pos hp.pos _) n
  by_cases ha : a.val=0
  · have H : p^(cap+1)∣n := (dvd_residue_iff p cap (cap+1) n hp.pos le_rfl).mp
      (by change p^(cap+1)∣a.val; rw [ha]; exact dvd_zero _)
    change truncVal p cap a = _
    simp only [truncVal,ha,ite_true,min_eq_left ((hp.pow_dvd_iff_le_factorization hn).mp H)]
  · have hfac : a.val.factorization p≤cap := by
      by_contra h
      have Hd : p^(cap+1)∣a.val := (hp.pow_dvd_iff_le_factorization ha).mpr (by omega)
      exact ha (Nat.eq_zero_of_dvd_of_lt Hd a.isLt)
    have H := (factorization_residue_exact p cap (a.val.factorization p) n hp hn hfac).mpr
      ⟨(hp.pow_dvd_iff_le_factorization ha).mpr le_rfl,
       fun h=>by have H' := (hp.pow_dvd_iff_le_factorization ha).mp h; omega⟩
    change truncVal p cap a = _
    simp only [truncVal,ha,ite_false,H,min_eq_right (by omega : a.val.factorization p≤cap+1)]

theorem truncVal_exactEvent (p cap k : ℕ) (hp:p.Prime) (hk:k≤cap)
    (r : Fin (p^(cap+1))) :
    truncVal p cap r=k ↔ r∈exactEvent p cap k := by
  by_cases hr:r.val=0
  · simp [truncVal,hr,exactEvent,tailEvent,show cap+1≠k by omega]
  · simp only [truncVal,hr,ite_false,exactEvent,tailEvent,mem_sdiff,mem_filter,mem_univ,
      true_and,hp.pow_dvd_iff_le_factorization hr]
    omega

theorem truncVal_tailEvent (p cap k : ℕ) (hp:p.Prime) (hk:k≤cap+1)
    (r : Fin (p^(cap+1))) :
    k≤truncVal p cap r ↔ r∈tailEvent p cap k := by
  by_cases hr:r.val=0
  · simp [truncVal,hr,tailEvent,hk]
  · simp only [truncVal,hr,ite_false,tailEvent,mem_filter,mem_univ,true_and,
      hp.pow_dvd_iff_le_factorization hr]

/-- Exact probability of a box in the finite product sample space. -/
theorem piFinset_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι→Type*} [∀ i,Fintype (Ω i)]
    (E : ∀ i,Finset (Ω i)) :
    ((Fintype.piFinset E).card:ℝ)/(Fintype.card (∀ i,Ω i):ℝ) =
      ∏ i, ((E i).card:ℝ)/(Fintype.card (Ω i):ℝ) := by
  classical
  rw [Fintype.card_piFinset,Fintype.card_pi,prod_div_distrib]
  push_cast
  rfl

#print axioms crt_residue_natural
#print axioms truncVal_residue
#print axioms exactEvent_mass
#print axioms piFinset_mass
end
end ErdosHall
