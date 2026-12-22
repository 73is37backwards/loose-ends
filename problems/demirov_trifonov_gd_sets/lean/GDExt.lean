module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section
namespace GDExt
def GD (S : Set ℕ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧ (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S)

def Good {p : ℕ} (H : Set (ZMod p)) : Prop :=
  1 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a*b ∈ H) ∧
  (∀ a ∈ H, ∀ b ∈ H, a+b ∉ H)

def lift {p : ℕ} (H : Set (ZMod p)) : Set ℕ :=
  {n | 0 < n ∧ (n : ZMod p) ∈ H}

def V (p : ℕ) : Set ℕ := lift ({1} : Set (ZMod p))

def image (p : ℕ) (S : Set ℕ) : Set (ZMod p) := (fun n : ℕ => (n : ZMod p)) '' S

theorem lift_GD {p : ℕ} {H : Set (ZMod p)} (h : Good H) : GD (lift H) := by
  refine ⟨fun _ ha => ha.1, ?_, ?_⟩
  · intro a ha b hb
    exact ⟨Nat.mul_pos ha.1 hb.1, by simpa using h.2.1 _ ha.2 _ hb.2⟩
  · intro a ha b hb hab
    exact h.2.2 _ ha.2 _ hb.2 (by simpa using hab.2)

theorem one_mem {p : ℕ} (S : Set ℕ) (hV : V p ⊆ S) : 1 ∈ S := hV (by simp [V,lift])

theorem image_nonzero {p : ℕ} [Fact p.Prime] {S : Set ℕ}
    (h : GD S) (hV : V p ⊆ S) {a : ℕ} (ha : a ∈ S) : (a : ZMod p) ≠ 0 := by
  intro hz
  have ha1 : a+1 ∈ V p := by
    simp [V,lift,hz]
  exact h.2.2 a ha 1 (one_mem S hV) (hV ha1)

theorem rep_pos {p : ℕ} [Fact p.Prime] (x : ZMod p) : ∃ n : ℕ, 0 < n ∧ (n : ZMod p) = x := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨x.val+p, by have := (Fact.out : p.Prime).pos; omega, ?_⟩
  rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

theorem image_good {p : ℕ} [Fact p.Prime] {S : Set ℕ}
    (h : GD S) (hV : V p ⊆ S) : Good (image p S) := by
  refine ⟨⟨1,one_mem S hV, by simp⟩, ?_, ?_⟩
  · rintro a ⟨A,hA,rfl⟩ b ⟨B,hB,rfl⟩
    exact ⟨A*B,h.2.1 A hA B hB, by simp⟩
  · rintro a ⟨A,hA,rfl⟩ b ⟨B,hB,rfl⟩ ⟨C,hC,hEq⟩
    let a : ZMod p := A
    let b : ZMod p := B
    let c : ZMod p := C
    have hc : c ≠ 0 := image_nonzero h hV hC
    have hb : b ≠ 0 := image_nonzero h hV hB
    have ha : a ≠ 0 := image_nonzero h hV hA
    have he : c = a+b := hEq
    obtain ⟨r,hr,hrc⟩ := rep_pos (b*c)⁻¹
    obtain ⟨s,hs,hsc⟩ := rep_pos (a*c)⁻¹
    have hbr : b*c*(r : ZMod p) = 1 := by rw [hrc]; exact mul_inv_cancel₀ (mul_ne_zero hb hc)
    have has : a*c*(s : ZMod p) = 1 := by rw [hsc]; exact mul_inv_cancel₀ (mul_ne_zero ha hc)
    have hcs : a*b*((r : ZMod p)+(s : ZMod p)) = 1 := by
      apply mul_right_cancel₀ hc
      calc
        a*b*((r : ZMod p)+(s : ZMod p))*c =
          a*(b*c*(r : ZMod p)) + b*(a*c*(s : ZMod p)) := by ring
        _ = 1*c := by rw [hbr,has,mul_one,mul_one,one_mul,he]
    have h1 : B*C*r ∈ V p := by
      refine ⟨Nat.mul_pos (Nat.mul_pos (h.1 B hB) (h.1 C hC)) hr, ?_⟩
      change ((B*C*r : ℕ) : ZMod p) = 1
      push_cast
      exact hbr
    have h2 : A*C*s ∈ V p := by
      refine ⟨Nat.mul_pos (Nat.mul_pos (h.1 A hA) (h.1 C hC)) hs, ?_⟩
      change ((A*C*s : ℕ) : ZMod p) = 1
      push_cast
      exact has
    have h3 : A*B*(r+s) ∈ V p := by
      refine ⟨Nat.mul_pos (Nat.mul_pos (h.1 A hA) (h.1 B hB)) (by omega), ?_⟩
      change ((A*B*(r+s) : ℕ) : ZMod p) = 1
      push_cast
      exact hcs
    have hA' := h.2.1 A hA _ (hV h1)
    have hB' := h.2.1 B hB _ (hV h2)
    have hC' := h.2.1 C hC _ (hV h3)
    apply h.2.2 _ hA' _ hB'
    convert hC' using 1; ring

theorem image_lift {p : ℕ} [Fact p.Prime] (H : Set (ZMod p)) : image p (lift H) = H := by
  ext x
  constructor
  · rintro ⟨n,hn,rfl⟩; exact hn.2
  · intro hx
    obtain ⟨n,hn,he⟩ := rep_pos x
    exact ⟨n,⟨hn,he ▸ hx⟩,he⟩

theorem lift_contains {p : ℕ} {H : Set (ZMod p)} (h : Good H) : V p ⊆ lift H := by
  intro n hn
  exact ⟨hn.1, by simpa only [Set.mem_singleton_iff.mp hn.2] using h.1⟩

def MaxGD (S : Set ℕ) : Prop := GD S ∧ ∀ T, GD T → S ⊆ T → T ⊆ S

theorem maximal_lift {p : ℕ} [Fact p.Prime] {H : Set (ZMod p)}
    (h : Good H) (hmax : ∀ K, Good K → H ⊆ K → K ⊆ H) :
    MaxGD (lift H) := by
  refine ⟨lift_GD h, ?_⟩
  intro T hT hHT
  have hVT := (lift_contains h).trans hHT
  have hI := image_good hT hVT
  have hh : H ⊆ image p T := by
    rw [← image_lift H]
    intro x hx
    obtain ⟨n,hn,rfl⟩ := hx
    exact ⟨n,hHT hn,rfl⟩
  intro n hn
  exact ⟨hT.1 n hn,hmax _ hI hh ⟨n,hn,rfl⟩⟩

theorem exists_good_max (p : ℕ) [Fact p.Prime] :
    ∃ H : Set (ZMod p), Good H ∧ ∀ K, Good K → H ⊆ K → K ⊆ H := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h : ({H : Set (ZMod p) | Good H}).Nonempty := by
    refine ⟨{1},by simp [Good]⟩
  obtain ⟨H,hH⟩ := (Set.toFinite {H : Set (ZMod p) | Good H}).exists_maximal h
  exact ⟨H,hH.1,fun K hK hHK => hH.2 hK hHK⟩

theorem prime_solution (p : ℕ) [Fact p.Prime] :
    ∃ S : Set ℕ, V p ⊆ S ∧ MaxGD S := by
  obtain ⟨H,hH,hmax⟩ := exists_good_max p
  exact ⟨lift H,lift_contains hH,maximal_lift hH hmax⟩


theorem maxGD_eq_lift_image {p : ℕ} [Fact p.Prime] {S : Set ℕ}
    (h : MaxGD S) (hV : V p ⊆ S) :
    S = lift (image p S) := by
  have hs : S ⊆ lift (image p S) := by
    intro n hn
    exact ⟨h.1.1 n hn, ⟨n,hn,rfl⟩⟩
  exact Set.Subset.antisymm hs (h.2 _ (lift_GD (image_good h.1 hV)) hs)

theorem maxGD_image_max {p : ℕ} [Fact p.Prime] {S : Set ℕ}
    (h : MaxGD S) (_hV : V p ⊆ S) :
    ∀ K, Good K → image p S ⊆ K → K ⊆ image p S := by
  intro K hK hSK
  have hsub : S ⊆ lift K := by
    intro n hn
    exact ⟨h.1.1 n hn,hSK ⟨n,hn,rfl⟩⟩
  have h := h.2 _ (lift_GD hK) hsub
  intro x hx
  obtain ⟨n,hn,he⟩ := rep_pos x
  exact ⟨n,h ⟨hn,he ▸ hx⟩,he⟩

theorem V_mono {p k : ℕ} (hpk : p ∣ k) : V k ⊆ V p := by
  intro n hn
  refine ⟨hn.1, ?_⟩
  have h : (n : ZMod k) = (1 : ℕ) := by simpa using hn.2
  have hm := (ZMod.natCast_eq_natCast_iff n 1 k).mp h
  have hp := hm.of_dvd hpk
  simpa using (ZMod.natCast_eq_natCast_iff n 1 p).mpr hp

def W (k : ℕ) : Set ℕ := {n | ∃ e : ℕ, n=k^e}

theorem V_solution {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Set ℕ, V k ⊆ S ∧ MaxGD S := by
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (n := k) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hV,hS⟩ := prime_solution p
  exact ⟨S,(V_mono hpk).trans hV,hS⟩

theorem W_subset {p k : ℕ} (hk : 3 ≤ k) (hpk : p ∣ k-1) :
    W k ⊆ V p := by
  intro n hn
  obtain ⟨e,rfl⟩ := hn
  have he : (k : ZMod p) = 1 := by
    obtain ⟨c,hc⟩ := hpk
    have hke : k = p*c+1 := by omega
    rw [hke]
    simp
  exact ⟨pow_pos (by omega : 0 < k) e, by simp [Nat.cast_pow,he]⟩

theorem W_solution {k : ℕ} (hk : 3 ≤ k) :
    ∃ S : Set ℕ, W k ⊆ S ∧ MaxGD S := by
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (n := k-1) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hV,hS⟩ := prime_solution p
  exact ⟨S,(W_subset hk hpk).trans hV,hS⟩


/-- The residue classification: the maximal GD sets containing `V p` are exactly the lifts of
the inclusion-maximal sum-free multiplicative subgroups of the nonzero residues modulo `p`. -/
theorem maxGD_iff_maximal_residues {p : ℕ} [Fact p.Prime] {S : Set ℕ} :
    (MaxGD S ∧ V p ⊆ S) ↔
      ∃ H : Set (ZMod p), Good H ∧ (∀ K, Good K → H ⊆ K → K ⊆ H) ∧ S = lift H := by
  constructor
  · rintro ⟨hS, hV⟩
    exact ⟨image p S, image_good hS.1 hV, maxGD_image_max hS hV, maxGD_eq_lift_image hS hV⟩
  · rintro ⟨H, hH, hmax, rfl⟩
    exact ⟨maximal_lift hH hmax, lift_contains hH⟩

/-- The construction for the arithmetic family. The extension is the explicit set `lift H`; the
bare existence of a maximal extension would already follow from Zorn's lemma. -/
theorem V_construction {k p : ℕ} [Fact p.Prime] (hpk : p ∣ k) {H : Set (ZMod p)}
    (hH : Good H) (hmax : ∀ K, Good K → H ⊆ K → K ⊆ H) :
    V k ⊆ lift H ∧ MaxGD (lift H) :=
  ⟨(V_mono hpk).trans (lift_contains hH), maximal_lift hH hmax⟩

/-- The construction for the geometric family. -/
theorem W_construction {k p : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hpk : p ∣ k-1)
    {H : Set (ZMod p)} (hH : Good H) (hmax : ∀ K, Good K → H ⊆ K → K ⊆ H) :
    W k ⊆ lift H ∧ MaxGD (lift H) :=
  ⟨(W_subset hk hpk).trans (lift_contains hH), maximal_lift hH hmax⟩


theorem good_nonzero {p : ℕ} {H : Set (ZMod p)} (h : Good H) {a : ZMod p}
    (ha : a ∈ H) : a ≠ 0 := by
  rintro rfl
  exact h.2.2 0 ha 0 ha (by simpa using ha)

theorem good_pow {p : ℕ} {H : Set (ZMod p)} (h : Good H) {a : ZMod p}
    (ha : a ∈ H) (n : ℕ) : a^n ∈ H := by
  induction n with
  | zero => simpa using h.1
  | succ n ih => simpa [pow_succ] using h.2.1 _ ih _ ha

theorem good_inv {p : ℕ} [Fact p.Prime] {H : Set (ZMod p)} (h : Good H)
    {a : ZMod p} (ha : a ∈ H) : a⁻¹ ∈ H := by
  have hp := (Fact.out : p.Prime).two_le
  have hz := good_nonzero h ha
  have he := ZMod.pow_card_sub_one_eq_one hz
  have he' : a^(p-2)*a = 1 := by rw [←pow_succ, show p-2+1=p-1 by omega, he]
  have hEq : a^(p-2) = a⁻¹ := by
    apply mul_right_cancel₀ hz
    rw [he',inv_mul_cancel₀ hz]
  rw [←hEq]
  exact good_pow h ha _

theorem subgroups_sumfree_criterion {p : ℕ} [Fact p.Prime] {H : Set (ZMod p)}
    (hm : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H)
    (hi : ∀ a ∈ H, a⁻¹ ∈ H)
    (hz : ∀ a ∈ H, a ≠ 0) (ho : 1 ∈ H) :
    (∀ a ∈ H, ∀ b ∈ H, a+b ∉ H) ↔ ¬ ∃ a ∈ H, ∃ b ∈ H, a+b=1 := by
  constructor
  · intro h ⟨a,ha,b,hb,he⟩
    exact h a ha b hb (he ▸ ho)
  · intro h a ha b hb hab
    apply h
    have hc := hi (a+b) hab
    refine ⟨a*(a+b)⁻¹, hm a ha _ hc,b*(a+b)⁻¹,hm b hb _ hc, ?_⟩
    rw [←add_mul,mul_inv_cancel₀ (hz _ hab)]

theorem V_eq_progression {k : ℕ} (hk : 2 ≤ k) :
    V k = {n | ∃ t : ℕ, n=1+k*t} := by
  ext n
  constructor
  · intro hn
    have h : (n : ZMod k) = (1 : ℕ) := by simpa using hn.2
    have hmod := (ZMod.natCast_eq_natCast_iff' n 1 k).mp h
    have he := Nat.mod_add_div n k
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    exact ⟨n/k, by omega⟩
  · rintro ⟨t,rfl⟩
    exact ⟨by omega,by simp⟩


theorem max_card_lift {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p))
    (hH : Good (H : Set (ZMod p)))
    (hmax : ∀ K : Finset (ZMod p), Good (K : Set (ZMod p)) → K.card ≤ H.card) :
    MaxGD (lift (H : Set (ZMod p))) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply maximal_lift hH
  intro K hK hHK
  let F : Finset (ZMod p) := K.toFinset
  have he : (F : Set (ZMod p)) = K := Set.coe_toFinset K
  have hf : H ⊆ F := by
    intro x hx
    have := hHK hx
    change x ∈ (F : Set (ZMod p)); rw [he]; exact this
  have hc : F.card ≤ H.card := hmax F (he ▸ hK)
  have heq : H = F := Finset.eq_of_subset_of_card_le hf hc
  rw [heq,he]

end GDExt
