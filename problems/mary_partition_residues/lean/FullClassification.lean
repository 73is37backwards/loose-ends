module

public import problems.mary_partition_residues.lean.SupportedModulus
public import problems.mary_partition_residues.lean.MaryCoverage
public import problems.mary_partition_residues.lean.EvenAryComplete
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace MaryClassification

abbrev Count (m : ℕ) (hm : 3≤m) := Mary.b m (by omega)

def Permit (m M r : ℕ) : Prop := m≠6 ∨ ¬12∣M ∨ Allowed r

/-- The difficult case (base congruent to two modulo four), stated at a
large enough exponent of two. This proposition will be discharged by the
actual mixed-state constructions. -/
def MixedCoverage : Prop :=
  ∀ (m e a : ℕ) (hm : 3≤m), m%4=2 → Odd e → SmoothOdd.Supported m e → 3≤a →
  ∀ r<m*(2^a*e), (m≠6 ∨ Allowed r) →
  ∀ N, ∃ n>N, Count m hm n%(m*(2^a*e))=r

theorem md_full (Hmixed : MixedCoverage) {m D : ℕ} (hm : 3≤m) (hD : 0<D)
    (H : SmoothOdd.Supported m D) {r : ℕ} (hr : r<m*D) (hpermit : Permit m (m*D) r) (N:ℕ) :
    ∃ n>N, Count m hm n%(m*D)=r := by
  by_cases ha : Odd D ∨ 4∣m
  · exact Mary.supported_residue_coverage hm hD H ha hr N
  have hDodd : ¬Odd D := fun h=>ha (Or.inl h)
  have hm4 : ¬4∣m := fun h=>ha (Or.inr h)
  have hd2 : 2∣D := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.odd_iff] at hDodd
    omega
  have hm2 : 2∣m := H 2 Nat.prime_two hd2
  have hm4' : m%4=2 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hm2 hm4
    omega
  obtain ⟨a,e,he,hfact⟩:=Nat.exists_eq_two_pow_mul_odd hD.ne'
  have heD : e∣D := by rw [hfact]; exact dvd_mul_left _ _
  have HE : SmoothOdd.Supported m e := fun p hp hpe => H p hp (hpe.trans heD)
  have hpermit' : m≠6 ∨ Allowed r := by
    rcases hpermit with h|h|h
    · exact Or.inl h
    · left
      intro h6
      subst m
      have hd : 12∣6*D := by
        obtain ⟨k,hk⟩:=hd2
        use k
        rw [hk]; ring
      exact h hd
    · exact Or.inr h
  have heq : m*(2^(a+3)*e)=8*(m*D) := by rw [hfact,pow_add]; norm_num; ring
  have hr' : r<m*(2^(a+3)*e) := by rw [heq]; omega
  have Hlarge := Hmixed m e (a+3) hm hm4' he HE (by omega) r hr' hpermit'
  rw [heq] at Hlarge
  exact reduce_witness (by positivity : 0<m*D) (by decide : 8>0) (Nat.mod_eq_of_lt hr) Hlarge N

theorem full_coverage (Hmixed : MixedCoverage) {m M : ℕ} (hm : 3≤m) (hM : 0<M)
    (H : SmoothOdd.Supported m M) {r : ℕ} (hr : r<M) (hpermit : Permit m M r) (N:ℕ) :
    ∃ n>N, Count m hm n%M=r := by
  by_cases h6 : m=6
  · subst m
    have h' : ¬12∣M ∨ Allowed r := by
      rcases hpermit with h|h|h <;> simp_all
    obtain ⟨a,hal,ha,ha'⟩:=allowed_residue_lift hM hr h'
    exact reduce_witness hM (by decide : 6>0) ha
      (fun N=>md_full Hmixed hm hM H hal (Or.inr (Or.inr ha')) N) N
  · have hr' : r<m*M := by
      have he := Nat.mul_le_mul_right M (show 1≤m by omega)
      exact lt_of_lt_of_le hr (by simpa using he)
    exact reduce_witness hM (by omega : m>0) (Nat.mod_eq_of_lt hr)
      (fun N=>md_full Hmixed hm hM H hr' (Or.inl h6) N) N

theorem supported_occurs_iff (Hmixed : MixedCoverage) {m M : ℕ} (hm : 3≤m) (hM : 0<M)
    (H : SmoothOdd.Supported m M) {r : ℕ} (hr : r<M) :
    (∃ n, Count m hm n%M=r) ↔ Permit m M r := by
  constructor
  · intro hn
    by_cases h6 : m=6
    · subst m
      rcases hn with ⟨n,hn⟩
      by_cases hdiv : 12∣M
      · have he := Mary.actual_six_excluded n
        have hmod := Nat.mod_mod_of_dvd (Count 6 hm n) hdiv
        rw [hn] at hmod
        exact Or.inr (Or.inr (by unfold Allowed; rw [hmod]; exact he))
      · exact Or.inr (Or.inl hdiv)
    · exact Or.inl h6
  · intro h
    obtain ⟨n,hn,he⟩:=full_coverage Hmixed hm hM H hr h 0
    exact ⟨n,he⟩

end MaryClassification
