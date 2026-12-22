module

public import Mathlib.Tactic

@[expose] public section

namespace MaryClassification

/-- The two forbidden residue classes in base six. -/
def Allowed (r : ℕ) : Prop := r%12≠7 ∧ r%12≠11

theorem allowed_residue_lift {M r : ℕ} (hM : 0<M) (hr : r<M)
    (h : ¬12∣M ∨ Allowed r) :
    ∃ a : ℕ, a<6*M ∧ a%M=r ∧ Allowed a := by
  by_cases ha : Allowed r
  · exact ⟨r,by omega,Nat.mod_eq_of_lt hr,ha⟩
  have hM12 : ¬ 12∣M := by tauto
  have hm : M%12≠0 := by
    intro he
    exact hM12 (Nat.dvd_iff_mod_eq_zero.mpr he)
  have h1 : Allowed (r+M) ∨ Allowed (r+2*M) := by
    unfold Allowed at *
    have hp : (r+M)%12=(r%12+M%12)%12 := Nat.add_mod _ _ _
    have hp2 : (r+2*M)%12=(r%12+(2*(M%12))%12)%12 := by simp [Nat.add_mod,Nat.mul_mod]
    rw [hp,hp2]
    have hlt : M%12<12 := Nat.mod_lt _ (by decide)
    have hrt : r%12<12 := Nat.mod_lt _ (by decide)
    omega
  rcases h1 with h1|h1
  · exact ⟨r+M,by omega,by simp [Nat.mod_eq_of_lt hr],h1⟩
  · exact ⟨r+2*M,by omega,by simp [Nat.add_mod,Nat.mod_eq_of_lt hr],h1⟩

/-- Coverage modulo a multiple implies coverage modulo its divisor, preserving
arbitrarily large witnesses. -/
theorem reduce_witness {M k r a : ℕ} (_hM:0<M) (_hk:k>0) (ha:a%M=r)
    {f : ℕ→ℕ} (H : ∀ N, ∃ n>N, f n%(k*M)=a) (N:ℕ) :
    ∃ n>N, f n%M=r := by
  obtain ⟨n,hn,he⟩:=H N
  refine ⟨n,hn,?_⟩
  have hm : M∣k*M := dvd_mul_left _ _
  have hmod := Nat.mod_mod_of_dvd (f n) hm
  rw [he,ha] at hmod
  exact hmod.symm

/-- Reducing the complete base-six classification from moduli that are multiples
of six to any modulus (in particular every supported modulus). -/
theorem six_full_iff {M r : ℕ} (hM : 0<M) (hr : r<M) {f : ℕ→ℕ}
    (hexcl : ∀ n, Allowed (f n))
    (hcover : ∀ a<6*M, Allowed a → ∀ N, ∃ n>N, f n%(6*M)=a) :
    (¬12∣M ∨ Allowed r) ↔ ∀ N, ∃ n>N, f n%M=r := by
  constructor
  · intro h N
    obtain ⟨a,hal,ha,ha'⟩:=allowed_residue_lift hM hr h
    exact reduce_witness hM (by decide : 6>0) ha (hcover a hal ha') N
  · intro h
    by_cases hdiv : 12∣M
    · right
      obtain ⟨n,hn,he⟩:=h 0
      have hm := Nat.mod_mod_of_dvd (f n) hdiv
      rw [he] at hm
      have he := hexcl n
      unfold Allowed at *
      rwa [hm]
    · exact Or.inl hdiv

theorem six_occurs_iff {M r : ℕ} (hM : 0<M) (hr : r<M) {f : ℕ→ℕ}
    (hexcl : ∀ n, Allowed (f n))
    (hcover : ∀ a<6*M, Allowed a → ∀ N, ∃ n>N, f n%(6*M)=a) :
    (¬12∣M ∨ Allowed r) ↔ ∃ n, f n%M=r := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩:=(six_full_iff hM hr hexcl hcover).mp h 0
    exact ⟨n,he⟩
  · intro h
    by_cases hd : 12∣M
    · right
      obtain ⟨n,hn⟩:=h
      have hm := Nat.mod_mod_of_dvd (f n) hd
      rw [hn] at hm
      have he := hexcl n
      unfold Allowed at *
      rwa [hm]
    · exact Or.inl hd

end MaryClassification
