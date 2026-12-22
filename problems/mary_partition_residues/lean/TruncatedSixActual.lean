module

public import problems.mary_partition_residues.lean.TruncatedSixFinal

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open SmoothOdd

theorem actual_mod8_six {m e a : ℕ} (hm8 : m%8=6) (hm6 : 6<m) (he : Odd e)
    (H : Supported m e) (r K : ℕ) :
    ∃ t>K,Mary.b m (by omega) t%(m*(2^a*e))=r%(m*(2^a*e)) := by
  let A := max a 3
  have ha : 3≤A := le_max_right _ _
  have hpos : 0<e := he.pos
  have hm4 : m%4=2 := by omega
  have hme : Even m := ⟨m/2,by omega⟩
  let : NeZero m := ⟨by omega⟩
  let : NeZero e := ⟨by omega⟩
  obtain ⟨D⟩:=exists_mixed_setup m e A e (by omega) hme (tri_odd_of_mod4_two m hm4)
    he ha (by omega) (dvd_pow_of_supported (by omega) hpos H)
  obtain ⟨s,hs,hx⟩ := D.reach_all_mod8_six (by omega) hm8 hm6 he ha H r
  obtain ⟨t,ht,heq⟩ := D.reach_unbounded_b (by omega) s hs K
  rw [hx] at heq
  have hd : m*(2^a*e) ∣ m*(2^A*e) := Nat.mul_dvd_mul_left m
    (Nat.mul_dvd_mul_right (pow_dvd_pow _ (le_max_left a 3)) e)
  exact ⟨t,ht,((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).of_dvd hd⟩

theorem actual_six_allowed {e a : ℕ} (he : Odd e) (H : Supported 6 e) (r K : ℕ)
    (hr7 : r%12≠7) (hr11 : r%12≠11) :
    ∃ t>K,Mary.b 6 (by decide) t%(6*(2^a*e))=r%(6*(2^a*e)) := by
  let A := max a 3
  have ha : 3≤A := le_max_right _ _
  have hpos : 0<e := he.pos
  let : NeZero e := ⟨by omega⟩
  obtain ⟨D⟩:=exists_mixed_setup 6 e A e (by decide) (by decide) (tri_odd_of_mod4_two 6 (by decide))
    he ha (by omega) (dvd_pow_of_supported (by decide) hpos H)
  obtain ⟨s,hs,hx⟩ := D.reach_six_exact he ha H r hr7 hr11
  obtain ⟨t,ht,heq⟩ := D.reach_unbounded_b (by decide) s hs K
  rw [hx] at heq
  have hd : 6*(2^a*e) ∣ 6*(2^A*e) := Nat.mul_dvd_mul_left 6
    (Nat.mul_dvd_mul_right (pow_dvd_pow _ (le_max_left a 3)) e)
  exact ⟨t,ht,((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).of_dvd hd⟩

theorem actual_six_exact {e a : ℕ} (he : Odd e) (H : Supported 6 e)
    (r : ℕ) :
    (∀ K : ℕ, ∃ t>K,Mary.b 6 (by decide) t%(6*(2^a*e))=r%(6*(2^a*e))) ↔
      a=0 ∨ (r%12≠7 ∧ r%12≠11) := by
  constructor
  · intro h
    by_cases ha : a=0
    · exact Or.inl ha
    right
    obtain ⟨t,ht,hmod⟩ := h 0
    have h12 : 12∣6*(2^a*e) := by
      have hh : 2∣2^a := dvd_pow_self 2 ha
      rw [show 12=6*2 by decide]
      exact Nat.mul_dvd_mul_left 6 (dvd_mul_of_dvd_left hh e)
    have hred := (show Mary.b 6 (by decide) t≡r [MOD 6*(2^a*e)] from hmod).of_dvd h12
    rw [Mary.block_eq_div] at hred
    have hnot := Sixary.excluded (Mary.block_zero 6 (by decide)) (Mary.block_succ 6 (by decide)) (t/6)
    change Mary.block 6 (by decide) (t/6)%12=r%12 at hred
    rwa [hred] at hnot
  · rintro (ha|⟨h7,h11⟩) K
    · subst a
      by_cases h : r%12≠7 ∧ r%12≠11
      · exact actual_six_allowed he H r K h.1 h.2
      · have heq : ∃ k, e=2*k+1 := he
        obtain ⟨k,hk⟩ := heq
        have h7 : (r+6*e)%12≠7 := by omega
        have h11 : (r+6*e)%12≠11 := by omega
        obtain ⟨t,ht,hmod⟩ := actual_six_allowed (a:=0) he H (r+6*e) K h7 h11
        rw [pow_zero,one_mul,Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod] at hmod
        exact ⟨t,ht,by simpa using hmod⟩
    · exact actual_six_allowed he H r K h7 h11

end EvenAry.Truncated
