module

public import problems.nathanson_rminimal_bases.lean.QBridge
public import problems.nathanson_rminimal_bases.lean.Coverage
public import problems.nathanson_rminimal_bases.lean.ResidueDensity

@[expose] public section

open Filter

namespace NathansonRMinimal

theorem hasSumRep_of_list {h n : ℕ} {A : Set ℕ} {l : List ℕ}
    (hc : l.length=h) (hs : l.sum=n) (hm : ∀x∈l,x∈A) :
    HasSumRep h A n := by
  exact ⟨(l:Multiset ℕ),by simpa using hc,by simpa using hs,by simpa using hm⟩

/-- At least one anchor residue-one term survives fewer than r deletions. -/
theorem anchor_B_survives {h r : ℕ} (hh : 2≤h) (hr : 0<r)
    (A : Set ℕ) (a : Fin (2*r) → List ℕ)
    (ha : ∀i,(a i).length+1=h)
    (haA : ∀i x,x∈a i → h*x+1∈A)
    (hdisj : ∀i j,i≠j → ∀x∈a i,x∉a j)
    (S : Finset ℕ) (hS : S.card<r) :
    ∃ u,h*u+1∈A \ (↑S : Set ℕ) := by
  classical
  have hn : ∀i : Fin (2*r), ∃ x,x∈a i := by
    intro i
    have H := ha i
    have hpos : 0<(a i).length := by omega
    exact ⟨(a i)[0],List.getElem_mem (by omega)⟩
  choose b hb using hn
  by_contra! hbad
  have hfS : ∀i,h*b i+1∈S := by
    intro i
    by_contra hh'
    exact hbad (b i) ⟨haA i (b i) (hb i),hh'⟩
  have hinj : Function.Injective (fun i=>h*b i+1) := by
    intro i j he
    have hmul := Nat.add_right_cancel he
    have hb' := Nat.eq_of_mul_eq_mul_left (by omega : 0<h) hmul
    by_contra hne
    exact hdisj i j hne _ (hb i) (hb' ▸ hb j)
  have hsub : Finset.univ.image (fun i=>h*b i+1) ⊆ S := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hfS i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] at hcard
  omega

/-- Robust coverage of low residues, using the density-one complement in
quotient coordinates and any surviving residue-one anchor. -/
theorem robust_low {h r : ℕ} (hh : 2≤h) (hr : 0<r)
    (D F : Set ℕ) (hF : SparseSet F)
    (a : Fin (2*r) → List ℕ)
    (ha : ∀i,(a i).length+1=h)
    (haD : ∀i x,x∈a i → x∈D)
    (hdisj : ∀i j,i≠j → ∀x∈a i,x∉a j)
    (S : Finset ℕ) (hS : S.card<r) :
    ∃ Q₀,∀ Q≥Q₀,∀ e,e+2≤h →
      HasSumRep h (AOf h D F \ (↑S : Set ℕ)) (h*Q+e) := by
  let A := AOf h D F
  have haA : ∀i x,x∈a i → h*x+1∈A := by
    intro i x hx
    exact Or.inl ⟨x,haD i x hx,rfl⟩
  obtain ⟨u,hu⟩ := anchor_B_survives hh hr A a ha haA hdisj S hS
  have hinj : Function.Injective (fun x:ℕ=>h*x) := fun x y he =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0<h) he
  let SQ : Set ℕ := (fun x:ℕ=>h*x) ⁻¹' (↑S : Set ℕ)
  have hSQ : SQ.Finite :=
    (Finset.finite_toSet S).preimage hinj.injOn
  have htw := two_sum_of_dense Fᶜ SQ hSQ (dense_complement F hF)
  obtain ⟨N,hN⟩ := eventually_atTop.1 htw
  have hcover : ∀m≥N,∃x y : ℕ,
      h*x∈A \ (↑S : Set ℕ) ∧ h*y∈A \ (↑S : Set ℕ) ∧ x+y=m := by
    intro m hm
    obtain ⟨x,y,hx,hxs,hy,hys,hs⟩ := hN m hm
    exact ⟨x,y,⟨Or.inr ⟨x,hx,rfl⟩,hxs⟩,⟨Or.inr ⟨y,hy,rfl⟩,hys⟩,hs⟩
  obtain ⟨v,w,hv,_,_⟩ := hcover N le_rfl
  refine ⟨N+h*(u+v),?_⟩
  intro Q hQ e he
  obtain ⟨l,hc,hs,hm⟩ := low_residue_coverage h (A \ (↑S : Set ℕ)) u v N hu hv hcover Q e hQ he
  exact hasSumRep_of_list hc hs hm

/-- Combine low residues, nonwitness high residues and the surviving
representations at designated witnesses. -/
theorem robust_of_residues {h r : ℕ} (hh : 2≤h) {A : Set ℕ} (U : ℕ→ℕ)
    (low : ∀ S:Finset ℕ,S.card<r → ∃ Q₀,∀ Q≥Q₀,∀ e,e+2≤h →
      HasSumRep h (A \ (↑S : Set ℕ)) (h*Q+e))
    (high : ∀ S:Finset ℕ,S.card<r → ∃ Q₀,∀ Q≥Q₀,(∀j,Q≠U j) →
      HasSumRep h (A \ (↑S : Set ℕ)) (h*Q+(h-1)))
    (wit : ∀ j (S:Finset ℕ),S.card<r →
      HasSumRep h (A \ (↑S : Set ℕ)) (h*U j+(h-1)))
    (S : Finset ℕ) (hS : S.card<r) :
    AsymptoticBasis h (A \ (↑S : Set ℕ)) := by
  obtain ⟨L,hL⟩ := low S hS
  obtain ⟨H,hH⟩ := high S hS
  let M := max L H
  refine ⟨h*M,?_⟩
  intro n hn
  let Q := n/h
  let e := n%h
  have hQ : M≤Q := (Nat.le_div_iff_mul_le (by omega : 0<h)).mpr (by simpa [Nat.mul_comm] using hn)
  have he : e<h := Nat.mod_lt _ (by omega)
  have heq : h*Q+e=n := by simpa [Q,e,add_comm] using Nat.mod_add_div n h
  rw [←heq]
  by_cases he' : e+2≤h
  · exact hL Q ((le_max_left _ _).trans hQ) e he'
  · have he1 : e=h-1 := by omega
    rw [he1]
    by_cases hw : ∃j,Q=U j
    · obtain ⟨j,hj⟩ := hw
      rw [hj]
      exact wit j S hS
    · exact hH Q ((le_max_right _ _).trans hQ) (by simpa only [not_exists] using hw)

#print axioms robust_low
#print axioms robust_of_residues

end NathansonRMinimal

