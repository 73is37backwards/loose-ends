module

public import problems.freiman_restricted_deficit.lean.ParityRelations

@[expose] public section


namespace FreimanRestricted
open Finset BigOperators

variable {r d : ℕ}

lemma odd_relation (g : Fin d → ℤ) (L : ℕ) (c : Fin d → ℤ)
    (hc : c ≠ 0) (hcb : ∀ j, |c j| ≤ (L : ℤ)) (hc0 : dot g c = 0) :
    ∃ b : Fin d → ℤ, (∀ j, |b j| ≤ (L : ℤ)) ∧ dot g b = 0 ∧
      ∃ j, (b j : ZMod 2) ≠ 0 := by
  classical
  let P := fun (n : ℕ) => ∀ c : Fin d → ℤ, (∑ j,(c j).natAbs) = n →
    c ≠ 0 → (∀ j, |c j| ≤ (L : ℤ)) → dot g c = 0 →
    ∃ b : Fin d → ℤ, (∀ j, |b j| ≤ (L : ℤ)) ∧ dot g b = 0 ∧
      ∃ j, (b j : ZMod 2) ≠ 0
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b hbn hb hbabs hb0
      by_cases hodd : ∃ j, (b j : ZMod 2) ≠ 0
      · exact ⟨b,hbabs,hb0,hodd⟩
      · push Not at hodd
        have he : ∀ j, (2:ℤ) ∣ b j := fun j =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (b j) 2).mp (hodd j)
        choose b' hb' using he
        have hb'ne : b' ≠ 0 := by
          intro hz
          apply hb
          ext j
          change b j = 0
          rw [hb' j, show b' j=0 from congrFun hz j]
          ring
        have habs : ∀ j, |b' j|≤(L:ℤ) := by
          intro j
          have hh:=hbabs j
          rw [hb' j, abs_mul] at hh
          norm_num at hh
          linarith [abs_nonneg (b' j)]
        have hdot : dot g b = 2*dot g b' := by
          simp only [dot,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [hb' j]
          ring
        have hbn' : n=2*(∑ j,(b' j).natAbs) := by
          rw [← hbn,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [hb' j,Int.natAbs_mul]
          norm_num
        have hpos : 0 < ∑ j,(b' j).natAbs := by
          by_contra hneg
          have hz : (∑ j,(b' j).natAbs)=0 := by omega
          apply hb'ne
          ext j
          have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j (Finset.mem_univ _)
          simpa using hj
        have hlt : ∑ j,(b' j).natAbs < n := by omega
        exact ih _ hlt b' rfl hb'ne habs (by omega)
  exact hP _ c rfl hc hcb hc0

lemma center_basis (i : Fin r) : center (some i) = Pi.basisFun (ZMod 2) (Fin r) i := by
  ext j
  rw [Pi.basisFun_apply]
  by_cases hij : i=j
  · subst j; simp [center,reduce₂,centerZ]
  · simp [center,reduce₂,centerZ,hij]

lemma coordinate_span (g : Fin r → ℤ) (L : ℕ) :
    Submodule.span (ZMod 2) (Set.range fun i : Fin r => (relSpan g L).mkQ (center (some i))) = ⊤ := by
  classical
  let H := relSpan g L
  let b := Pi.basisFun (ZMod 2) (Fin r)
  have heq : Set.range (fun i : Fin r => H.mkQ (center (some i))) =
      H.mkQ '' Set.range b := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨b i,⟨i,rfl⟩,by change H.mkQ (b i) = H.mkQ (center (some i)); rw [center_basis]⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,by change H.mkQ (center (some i)) = H.mkQ (b i); rw [center_basis]⟩
  change Submodule.span _ (Set.range (fun i : Fin r => H.mkQ (center (some i)))) = ⊤
  rw [heq, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr H.mkQ_surjective

lemma independent_coords (g : Fin r → ℤ) (L d : ℕ) (hd : 0<d)
    (hm : 2^(d-1)<r+1)
    (hinj : Function.Injective fun o : Option (Fin r) => (relSpan g L).mkQ (center o)) :
    ∃ idx : Fin d → Fin r, LinearIndependent (ZMod 2)
      (fun j => (relSpan g L).mkQ (center (some (idx j)))) := by
  classical
  let : Fintype (Q g L) := Fintype.ofFinite _
  let V := Q g L
  have hcard := Fintype.card_le_of_injective _ hinj
  change Fintype.card (Option (Fin r)) ≤ Fintype.card V at hcard
  rw [Fintype.card_option, Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hcard
  have hdle : d ≤ Module.finrank (ZMod 2) V := by
    by_contra! h
    have hh : Module.finrank (ZMod 2) V ≤ d-1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0<2) hh
    omega
  let f : Fin r → V := fun i => (relSpan g L).mkQ (center (some i))
  have hspan : Submodule.span (ZMod 2) (Set.range f) = ⊤ := coordinate_span g L
  obtain ⟨v, hvmem, _, hvind⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) (Set.range f)
  have hle : d ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) := by
    rw [hspan,finrank_top]; exact hdle
  let e : Fin d → Fin (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f))) :=
    Fin.castLE hle
  have hev : Function.Injective e := Fin.castLE_injective hle
  have hh : ∀ j : Fin d, ∃ i : Fin r, f i = v (e j) := by
    intro j; exact hvmem (e j)
  choose idx hidx using hh
  refine ⟨idx, ?_⟩
  have hcomp := hvind.comp e hev
  have hequal : (fun j => (relSpan g L).mkQ (center (some (idx j)))) = v ∘ e := by
    ext j
    exact hidx j
  rw [hequal]
  exact hcomp

lemma many_shifts (g : Fin r → ℤ) (L d : ℕ) (hd : 0<d)
    (hm : 2^(d-1)<r+1)
    (hinj : Function.Injective fun o : Option (Fin r) => (relSpan g L).mkQ (center o)) :
    ∃ idx : Fin d → Fin r,
      Function.Injective (fun t : Fin d → Fin (L+1) => ∑ j,(t j : ℤ)*g (idx j)) ∧
      Function.Injective idx := by
  classical
  obtain ⟨idx,hli⟩ := independent_coords g L d hd hm hinj
  have hidx : Function.Injective idx := by
    intro i j h
    apply hli.injective
    change (relSpan g L).mkQ (center (some (idx i))) = (relSpan g L).mkQ (center (some (idx j)))
    rw [h]
  refine ⟨idx, ?_,hidx⟩
  intro t u heq
  by_contra hne
  let c : Fin d → ℤ := fun j => (t j : ℤ)-(u j : ℤ)
  have hcn : c ≠ 0 := by
    intro h
    apply hne
    ext j
    have hh := congrFun h j
    change (t j : ℤ)-(u j : ℤ)=0 at hh
    exact_mod_cast sub_eq_zero.mp hh
  have hcb : ∀ j, |c j|≤(L:ℤ) := by
    intro j
    have ht := (t j).isLt
    have hu := (u j).isLt
    change |(t j : ℤ)-(u j : ℤ)|≤(L:ℤ)
    rw [abs_le]
    omega
  have hc0 : dot (g ∘ idx) c = 0 := by
    simpa [dot,c,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr heq
  obtain ⟨b,hbabs,hb0,j,hj⟩ := odd_relation (g ∘ idx) L c hcn hcb hc0
  let B : Fin d → Fin r → ℤ := fun j => b j • centerZ (some (idx j))
  let C : Fin r → ℤ := ∑ j, B j
  have hB (i : Fin r) : C i = ∑ j, if idx j=i then b j else 0 := by
    simp only [C,Finset.sum_apply,B]
    apply Finset.sum_congr rfl
    intro j _
    change b j * centerZ (some (idx j)) i = _
    by_cases h : idx j=i <;> simp [centerZ,h]
  have hCabs : ∀ i, |C i| ≤ (L:ℤ) := by
    intro i
    by_cases hi : ∃ j, idx j=i
    · obtain ⟨k,hk⟩ := hi
      rw [hB,Finset.sum_eq_single k]
      · simpa [hk] using hbabs k
      · intro l _ hl
        have hh : idx l ≠ i := fun h => hl (hidx (h.trans hk.symm))
        simp [hh]
      · simp
    · rw [hB,Finset.sum_eq_zero]
      · simp
      · intro k _
        have hk : idx k ≠ i := fun h => hi ⟨k,h⟩
        rw [ite_eq_right hk]
  have hC0 : dot g C = 0 := by
    rw [show C=∑ j,B j from rfl, dot_sum]
    have hb' (j : Fin d) : dot g (B j) = b j*g (idx j) := by
      calc
        _ = b j * dot g (centerZ (some (idx j))) := by
          simp only [B,dot,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          change (b j * centerZ (some (idx j)) l) * g l = b j * (centerZ (some (idx j)) l * g l)
          ring
        _ = _ := by rw [dot_center]; rfl
    simp_rw [hb']
    exact hb0
  have hH : reduce₂ C ∈ relSpan g L := Submodule.subset_span ⟨C,hCabs,hC0,rfl⟩
  have hCred : reduce₂ C = ∑ j, (b j : ZMod 2) • center (some (idx j)) := by
    rw [show C=∑ j,B j from rfl,reduce_sum]
    apply Finset.sum_congr rfl
    intro j _
    ext l
    simp [B,reduce₂,center,zsmul_eq_mul,smul_eq_mul]
  have hh : ∑ j, (b j : ZMod 2) • (relSpan g L).mkQ (center (some (idx j))) = 0 := by
    have hr : (∑ j, (b j : ZMod 2) • center (some (idx j))) = reduce₂ C := hCred.symm
    simp_rw [← map_smul] 
    rw [← map_sum,hr]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hH
  exact hj ((Fintype.linearIndependent_iff.mp hli) _ hh j)

end FreimanRestricted

#print axioms FreimanRestricted.many_shifts
