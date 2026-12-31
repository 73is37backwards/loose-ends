module
public import problems.erdos_sarkozy_divisor_constant.lean.NegCofactors
public import problems.erdos_sarkozy_divisor_constant.lean.RoughSquarefree
public import problems.erdos_sarkozy_divisor_constant.lean.NegBinMean
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The natural cutoff represents exactly the strict prime-log cutoff. -/
theorem neg_rough_iff {a y j:ℕ} (ha:0<a) (hy:y=⌊exp (2*negS j)⌋₊) (hy2:2≤y) :
    (∀p∈y.primesLE,¬p∣a) ↔ ∀p∈a.primeFactors,3≤p ∧ 2*negS j<log (p:ℝ) := by
  have hcut:∀p:ℕ, y<p ↔ exp (2*negS j)<(p:ℝ):=by
    intro p
    rw [hy]
    exact Nat.floor_lt (by positivity)
  constructor
  · intro h p hp
    obtain ⟨hpp,hpd,_⟩:=Nat.mem_primeFactors.mp hp
    have hpy:y<p:=by
      by_contra! hle
      exact h p (Nat.mem_primesLE.mpr ⟨hle,hpp⟩) hpd
    have hpR:(0:ℝ)<p:=by exact_mod_cast hpp.pos
    have hl:=log_lt_log (exp_pos _) ((hcut p).mp hpy)
    rw [log_exp] at hl
    exact ⟨by omega,hl⟩
  · intro h p hp hpd
    have H:=Nat.mem_primesLE.mp hp
    have hmem:=Nat.mem_primeFactors.mpr ⟨H.2,hpd,ha.ne'⟩
    have hpR:(0:ℝ)<p:=by exact_mod_cast H.2.pos
    have J:=exp_lt_exp.mpr (h p hmem).2
    rw [exp_log hpR] at J
    exact (not_lt_of_ge H.1) ((hcut p).mpr J)

/-- Union bound for failures of the high-prime occupancy cap. -/
theorem neg_good_count_lower {X N y j B:ℕ} {C e:ℝ} (hC:1<C) (hNX:N≤X)
    (hy:y=⌊exp (2*negS j)⌋₊) (hy2:2≤y)
    (hbad:∀i:ℕ, (((Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p) ∧
          B+1≤(a.primeFactors.filter (fun p=>negBin C p=i)).card)).card:ℝ)≤e) :
    ((roughSquarefreeSet N y).card:ℝ)-((negBin C X+1:ℕ):ℝ)*e≤
      (((Icc 1 N).filter (NegCofactorGood C B j)).card:ℝ) := by
  classical
  let R:=roughSquarefreeSet N y
  let G:=(Icc 1 N).filter (NegCofactorGood C B j)
  let F:=fun i:ℕ=>(Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p) ∧
          B+1≤(a.primeFactors.filter (fun p=>negBin C p=i)).card)
  have hsub:R\G⊆(range (negBin C X+1)).biUnion F:=by
    intro a ha
    obtain ⟨haR,haG⟩:=mem_sdiff.mp ha
    have H:=mem_filter.mp haR
    have haI:=mem_filter.mp H.1
    have ha0:0<a:=by have := (mem_Icc.mp haI.1).1; omega
    have hrough:∀p∈a.primeFactors,3≤p∧2*negS j<log (p:ℝ):=(neg_rough_iff ha0 hy hy2).mp haI.2
    have hpy:∀p∈a.primeFactors,y<p:=by
      intro p hp
      by_contra! Hle
      have Hpr:=Nat.mem_primeFactors.mp hp
      exact haI.2 p (Nat.mem_primesLE.mpr ⟨Hle,Hpr.1⟩) Hpr.2.1
    have hbad':∃i:ℕ,B<(a.primeFactors.filter (fun p=>negBin C p=i)).card:=by
      by_contra! h
      exact haG (mem_filter.mpr ⟨haI.1,H.2,hrough,h⟩)
    obtain ⟨i,hi⟩:=hbad'
    have hnon:(a.primeFactors.filter (fun p=>negBin C p=i)).Nonempty:=card_pos.mp (by omega)
    obtain ⟨p,hp⟩:=hnon
    have hpF:=mem_filter.mp hp
    have hpn:p≤X:=(Nat.le_of_dvd ha0 (Nat.mem_primeFactors.mp hpF.1).2.1).trans ((mem_Icc.mp haI.1).2.trans hNX)
    have hiX:i≤negBin C X:=by
      rw [←hpF.2]
      exact negBin_mono hC (by have :=(hrough p hpF.1).1; omega) hpn
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨haI.1,hpy,by omega⟩⟩
  have hcard:(R\G).card≤∑i∈range (negBin C X+1),(F i).card:=
    (card_le_card hsub).trans card_biUnion_le
  have hcast:((R\G).card:ℝ)≤∑i∈range (negBin C X+1),((F i).card:ℝ):=by exact_mod_cast hcard
  have hsum:∑i∈range (negBin C X+1),((F i).card:ℝ)≤((negBin C X+1:ℕ):ℝ)*e:=by
    calc
      _≤∑i∈range (negBin C X+1),e:=sum_le_sum (fun i _=>hbad i)
      _=_:=by simp
  have hcardRG:R.card≤(R\G).card+G.card:=by
    have H: R⊆(R\G)∪G:=by intro a ha; by_cases h:a∈G <;> simp [h,ha]
    exact (card_le_card H).trans (card_union_le _ _)
  have hRG:(R.card:ℝ)≤((R\G).card:ℝ)+(G.card:ℝ):=by exact_mod_cast hcardRG
  linarith

theorem neg_good_count_upper {N y j B:ℕ} {C:ℝ}
    (hy:y=⌊exp (2*negS j)⌋₊) (hy2:2≤y) :
    ((Icc 1 N).filter (NegCofactorGood C B j)).card≤
      ((Icc 1 N).filter (fun a=>∀p∈a.primeFactors,y<p)).card := by
  apply card_le_card
  intro a ha
  have H:=mem_filter.mp ha
  have h0:0<a:=by have :=(mem_Icc.mp H.1).1; omega
  refine mem_filter.mpr ⟨H.1,?_⟩
  intro p hp
  have hr:∀q∈y.primesLE,¬q∣a:=(neg_rough_iff h0 hy hy2).mpr H.2.2.1
  by_contra! hp'
  have hP:=Nat.mem_primeFactors.mp hp
  exact hr p (Nat.mem_primesLE.mpr ⟨hp',hP.1⟩) hP.2.1
#print axioms neg_good_count_lower
#print axioms neg_good_count_upper
end ErdosSarkozySharp
