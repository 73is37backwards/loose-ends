module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeLevel
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset

/-- Sublevel cardinalities of an injective label function increase by at most
one per integer step, and therefore realize every intermediate integer. -/
theorem fs_filter_cut_exists (K N z : ℕ) (f : ℕ→ℕ)
    (hinj : ∀ a<K,∀ b<K, f a=f b → a=b)
    (hbound : ∀ a<K, f a<N) (hz : z≤K) :
    ∃ cut≤N, ((range K).filter (fun q=>f q<cut)).card=z := by
  let F : ℕ → Finset ℕ := fun cut => (range K).filter (fun q => f q<cut)
  have hstep : ∀ cut, (F (cut+1)).card≤(F cut).card+1 := by
    intro cut
    have hsub : F cut⊆F (cut+1) := by
      intro x hx
      obtain ⟨hxR,hxF⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxR,by omega⟩
    have H : ((F (cut+1))\(F cut)).card≤1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha',ha''⟩ := mem_sdiff.mp ha
      obtain ⟨hb',hb''⟩ := mem_sdiff.mp hb
      obtain ⟨haR,haF⟩ := mem_filter.mp ha'
      obtain ⟨hbR,hbF⟩ := mem_filter.mp hb'
      have haN : ¬f a<cut := fun h => ha'' (mem_filter.mpr ⟨haR,h⟩)
      have hbN : ¬f b<cut := fun h => hb'' (mem_filter.mpr ⟨hbR,h⟩)
      exact hinj a (mem_range.mp haR) b (mem_range.mp hbR) (by omega)
    rw [card_sdiff_of_subset hsub] at H
    omega
  have H : ∀ n : ℕ, z≤(F n).card → ∃ cut≤n,(F cut).card=z := by
    intro n
    induction n with
    | zero =>
      intro h
      exact ⟨0,le_rfl,by simpa [F,eq_comm] using h⟩
    | succ n ih =>
      intro h
      by_cases h' : z≤(F n).card
      · obtain ⟨cut,hcut,he⟩ := ih h'
        exact ⟨cut,by omega,he⟩
      · have H := hstep n
        exact ⟨n+1,le_rfl,by omega⟩
  have hN : F N=range K := filter_true_of_mem (fun a ha => hbound a (mem_range.mp ha))
  apply H N
  rw [hN,card_range]
  exact hz

theorem fs_level_cut_exists {K N z : ℕ} (hKN : K<N) (hc : Nat.Coprime K N) (hz : z≤K) :
    ∃ cut≤N, ((range K).filter (fun q=>fsLevel K N 0 q<cut)).card=z := by
  apply fs_filter_cut_exists K N z (fsLevel K N 0) _ _ hz
  · intro a ha b hb he
    exact fsLevel_inj (by omega) hc (by omega) (by omega) he
  · intro a _
    exact fsLevel_bound (q:=a) (by omega)

/-- A class physically after the initial row-zero start contributes exactly rows
0,...,K−1 to its window, regardless of the initial class. -/
theorem fs_late_class_window {d K N c : ℕ} (hKN : K<N) (hc : c<d)
    (i : Fin (d*N)) (hi : i.val<d) (hic : i.val<c)
    (x : Fin (d*N)) (hx : x.val%d=c) :
    x∈edge (d*K) i ↔ x.val/d<K := by
  have hd : 0<d := by omega
  have hxq : x.val/d<N := (Nat.div_lt_iff_lt_mul hd).2 (by simp [Nat.mul_comm,x.isLt])
  have he := fs_window_row (d:=d) (K:=K) (N:=N) (b:=i.val)
    (c:=c) (q:=0) (s:=x.val/d) (by omega) hi hc (by omega) hxq
  have hxval : d*(x.val/d)+c=x.val := by rw [←hx,Nat.div_add_mod]
  rw [hxval,Nat.mul_zero,Nat.zero_add,fsStart] at he
  simp only [show ¬ (c < i.val) by omega,ite_false,Nat.add_zero,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hxq] at he
  exact (fs_window_edge (Nat.mul_le_mul_left d hKN.le) i x).symm.trans he

theorem fs_late_class_count {d K N c : ℕ} (hKN : K<N) (hc : c<d)
    (i : Fin (d*N)) (hi : i.val<d) (hic : i.val<c)
    (P : ℕ→Prop) [DecidablePred P] :
    ((edge (d*K) i).filter (fun x=>x.val%d=c ∧ P (x.val/d))).card =
      ((range K).filter P).card := by
  let X := (edge (d*K) i).filter (fun x=>x.val%d=c ∧ P (x.val/d))
  have hd : 0<d := by omega
  have he : X.image (fun x=>x.val/d)=(range K).filter P := by
    ext q
    simp only [mem_image,mem_filter,mem_range,X]
    constructor
    · rintro ⟨x,⟨he,hxc,hxp⟩,rfl⟩
      exact ⟨(fs_late_class_window hKN hc i hi hic x hxc).1 he,hxp⟩
    · rintro ⟨hq,hp⟩
      let x : Fin (d*N) := ⟨d*q+c,by
        have H := Nat.mul_le_mul_left d (show q+1≤N by omega)
        rw [Nat.mul_add,Nat.mul_one] at H
        omega⟩
      have hxc : x.val%d=c := by dsimp [x]; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
      have hxq : x.val/d=q := by dsimp [x]; rw [Nat.mul_add_div hd,Nat.div_eq_of_lt hc,Nat.add_zero]
      exact ⟨x,⟨(fs_late_class_window hKN hc i hi hic x hxc).2 (by simpa [hxq] using hq),
        hxc,by simpa [hxq] using hp⟩,hxq⟩
  have H := congrArg Finset.card he
  rw [card_image_of_injOn] at H
  · exact H
  · intro x hx y hy hxy
    obtain ⟨_,hxc,_⟩ := mem_filter.mp hx
    obtain ⟨_,hyc,_⟩ := mem_filter.mp hy
    apply Fin.ext
    have HX := Nat.div_add_mod x.val d
    have HY := Nat.div_add_mod y.val d
    change x.val/d=y.val/d at hxy
    rw [hxy,hxc,←hyc] at HX
    exact HX.symm.trans HY

theorem fs_late_class_prefix {d K N c cut : ℕ} (hKN : K<N) (hc : c<d)
    (i : Fin (d*N)) (hi : i.val<d) (hic : i.val<c) :
    ((edge (d*K) i).filter (fun x=>x.val%d=c ∧ fsLevel K N 0 (x.val/d)<cut)).card =
      ((range K).filter (fun q=>fsLevel K N 0 q<cut)).card :=
  fs_late_class_count hKN hc i hi hic (fun q=>fsLevel K N 0 q<cut)

theorem fs_late_class_suffix {d K N c cut : ℕ} (hKN : K<N) (hc : c<d)
    (i : Fin (d*N)) (hi : i.val<d) (hic : i.val<c) :
    ((edge (d*K) i).filter (fun x=>x.val%d=c ∧ cut≤fsLevel K N 0 (x.val/d))).card =
      ((range K).filter (fun q=>cut≤fsLevel K N 0 q)).card :=
  fs_late_class_count hKN hc i hi hic (fun q=>cut≤fsLevel K N 0 q)

theorem fs_level_suffix_cut_exists {K N z : ℕ} (hKN : K<N) (hc : Nat.Coprime K N) (hz : z≤K) :
    ∃ cut≤N, ((range K).filter (fun q=>cut≤fsLevel K N 0 q)).card=z := by
  obtain ⟨cut,hcut,he⟩ := fs_level_cut_exists hKN hc (show K-z≤K by omega)
  have H := Finset.card_filter_add_card_filter_not (s:=range K) (fun q=>fsLevel K N 0 q<cut)
  simp only [not_lt,card_range,he] at H
  exact ⟨cut,hcut,by omega⟩

end LSZTightCycles.GeneralCycle
