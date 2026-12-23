module

public import problems.stable_maximal_variation.lean.EnvelopeBounds

@[expose] public section


set_option warningAsError true

namespace StableMaximal

def pathCost (f : ℝ → ℝ) (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | b::l => |f b-f a| + pathCost f b l

def pathOrdered (a : ℝ) : List ℝ → Prop
  | [] => True
  | b::l => a≤b ∧ pathOrdered b l

inductive Zig (g : ℝ → ℝ) : Bool → ℝ → List ℝ → Prop
  | nil (up a) : Zig g up a []
  | rise {a b l} (h : g a<g b) (tail : Zig g false b l) : Zig g true a (b::l)
  | fall {a b l} (h : g b<g a) (tail : Zig g true b l) : Zig g false a (b::l)

theorem compress_step (g : ℝ → ℝ) (a : ℝ) (l : List ℝ)
    (ho : pathOrdered a l) :
    (∃ up, Zig g up a l) ∨ ∃ l', l'.length < l.length ∧
      pathOrdered a l' ∧ pathCost g a l'=pathCost g a l := by
  induction l generalizing a with
  | nil => exact Or.inl ⟨true, Zig.nil _ _⟩
  | cons b l ih =>
    obtain ⟨hab, hbl⟩ := ho
    rcases ih b hbl with ⟨up, hz⟩ | ⟨l', hlen, hord, hcost⟩
    · cases l with
      | nil =>
        rcases lt_trichotomy (g a) (g b) with h | h | h
        · exact Or.inl ⟨true,Zig.rise h (Zig.nil _ _)⟩
        · refine Or.inr ⟨[], by simp, trivial, ?_⟩
          simp [pathCost,h]
        · exact Or.inl ⟨false,Zig.fall h (Zig.nil _ _)⟩
      | cons c l =>
        have hbc : b≤c := hbl.1
        have hcl : pathOrdered c l := hbl.2
        cases hz with
        | rise h1 ht =>
          by_cases h2 : g b<g a
          · exact Or.inl ⟨false,Zig.fall h2 (Zig.rise h1 ht)⟩
          · have h2' : g a≤g b := le_of_not_gt h2
            refine Or.inr ⟨c::l, by simp, ⟨hab.trans hbc,hcl⟩, ?_⟩
            simp only [pathCost, abs_of_nonneg (sub_nonneg.mpr h2'),
              abs_of_nonneg (sub_nonneg.mpr h1.le), abs_of_nonneg (sub_nonneg.mpr (h2'.trans h1.le))]
            ring
        | fall h1 ht =>
          by_cases h2 : g a<g b
          · exact Or.inl ⟨true,Zig.rise h2 (Zig.fall h1 ht)⟩
          · have h2' : g b≤g a := le_of_not_gt h2
            refine Or.inr ⟨c::l, by simp, ⟨hab.trans hbc,hcl⟩, ?_⟩
            simp only [pathCost, abs_of_nonpos (sub_nonpos.mpr h2'),
              abs_of_nonpos (sub_nonpos.mpr h1.le), abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2'))]
            ring
    · exact Or.inr ⟨b::l', by simpa using hlen, ⟨hab,hord⟩, by simp [pathCost,hcost]⟩

theorem compress (g : ℝ → ℝ) (a : ℝ) (l : List ℝ)
    (ho : pathOrdered a l) : ∃ l' up, pathOrdered a l' ∧ Zig g up a l' ∧
      pathCost g a l'=pathCost g a l := by
  rcases compress_step g a l ho with ⟨up,hz⟩ | ⟨l',hlen,hord,hcost⟩
  · exact ⟨l,up,ho,hz,rfl⟩
  · obtain ⟨l'',up,hord',hz,hcost'⟩ := compress g a l' hord
    exact ⟨l'',up,hord',hz,hcost'.trans hcost⟩
termination_by l.length

theorem valley_path (f g : ℝ → ℝ) (hg : Continuous g) (hc : NoConcaveContact f g)
    (U : ℝ) (hU : ∀ x, g x≤U) (hfg : ∀ x, f x≤g x)
    (ε : ℝ) (he : 0<ε) (a : ℝ) (l : List ℝ)
    (ho : pathOrdered a l) (hz : Zig g true a l) :
    ∃ l', pathOrdered a l' ∧ pathCost g a l ≤ pathCost f a l' + (l.length : ℝ)*ε := by
  cases hz with
  | nil => exact ⟨[],trivial,by simp [pathCost]⟩
  | @rise a b l hab hz =>
    have habx : a<b := lt_of_le_of_ne ho.1 (by intro h; rw [h] at hab; exact lt_irrefl _ hab)
    cases hz with
    | nil =>
      obtain ⟨t,hat,ht⟩ := right_peak f g hg hc U a b ε hU habx hab he
      refine ⟨[t],⟨hat,trivial⟩,?_⟩
      simp only [pathCost,List.length_cons,List.length_nil,Nat.cast_succ,Nat.cast_zero,zero_add,one_mul,add_zero]
      rw [abs_of_pos (sub_pos.mpr hab)]
      linarith [le_abs_self (f t-f a),hfg a]
    | @fall b c l hbc htail =>
      have hbcx : b<c := lt_of_le_of_ne ho.2.1 (by intro h; rw [h] at hbc; exact lt_irrefl _ hbc)
      obtain ⟨t,ht,htval⟩ := interior_peak f g hg hc a b c ε habx hbcx hab hbc he
      obtain ⟨l',hord,hcost⟩ := valley_path f g hg hc U hU hfg ε he c l ho.2.2 htail
      refine ⟨t::c::l',⟨ht.1,ht.2,hord⟩,?_⟩
      simp only [pathCost,List.length_cons,Nat.cast_succ]
      rw [abs_of_pos (sub_pos.mpr hab),abs_of_neg (sub_neg.mpr hbc)]
      linarith [le_abs_self (f t-f a),neg_le_abs (f c-f t),hfg a,hfg c]
termination_by l.length

theorem peak_path (f g : ℝ → ℝ) (hg : Continuous g) (hc : NoConcaveContact f g)
    (U : ℝ) (hU : ∀ x, g x≤U) (hfg : ∀ x, f x≤g x)
    (ε : ℝ) (he : 0<ε) (a : ℝ) (l : List ℝ)
    (ho : pathOrdered a l) (hz : Zig g false a l) :
    ∃ t l', pathOrdered t l' ∧ pathCost g a l ≤ pathCost f t l' + (l.length : ℝ)*ε := by
  cases hz with
  | nil => exact ⟨a,[],trivial,by simp [pathCost]⟩
  | @fall a b l hab hz =>
    have habx : a<b := lt_of_le_of_ne ho.1 (by intro h; rw [h] at hab; exact lt_irrefl _ hab)
    obtain ⟨t,ht,htval⟩ := left_peak f g hg hc U a b ε hU habx hab he
    obtain ⟨l',hord,hcost⟩ := valley_path f g hg hc U hU hfg ε he b l ho.2 hz
    refine ⟨t,b::l',⟨ht,hord⟩,?_⟩
    simp only [pathCost,List.length_cons,Nat.cast_succ]
    rw [abs_of_neg (sub_neg.mpr hab)]
    linarith [neg_le_abs (f b-f t),hfg b]

/-- Every finite ordered partition sum of g is controlled by any common upper
bound for all finite ordered partition sums of f. -/
theorem envelope_variation (f g : ℝ → ℝ) (hg : Continuous g) (hc : NoConcaveContact f g)
    (U : ℝ) (hU : ∀ x, g x≤U) (hfg : ∀ x, f x≤g x)
    (V : ℝ) (hV : ∀ a l, pathOrdered a l → pathCost f a l≤V) :
    ∀ a l, pathOrdered a l → pathCost g a l≤V := by
  intro a l ho
  obtain ⟨l',up,hord,hz,hcost⟩ := compress g a l ho
  rw [← hcost]
  by_contra! hbad
  let ε := (pathCost g a l'-V)/((l'.length : ℝ)+1)
  have he : 0<ε := div_pos (by linarith) (by positivity)
  have heq : ((l'.length : ℝ)+1)*ε=pathCost g a l'-V := by
    dsimp [ε]; field_simp
  cases up with
  | false =>
    obtain ⟨t,l'',ho'',hc''⟩ := peak_path f g hg hc U hU hfg ε he a l' hord hz
    linarith [hV t l'' ho'']
  | true =>
    obtain ⟨l'',ho'',hc''⟩ := valley_path f g hg hc U hU hfg ε he a l' hord hz
    linarith [hV a l'' ho'']

end StableMaximal
