module

public import Lean
public import Init.Data.List.Perm

/-! Linear saturation for the convex geometric pattern S₃. -/

@[expose] public section

namespace ConvexS3

abbrev Triple := Nat × Nat × Nat

def Valid (n : Nat) (t : Triple) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n

def Split (t : Triple) (r a b : Nat) : Prop :=
  t = (r,a,b) ∨ t = (a,r,b) ∨ t = (a,b,r)

/-- The orientation in which the first endpoint belongs to the first edge. -/
def Alternating (s t : Triple) : Prop :=
  ∃ r a b c d, a < b ∧ b < c ∧ c < d ∧ Split s r a c ∧ Split t r b d

def Pattern (s t : Triple) : Prop := Alternating s t ∨ Alternating t s

def FanSpec (t : Triple) : Prop :=
  (∃ j, 2 ≤ j ∧ t = (0,1,j)) ∨
  (∃ i, 2 ≤ i ∧ t = (0,i,i+1)) ∨
  (∃ i, 1 ≤ i ∧ t = (i,i+1,i+2))

def Fan (n : Nat) : List Triple :=
  ((List.range' 2 (n-2)).map fun j => (0,1,j)) ++
  ((List.range' 2 (n-3)).map fun i => (0,i,i+1)) ++
  ((List.range' 1 (n-3)).map fun i => (i,i+1,i+2))

theorem mem_fan (hn : 3 ≤ n) : t ∈ Fan n ↔ Valid n t ∧ FanSpec t := by
  simp only [Fan, List.mem_append, List.mem_map, List.mem_range', Nat.one_mul]
  constructor
  · intro h
    rcases h with (⟨j,hj,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩
    · exact ⟨by simp [Valid]; omega, Or.inl ⟨j, by omega, rfl⟩⟩
    · exact ⟨by simp [Valid]; omega, Or.inr (Or.inl ⟨i, by omega, rfl⟩)⟩
    · exact ⟨by simp [Valid]; omega, Or.inr (Or.inr ⟨i, by omega, rfl⟩)⟩
  · rintro ⟨h,hs⟩
    rcases hs with ⟨j,hj,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> simp [Valid] at h
    · exact Or.inl (Or.inl ⟨j, ⟨j-2, by omega, by omega⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, ⟨i-2, by omega, by omega⟩, rfl⟩)
    · exact Or.inr ⟨i, ⟨i-1, by omega, by omega⟩, rfl⟩

theorem split_order (h : Valid n t) (hs : Split t r a b) :
    a < b ∧ r ≠ a ∧ r ≠ b := by
  rcases hs with e | e | e <;> rw [e] at h <;> simp [Valid] at h <;> omega

theorem no_consecutive_left (hv : Valid n t) :
    ¬ Alternating (i,i+1,i+2) t := by
  rintro ⟨r,a,b,c,d,hab,hbc,hcd,hs,ht⟩
  have ht' := split_order hv ht
  simp [Split] at hs
  omega

theorem no_consecutive_right (hv : Valid n s) :
    ¬ Alternating s (i,i+1,i+2) := by
  rintro ⟨r,a,b,c,d,hab,hbc,hcd,hs,ht⟩
  have hs' := split_order hv hs
  simp [Split] at ht
  omega

theorem zero_is_shared (hv : Valid n s) (hw : Valid n t) (hs : s.1 = 0)
    (ht : t.1 = 0) (h1 : Split s r a c) (h2 : Split t r b d)
    (hab : a < b) : r = 0 := by
  rcases h1 with e1|e1|e1 <;> rcases h2 with e2|e2|e2 <;>
    subst s <;> subst t <;> simp [Valid] at * <;> omega

theorem split_anchor (hv : Valid n (0,x,y)) (h : Split (0,x,y) 0 a b) :
    a = x ∧ b = y := by
  simp [Valid] at hv
  simp [Split] at h
  omega

theorem fan_alternating_free (hv : Valid n s) (hw : Valid n t)
    (hs : FanSpec s) (ht : FanSpec t) : ¬ Alternating s t := by
  rcases hs with ⟨j,hj,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rcases ht with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rintro ⟨r,a,b,c,d,hab,hbc,hcd,h1,h2⟩
      have hr := zero_is_shared hv hw rfl rfl h1 h2 hab
      subst r
      have ha := split_anchor hv h1
      have hb := split_anchor hw h2
      omega
    · rintro ⟨r,a,b,c,d,hab,hbc,hcd,h1,h2⟩
      have hr := zero_is_shared hv hw rfl rfl h1 h2 hab
      subst r
      have ha := split_anchor hv h1
      have hb := split_anchor hw h2
      omega
    · exact no_consecutive_right hv
  · rcases ht with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rintro ⟨r,a,b,c,d,hab,hbc,hcd,h1,h2⟩
      have hr := zero_is_shared hv hw rfl rfl h1 h2 hab
      subst r
      have ha := split_anchor hv h1
      have hb := split_anchor hw h2
      omega
    · rintro ⟨r,a,b,c,d,hab,hbc,hcd,h1,h2⟩
      have hr := zero_is_shared hv hw rfl rfl h1 h2 hab
      subst r
      have ha := split_anchor hv h1
      have hb := split_anchor hw h2
      omega
    · exact no_consecutive_right hv
  · exact no_consecutive_left hw

theorem fan_free (hn : 3 ≤ n) (hs : s ∈ Fan n) (ht : t ∈ Fan n) :
    ¬ Pattern s t := by
  obtain ⟨hsValid,hsSpec⟩ := (mem_fan hn).mp hs
  obtain ⟨htValid,htSpec⟩ := (mem_fan hn).mp ht
  intro h
  exact Or.elim h (fan_alternating_free hsValid htValid hsSpec htSpec)
    (fan_alternating_free htValid hsValid htSpec hsSpec)

theorem fan_absorbs (hn : 3 ≤ n) (hv : Valid n t) (hm : t ∉ Fan n) :
    ∃ s ∈ Fan n, Pattern s t := by
  rcases t with ⟨a,b,c⟩
  have hnF : ¬ FanSpec (a,b,c) := fun h => hm ((mem_fan hn).mpr ⟨hv,h⟩)
  simp [Valid] at hv
  by_cases ha : a = 0
  · subst a
    have hb : 2 ≤ b := by
      by_cases hb : 2 ≤ b
      · exact hb
      exfalso
      have h : b = 1 := by omega
      exact hnF (.inl ⟨c, by omega, by simp [h]⟩)
    have hc : b+1 < c := by
      by_cases hc : b+1 < c
      · exact hc
      exfalso
      have h : c = b+1 := by omega
      exact hnF (.inr (.inl ⟨b,hb,by simp [h]⟩))
    refine ⟨(0,1,b+1), (mem_fan hn).mpr ⟨?_, .inl ⟨b+1,by omega,rfl⟩⟩,
      .inl ⟨0,1,b,b+1,c,by omega,by omega,by omega,.inl rfl,.inl rfl⟩⟩
    simp [Valid]; omega
  · by_cases hg : b+1 < c
    · refine ⟨(0,b,b+1), (mem_fan hn).mpr ⟨?_, .inr (.inl ⟨b,by omega,rfl⟩)⟩,
        .inl ⟨b,0,a,b+1,c,by omega,by omega,by omega,.inr (.inl rfl),.inr (.inl rfl)⟩⟩
      simp [Valid]; omega
    · have hga : a < b-1 := by
        by_cases hga : a < b-1
        · exact hga
        exfalso
        have h1 : b = a+1 := by omega
        have h2 : c = a+2 := by omega
        exact hnF (.inr (.inr ⟨a,by omega,by simp [h1,h2]⟩))
      refine ⟨(0,b-1,b), (mem_fan hn).mpr ⟨?_, .inr (.inl ⟨b-1,by omega,?_⟩)⟩,
        .inl ⟨b,0,a,b-1,c,by omega,hga,by omega,.inr (.inr rfl),.inr (.inl rfl)⟩⟩
      · simp [Valid]; omega
      · simp; omega

theorem fan_length (hn : 3 ≤ n) : (Fan n).length = 3*n-8 := by
  simp [Fan]
  omega

theorem linear_saturation_construction (hn : 3 ≤ n) :
  ∃ H : List Triple,
    (∀ t ∈ H, Valid n t) ∧
    (∀ s ∈ H, ∀ t ∈ H, ¬ Pattern s t) ∧
    (∀ t, Valid n t → t ∉ H → ∃ s ∈ H, Pattern s t) ∧
    H.length = 3*n-8 :=
  ⟨Fan n, fun _ hm => ((mem_fan hn).mp hm).1,
   fun _ hs _ ht => fan_free hn hs ht, fun _ => fan_absorbs hn, fan_length hn⟩



def Saturated (n : Nat) (H : List Triple) : Prop :=
  (∀ t ∈ H, Valid n t) ∧
  (∀ s ∈ H, ∀ t ∈ H, ¬ Pattern s t) ∧
  (∀ t, Valid n t → t ∉ H → ∃ s ∈ H, Pattern s t)

theorem nodup_map_explicit {l : List α} (h : l.Nodup) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.imp (fun ne eq => ne (inj _ _ eq))

theorem fan_nodup : (Fan n).Nodup := by
  unfold Fan
  rw [List.nodup_iff_pairwise_ne, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact nodup_map_explicit List.nodup_range' _ (fun _ _ h => congrArg (fun t : Triple => t.2.2) h)
  · exact nodup_map_explicit List.nodup_range' _ (fun _ _ h => congrArg (fun t : Triple => t.2.1) h)
  · intro a ha b hb he
    rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
    rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
    obtain ⟨k,_,ej⟩ := List.mem_range'.mp hj
    have q := congrArg (fun t : Triple => t.2.1) he
    simp at q ej
    omega
  · exact nodup_map_explicit List.nodup_range' _ (fun _ _ h => congrArg (fun t : Triple => t.1) h)
  · intro a ha b hb he
    rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
    obtain ⟨k,_,ej⟩ := List.mem_range'.mp hj
    rcases List.mem_append.mp ha with hx|hx <;>
      rcases List.mem_map.mp hx with ⟨i,_,rfl⟩ <;>
      have q := congrArg (fun t : Triple => t.1) he <;> simp at q ej <;> omega

/-- All cyclic intervals of three vertices, as increasing triples, for n ≥ 4. -/
def Boundary (n : Nat) : List Triple :=
  ((List.range (n-2)).map fun i => (i,i+1,i+2)) ++ [(0,1,n-1), (0,n-2,n-1)]

theorem boundary_nodup (hn : 4 ≤ n) : (Boundary n).Nodup := by
  unfold Boundary
  rw [List.nodup_iff_pairwise_ne, List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · exact nodup_map_explicit List.nodup_range _ (fun _ _ h => congrArg (fun t : Triple => t.1) h)
  · simp
    omega
  · intro a ha b hb
    rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
    simp at hb
    rcases hb with rfl|rfl <;> simp <;> omega

theorem boundary_length (hn : 4 ≤ n) : (Boundary n).length = n := by
  simp [Boundary]; omega

theorem boundary_isolated (hn : 4 ≤ n) (hb : b ∈ Boundary n) (ht : Valid n t) :
    Valid n b ∧ ¬ Pattern b t := by
  simp only [Boundary, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with ⟨i,hi,rfl⟩ | rfl | rfl
  · exact ⟨by simp [Valid]; omega, fun h => h.elim (no_consecutive_left ht) (no_consecutive_right ht)⟩
  · refine ⟨by simp [Valid]; omega, ?_⟩
    intro h
    rcases h with ⟨r,a,b,c,d,hab,hbc,hcd,hf,hg⟩ | ⟨r,a,b,c,d,hab,hbc,hcd,hf,hg⟩
    · rcases hf with ex|ex|ex <;> rcases hg with ey|ey|ey <;>
        simp_all [Valid] <;> omega
    · rcases hf with ex|ex|ex <;> rcases hg with ey|ey|ey <;>
        simp_all [Valid] <;> omega
  · refine ⟨by simp [Valid]; omega, ?_⟩
    intro h
    rcases h with ⟨r,a,b,c,d,hab,hbc,hcd,hf,hg⟩ | ⟨r,a,b,c,d,hab,hbc,hcd,hf,hg⟩
    · rcases hf with ex|ex|ex <;> rcases hg with ey|ey|ey <;>
        simp_all [Valid] <;> omega
    · rcases hf with ex|ex|ex <;> rcases hg with ey|ey|ey <;>
        simp_all [Valid] <;> omega

theorem boundary_valid (hn : 4 ≤ n) (hb : b ∈ Boundary n) : Valid n b :=
  (boundary_isolated hn hb (t := (0,1,2)) (by simp [Valid]; omega)).1

theorem linear_lower_bound (hn : 4 ≤ n) (hH : Saturated n H) : n ≤ H.length := by
  rw [← boundary_length hn]
  apply List.Nodup.length_le_of_subset (boundary_nodup hn)
  intro b hb
  by_cases hm : b ∈ H
  · exact hm
  · obtain ⟨s,hs,hp⟩ := hH.2.2 b (boundary_valid hn hb) hm
    have hi := (boundary_isolated hn hb (hH.1 s hs)).2
    exact False.elim (hi (hp.elim Or.inr Or.inl))

theorem exists_saturated_fan (hn : 3 ≤ n) :
    ∃ H, H.Nodup ∧ Saturated n H ∧ H.length = 3*n-8 :=
  ⟨Fan n, fan_nodup,
    ⟨fun _ hm => ((mem_fan hn).mp hm).1,
      fun _ hs _ ht => fan_free hn hs ht, fun _ => fan_absorbs hn⟩,
    fan_length hn⟩


/-- The order-of-growth conclusion, as two explicit bounds for the minimum. -/
theorem linear_order_of_growth (hn : 4 ≤ n) :
    (∀ H, Saturated n H → n ≤ H.length) ∧
    ∃ H, H.Nodup ∧ Saturated n H ∧ H.length = 3*n-8 := by
  exact ⟨fun _ => linear_lower_bound hn, exists_saturated_fan (by omega)⟩



/-- For distinct, valid triples the two exclusive pairs of a pattern really are
disjoint and the common entry is different from all four of their entries. -/
theorem alternating_distinct (hs : Valid n s) (ht : Valid n t)
    (hp : Alternating s t) :
    ∃ r a b c d, a < b ∧ b < c ∧ c < d ∧
      r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d ∧ Split s r a c ∧ Split t r b d := by
  obtain ⟨r,a,b,c,d,hab,hbc,hcd,hf,hg⟩ := hp
  have ⟨_,hra,hrc⟩ := split_order hs hf
  have ⟨_,hrb,hrd⟩ := split_order ht hg
  exact ⟨r,a,b,c,d,hab,hbc,hcd,hra,hrb,hrc,hrd,hf,hg⟩

/-- No positive logarithmic lower bound: any positive lower constant
implies one of the form 1/k; dyadic n suffice to refute it. -/
theorem refutes_logarithmic_lower_bound (k N : Nat) :
    ∃ n ≥ N, ∃ H, H.Nodup ∧ Saturated n H ∧ k * H.length < n * n.log2 := by
  let m := 3*k + N + 5
  let n := 2^m
  have hm : m < n := Nat.lt_two_pow_self
  have hn : 4 ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hln : n.log2 = m := Nat.log2_two_pow
  obtain ⟨_,H,hd,hH,hlen⟩ := linear_order_of_growth hn
  refine ⟨n,hnN,H,hd,hH,?_⟩
  have h₁ : k * H.length ≤ n * (3*k) := by
    calc
      k * H.length ≤ k * (3*n) := Nat.mul_le_mul_left _ (by omega)
      _ = n * (3*k) := by simp [Nat.mul_comm, Nat.mul_assoc]
  have h₂ : n * (3*k) < n * n.log2 := by
    apply Nat.mul_lt_mul_of_pos_left
    · omega
    · omega
  exact Nat.lt_of_le_of_lt h₁ h₂


end ConvexS3
