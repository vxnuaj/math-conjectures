import Msverify.K3.Independent.Forward

namespace Msverify.K3.Forward

open Finset

variable {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {p : Ω → ℝ} {D b : ℝ}
  {G G' : Ω → Ω → Ω → Prop} {E A B C : Finset Ω}
  {H : Ω → Ω → Prop}

/-! Before any constraint involving the light token we can keep its position free. -/

def Free (p : Ω → ℝ) (D : ℝ) (G : Ω → Ω → Ω → Prop) : Prop :=
  ∃ H, Dense p D H ∧ ∀ i j k, H i j → G i j k

def Move (p : Ω → ℝ) (D b : ℝ) (E : Finset Ω) (G G' : Ω → Ω → Ω → Prop) : Prop :=
  ∀ i j k i' j' k', G i j k →
    |load D b E i j k - ∑ a ∈ E, p a| ≤ D →
    Exchange E i i' → Exchange E j j' → Exchange E k k' → G' i' j' k'

omit [Fintype Ω] in
theorem free_initial (p : Ω → ℝ) (D : ℝ) (h : ∀ i j k, G i j k) : Free p D G := by
  refine ⟨fun _ _ => True,⟨fun _ => trivial,?_⟩,fun _ _ _ _ => h _ _ _⟩
  rintro A B ⟨i,hi⟩ ⟨j,hj⟩ _
  exact ⟨i,hi,j,hj,trivial⟩

omit [DecidableEq Ω] [Fintype Ω] in
private theorem subset_mass (hp : ∀ i, 0 < p i) (h : A ⊆ B) :
    (∑ i ∈ A, p i) ≤ ∑ i ∈ B, p i :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hp i).le)

omit [Fintype Ω] in
private theorem relaxed (d : Dense p D H) (E : Finset Ω) :
    Dense p D (fun i j => H i j ∨ i ∈ E ∨ j ∈ E) := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro A B ha hb hm
    obtain ⟨i,hi,j,hj,h⟩ := d.hit ha hb hm
    exact ⟨i,hi,j,hj,Or.inl h⟩
  rintro i j (h|h|h)
  · exact Or.inl (d.symm h)
  · exact Or.inr (Or.inr h)
  exact Or.inr (Or.inl h)

omit [Fintype Ω] in
private theorem hit_large (d : Dense p D H) (hp : ∀ i, 0 < p i)
    (hd : 0 < D) (he : D < ∑ i ∈ E, p i) (i : Ω) : ∃ j ∈ E, H j i := by
  have ne : E.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at he
    exact hd.asymm he
  obtain ⟨j,hj,k,hk,h⟩ := d.hit ne (singleton_nonempty i)
    (he.trans_le (subset_mass hp subset_union_left))
  exact ⟨j,hj,(mem_singleton.mp hk) ▸ h⟩

omit [Fintype Ω] in
private theorem free_both (d : Dense p D H) (hp : ∀ i, 0 < p i)
    (hd : 0 < D) (he : D < ∑ i ∈ E, p i) (i j : Ω) (h : H i j ∨ i ∈ E ∨ j ∈ E) :
    ∃ a c, H a c ∧ Exchange E a i ∧ Exchange E c j := by
  rcases h with h|h|h
  · exact ⟨i,j,h,Or.inl rfl,Or.inl rfl⟩
  · obtain ⟨k,hk,hh⟩ := hit_large d hp hd he j
    exact ⟨k,j,hh,Or.inr ⟨hk,h⟩,Or.inl rfl⟩
  obtain ⟨k,hk,hh⟩ := hit_large d hp hd he i
  exact ⟨i,k,d.symm hh,Or.inl rfl,Or.inr ⟨hk,h⟩⟩

private theorem touches (hp : ∀ i, 0 < p i) (sum : ∑ i, p i = 2*D+b)
    (he : D < ∑ i ∈ E, p i) (big : D+b < ∑ i ∈ A, p i) :
    ∃ i ∈ A, i ∈ E := by
  by_contra! hn
  have hd : Disjoint A E := disjoint_left.mpr hn
  have ht := subset_mass hp (subset_univ (A ∪ E))
  rw [sum_union hd,sum] at ht
  linarith

theorem Free.step (h : Free p D G) (hp : ∀ i, 0 < p i)
    (hb : 0 < b) (hle : b ≤ D) (sum : ∑ i, p i = 2*D+b)
    (size : (∑ a ∈ E, p a) = 0 ∨
      (b ≤ ∑ a ∈ E, p a) ∧ (∑ a ∈ E, p a) ≤ 2*D)
    (skip : (∑ i ∈ E, p i) ≤ D ∨ D+b ≤ ∑ i ∈ E, p i)
    (move : Move p D b E G G') : Free p D G' := by
  obtain ⟨H,d,g⟩ := h
  let P (i' j' : Ω) := ∃ i j, H i j ∧ Exchange E i i' ∧ Exchange E j j' ∧
    (i ∉ E ∨ j ∉ E ∨ D < ∑ a ∈ E, p a) ∧ (i ∈ E ∨ j ∈ E ∨ (∑ a ∈ E, p a) ≤ D)
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · rintro i' j' ⟨i,j,hij,hi,hj,x,y⟩
    exact ⟨j,i,d.symm hij,hj,hi,by tauto,by tauto⟩
  · intro A B ha hb' hu
    obtain ⟨i,hi,j,hj,hij⟩ := d.hit ha hb' hu
    rcases skip with low|high
    · by_cases h : i ∉ E ∨ j ∉ E
      · exact ⟨i,hi,j,hj,i,j,hij,Or.inl rfl,Or.inl rfl,by tauto,by tauto⟩
      push Not at h
      have ne : ((A ∪ B) \ E).Nonempty := by
        by_contra hn
        have sub : A ∪ B ⊆ E := fun k hk => Classical.byContradiction
          (fun hx => hn ⟨k,mem_sdiff.mpr ⟨hk,hx⟩⟩)
        exact hu.not_ge ((subset_mass hp sub).trans low)
      have sub : A ∪ B ⊆ ((A ∪ B) \ E) ∪ E := by
        intro a ha
        simp only [mem_union,mem_sdiff] at ha ⊢
        tauto
      obtain ⟨a,ha,c,hc,hac⟩ := d.hit ne ⟨i,h.1⟩ (hu.trans_le (subset_mass hp sub))
      obtain ⟨hab,he⟩ := mem_sdiff.mp ha
      rcases mem_union.mp hab with hm|hm
      · exact ⟨a,hm,j,hj,a,c,hac,Or.inl rfl,Or.inr ⟨hc,h.2⟩,by tauto,by tauto⟩
      exact ⟨i,hi,a,hm,c,a,d.symm hac,Or.inr ⟨hc,h.1⟩,Or.inl rfl,by tauto,by tauto⟩
    have hx : D < ∑ i ∈ E, p i := by linarith
    have hv : ∃ i ∈ A ∪ B, i ∈ E := by
      by_contra! hn
      have hd : Disjoint (A ∪ B) E := disjoint_left.mpr hn
      have ht := subset_mass hp (subset_univ (A ∪ B ∪ E))
      rw [sum_union hd,sum] at ht
      linarith
    obtain ⟨k,hk,he⟩ := hv
    rcases mem_union.mp hk with h|h
    · obtain ⟨a,ha,haj⟩ := hit_large d hp (hb.trans_le hle) hx j
      exact ⟨k,h,j,hj,a,j,haj,Or.inr ⟨ha,he⟩,Or.inl rfl,by tauto,by tauto⟩
    obtain ⟨a,ha,hai⟩ := hit_large d hp (hb.trans_le hle) hx i
    exact ⟨i,hi,k,h,i,a,d.symm hai,Or.inl rfl,Or.inr ⟨ha,he⟩,by tauto,by tauto⟩
  rintro i' j' k ⟨i,j,hij,hi,hj,x,y⟩
  refine move i j k i' j' k (g _ _ _ hij) ?_ hi hj (Or.inl rfl)
  have pos (a) (ha : a ∈ E) : 0 < ∑ a ∈ E, p a :=
    (hp a).trans_le (single_le_sum (f := p) (fun i _ => (hp i).le) ha)
  have hi' := pos i
  have hj' := pos j
  have hk' := pos k
  simp only [load,abs_le]
  split_ifs <;> grind

omit [Fintype Ω] in
private theorem middle_load (hb : 0 < b) (hle : b ≤ D)
    (he : D < ∑ i ∈ E, p i) (he' : (∑ i ∈ E, p i) < D+b) {i j k}
    (x : i ∈ E ∨ j ∈ E ∨ k ∈ E) (y : i ∉ E ∨ j ∉ E ∨ k ∉ E) :
    |load D b E i j k - ∑ a ∈ E, p a| ≤ D := by
  simp only [load,abs_le]
  split_ifs <;> grind

theorem Free.middle (h : Free p D G) (hp : ∀ i, 0 < p i)
    (hb : 0 < b) (hle : b ≤ D) (sum : ∑ i, p i = 2*D+b)
    (he : D < ∑ i ∈ E, p i) (he' : (∑ i ∈ E, p i) < D+b)
    (move : Move p D b E G G') : Ready p D b G' := by
  obtain ⟨H,d,g⟩ := h
  have hl : Dense p b (fun _ _ => True) := by
    refine ⟨fun _ => trivial,?_⟩
    rintro A B ⟨i,hi⟩ ⟨j,hj⟩ _
    exact ⟨i,hi,j,hj,trivial⟩
  refine ⟨_,_,relaxed d E,hl,fun _ => trivial,?_⟩
  rintro A B C ⟨i,hi,j,hj,hh⟩ ⟨_,_,k,hk,_⟩ _ big
  have finish (a) (ha : a ∈ A) (c) (hc : c ∈ B) (l) (hl' : l ∈ C)
      (h : H a c ∨ a ∈ E ∨ c ∈ E)
      (x : a ∈ E ∨ c ∈ E ∨ l ∈ E) (y : a ∉ E ∨ c ∉ E ∨ l ∉ E) :
      Meets G' A B C := by
    obtain ⟨u,v,huv,hu,hv⟩ := free_both d hp (hb.trans_le hle) he a c h
    refine ⟨a,ha,c,hc,l,hl',move u v l a c l (g _ _ _ huv)
      (middle_load hb hle he he' ?_ ?_) hu hv (Or.inl rfl)⟩ <;> unfold Exchange at * <;> grind
  by_cases x : i ∈ E ∨ j ∈ E ∨ k ∈ E
  · by_cases y : i ∉ E ∨ j ∉ E ∨ k ∉ E
    · exact finish i hi j hj k hk hh x y
    have hn : ¬ A ∪ B ∪ C ⊆ E := fun heq => big.asymm ((subset_mass hp heq).trans_lt he')
    obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
    simp only [mem_union] at ha
    rcases ha with (ha|ha)|ha
    · exact finish a ha j hj k hk (by tauto) (by tauto) (by tauto)
    · exact finish i hi a ha k hk (by tauto) (by tauto) (by tauto)
    exact finish i hi j hj a ha hh (by tauto) (by tauto)
  obtain ⟨a,ha,ha'⟩ := touches hp sum he big
  simp only [mem_union] at ha
  rcases ha with (ha|ha)|ha
  · exact finish a ha j hj k hk (by tauto) (by tauto) (by tauto)
  · exact finish i hi a ha k hk (by tauto) (by tauto) (by tauto)
  exact finish i hi j hj a ha hh (by tauto) (by tauto)



variable {F : Finset Ω} {G'' : Ω → Ω → Ω → Prop}

private theorem complement_small (hp : ∀ i, 0 < p i) (sum : ∑ i, p i = 2*D+b)
    (he : D < ∑ i ∈ E, p i) (hf : D < ∑ i ∈ F, p i)
    (h : Disjoint E F) (ha : b ≤ ∑ i ∈ A, p i) : ∃ i ∈ A, i ∈ E ∨ i ∈ F := by
  by_contra! hn
  have hd : Disjoint A (E ∪ F) :=
    disjoint_left.mpr fun i hi h' => (mem_union.mp h').elim (hn _ hi).1 (hn _ hi).2
  have ht := subset_mass hp (subset_univ (A ∪ (E ∪ F)))
  rw [sum_union hd,sum_union h,sum] at ht
  linarith

def Touch (A E : Finset Ω) : Prop := ∃ i ∈ A, i ∈ E

omit [Fintype Ω] [DecidableEq Ω] in
private theorem hall (ea : Touch A E ∨ Touch B E ∨ Touch C E)
    (fa : Touch A F ∨ Touch B F ∨ Touch C F)
    (ab : Touch A E ∨ Touch A F ∨ Touch B E ∨ Touch B F)
    (ac : Touch A E ∨ Touch A F ∨ Touch C E ∨ Touch C F)
    (bc : Touch B E ∨ Touch B F ∨ Touch C E ∨ Touch C F) :
    (Touch A E ∧ Touch B F) ∨ (Touch A E ∧ Touch C F) ∨
    (Touch B E ∧ Touch A F) ∨ (Touch B E ∧ Touch C F) ∨
    (Touch C E ∧ Touch A F) ∨ (Touch C E ∧ Touch B F) := by
  grind

omit [Fintype Ω] in
private theorem meet_both
    (hh : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C,
      (i ∈ E ∨ j ∈ E ∨ k ∈ E) → (i ∈ F ∨ j ∈ F ∨ k ∈ F) → G i j k)
    (ea : ∃ i ∈ A ∪ B ∪ C, i ∈ E)
    (fa : ∃ i ∈ A ∪ B ∪ C, i ∈ F)
    (ab : Hit (fun i j => i ∈ E ∨ i ∈ F ∨ j ∈ E ∨ j ∈ F) A B)
    (ac : Hit (fun i j => i ∈ E ∨ i ∈ F ∨ j ∈ E ∨ j ∈ F) A C)
    (bc : Hit (fun i j => i ∈ E ∨ i ∈ F ∨ j ∈ E ∨ j ∈ F) B C) :
    Meets G A B C := by
  have one {T} (h : ∃ i ∈ A ∪ B ∪ C, i ∈ T) : Touch A T ∨ Touch B T ∨ Touch C T := by
    obtain ⟨i,hi,ht⟩ := h
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl ⟨i,h,ht⟩
      exact Or.inr (Or.inl ⟨i,h,ht⟩)
    exact Or.inr (Or.inr ⟨i,h,ht⟩)
  have two {X Y} (h : Hit (fun i j => i ∈ E ∨ i ∈ F ∨ j ∈ E ∨ j ∈ F) X Y) :
      Touch X E ∨ Touch X F ∨ Touch Y E ∨ Touch Y F := by
    obtain ⟨i,hi,j,hj,h|h|h|h⟩ := h
    · exact Or.inl ⟨i,hi,h⟩
    · exact Or.inr (Or.inl ⟨i,hi,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,hj,h⟩))
    exact Or.inr (Or.inr (Or.inr ⟨j,hj,h⟩))
  have hit := hall (one ea) (one fa) (two ab) (two ac) (two bc)
  obtain ⟨a,ha,b,hb,_⟩ := ab
  obtain ⟨_,_,c,hc,_⟩ := ac
  rcases hit with
    ⟨⟨i,hi,he⟩,j,hj,hf⟩|⟨⟨i,hi,he⟩,k,hk,hf⟩|⟨⟨j,hj,he⟩,i,hi,hf⟩|
    ⟨⟨j,hj,he⟩,k,hk,hf⟩|⟨⟨k,hk,he⟩,i,hi,hf⟩|⟨⟨k,hk,he⟩,j,hj,hf⟩
  · exact ⟨i,hi,j,hj,c,hc,hh i hi j hj c hc (by tauto) (by tauto)⟩
  · exact ⟨i,hi,b,hb,k,hk,hh i hi b hb k hk (by tauto) (by tauto)⟩
  · exact ⟨i,hi,j,hj,c,hc,hh i hi j hj c hc (by tauto) (by tauto)⟩
  · exact ⟨a,ha,j,hj,k,hk,hh a ha j hj k hk (by tauto) (by tauto)⟩
  · exact ⟨i,hi,b,hb,k,hk,hh i hi b hb k hk (by tauto) (by tauto)⟩
  exact ⟨a,ha,j,hj,k,hk,hh a ha j hj k hk (by tauto) (by tauto)⟩

theorem Free.pair (h : Free p D G) (hp : ∀ i, 0 < p i)
    (hb : 0 < b) (hle : b ≤ D) (sum : ∑ i, p i = 2*D+b)
    (he : D < ∑ i ∈ E, p i) (he' : (∑ i ∈ E, p i) < D+b)
    (hf : D < ∑ i ∈ F, p i) (hf' : (∑ i ∈ F, p i) < D+b)
    (dis : Disjoint E F)
    (move : Move p D b E G G') (next : Move p D b F G' G'') : Ready p D b G'' := by
  obtain ⟨H,d,g⟩ := h
  let P (i j : Ω) := i ∈ E ∨ i ∈ F ∨ j ∈ E ∨ j ∈ F
  have dense (t : ℝ) (ht : b ≤ t) : Dense p t P := by
    refine ⟨fun {i j} h => by unfold P at *; tauto,?_⟩
    rintro A B ⟨i,hi⟩ ⟨j,hj⟩ hu
    obtain ⟨k,hk,ht'⟩ := complement_small hp sum he hf dis (ht.trans hu.le)
    rcases mem_union.mp hk with ha|ha
    · exact ⟨k,ha,j,hj,by unfold P; tauto⟩
    exact ⟨i,hi,k,ha,by unfold P; tauto⟩
  refine ⟨P,P,dense D hle,dense b le_rfl,fun hh => hh,?_⟩
  intro A B C ab ac bc big
  refine meet_both ?_ (touches hp sum he big) (touches hp sum hf big) ab ac bc
  intro i _ j _ k _ x y
  have Pij : P i j := by
    have : k ∈ E → k ∉ F := fun h => disjoint_left.mp dis h
    unfold P
    tauto
  have finish (a c u v : Ω) (hac : H a c) (ha : Exchange E a u) (hc : Exchange E c v)
      (hu : Exchange F u i) (hv : Exchange F v j) : G'' i j k := by
    have dj (z) : z ∈ E → z ∉ F := fun h => disjoint_left.mp dis h
    refine next u v k i j k (move a c k u v k (g _ _ _ hac) (middle_load hb hle he he' ?_ ?_)
      ha hc (Or.inl rfl)) (middle_load hb hle hf hf' ?_ ?_) hu hv (Or.inl rfl) <;>
      unfold Exchange at * <;> grind
  rcases Pij with h|h|h|h
  · obtain ⟨a,ha,hh⟩ := hit_large d hp (hb.trans_le hle) he j
    exact finish a j i j hh (Or.inr ⟨ha,h⟩) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · obtain ⟨a,ha,hh⟩ := hit_large d hp (hb.trans_le hle) hf j
    exact finish a j a j hh (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨ha,h⟩) (Or.inl rfl)
  · obtain ⟨a,ha,hh⟩ := hit_large d hp (hb.trans_le hle) he i
    exact finish i a i j (d.symm hh) (Or.inl rfl) (Or.inr ⟨ha,h⟩) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨a,ha,hh⟩ := hit_large d hp (hb.trans_le hle) hf i
  exact finish i a i a (d.symm hh) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨ha,h⟩)

end Msverify.K3.Forward
