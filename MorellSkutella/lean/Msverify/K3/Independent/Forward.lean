import Msverify.K3.Independent.ForwardTypes

/-! A forward selection invariant for two heavy tokens and one light token. -/

namespace Msverify.K3.Forward

open Finset

variable {Ω : Type*} [DecidableEq Ω] {p : Ω → ℝ} {D b t : ℝ}
  {G G' : Ω → Ω → Ω → Prop} {E A B C : Finset Ω}
  {H L P Q R : Ω → Ω → Prop}

def Hit (P : Ω → Ω → Prop) (A B : Finset Ω) : Prop :=
  ∃ i ∈ A, ∃ j ∈ B, P i j

structure Dense (p : Ω → ℝ) (t : ℝ) (P : Ω → Ω → Prop) : Prop where
  symm : ∀ {i j}, P i j → P j i
  hit : ∀ {A B : Finset Ω}, A.Nonempty → B.Nonempty → t < ∑ i ∈ A ∪ B, p i → Hit P A B

def Meets (G : Ω → Ω → Ω → Prop) (A B C : Finset Ω) : Prop :=
  ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k

structure Good (p : Ω → ℝ) (D b : ℝ) (G : Ω → Ω → Ω → Prop)
    (H L : Ω → Ω → Prop) : Prop where
  hh : Dense p D H
  hl : Dense p b L
  sub : ∀ {i j}, H i j → L i j
  triple : ∀ {A B C : Finset Ω}, Hit H A B → Hit L A C → Hit L B C →
    D+b < ∑ i ∈ A ∪ B ∪ C, p i → Meets G A B C

def Ready (p : Ω → ℝ) (D b : ℝ) (G : Ω → Ω → Ω → Prop) : Prop :=
  ∃ H L, Good p D b G H L

theorem initial (p : Ω → ℝ) (D b : ℝ) (free : ∀ i j k, G i j k) : Ready p D b G := by
  have trivialPair (t : ℝ) : Dense p t (fun _ _ => True) := by
    refine ⟨fun _ => trivial, ?_⟩
    rintro A B ⟨i,hi⟩ ⟨j,hj⟩ _
    exact ⟨i,hi,j,hj,trivial⟩
  refine ⟨_,_,trivialPair D,trivialPair b,fun _ => trivial,?_⟩
  rintro A B C ⟨i,hi,j,hj,_⟩ ⟨_,_,k,hk,_⟩ _ _
  exact ⟨i,hi,j,hj,k,hk,free i j k⟩

theorem Ready.choose (h : Ready p D b G) (A B C : Finset Ω)
    (a : A.Nonempty) (b' : B.Nonempty) (c : C.Nonempty)
    (ab : D < ∑ i ∈ A ∪ B, p i) (ac : b < ∑ i ∈ A ∪ C, p i)
    (bc : b < ∑ i ∈ B ∪ C, p i) (abc : D+b < ∑ i ∈ A ∪ B ∪ C, p i) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k := by
  obtain ⟨_,_,s⟩ := h
  exact s.triple (s.hh.hit a b' ab) (s.hl.hit a c ac) (s.hl.hit b' c bc) abc

/-! Basic set and pair facts. -/

omit [DecidableEq Ω] in
private theorem mass_mono (hp : ∀ i, 0 < p i) (h : A ⊆ B) :
    (∑ i ∈ A, p i) ≤ ∑ i ∈ B, p i :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hp i).le)

private theorem split_mass (hp : ∀ i, 0 < p i) (h : A ⊆ B ∪ C) :
    (∑ i ∈ A, p i) ≤ (∑ i ∈ B, p i) + ∑ i ∈ C, p i := by
  have hpos : 0 ≤ ∑ i ∈ B ∩ C, p i := sum_nonneg (fun i _ => (hp i).le)
  linarith only [mass_mono hp h, hpos, (show (∑ x ∈ B ∪ C, p x) + (∑ x ∈ B ∩ C, p x) = (∑ x ∈ B, p x) + ∑ x ∈ C, p x from sum_union_inter)]

omit [DecidableEq Ω] in
private theorem Hit.mono (h : Hit P A B) {U V} (ha : A ⊆ U) (hb : B ⊆ V)
    (hs : ∀ {i j}, P i j → Q i j) : Hit Q U V := by
  obtain ⟨i,hi,j,hj,hij⟩ := h
  exact ⟨i,ha hi,j,hb hj,hs hij⟩

private theorem Dense.flip (d : Dense p t P) (h : Hit P A B) : Hit P B A := by
  obtain ⟨i,hi,j,hj,hij⟩ := h
  exact ⟨j,hj,i,hi,d.symm hij⟩

omit [DecidableEq Ω] in
private theorem Hit.left (h : Hit P A B) : A.Nonempty := by
  obtain ⟨i,hi,_⟩ := h
  exact ⟨i,hi⟩

omit [DecidableEq Ω] in
private theorem Hit.right (h : Hit P A B) : B.Nonempty := by
  obtain ⟨_,_,j,hj,_⟩ := h
  exact ⟨j,hj⟩

private theorem Dense.miss (d : Dense p t P) (a : A.Nonempty) (b' : B.Nonempty)
    (h : ¬ Hit P A B) : (∑ i ∈ A ∪ B, p i) ≤ t :=
  le_of_not_gt (fun h' => h (d.hit a b' h'))

/-- Saturate a request by a full event whenever one element can be used. -/
def expand (E A : Finset Ω) : Finset Ω := A ∪ E.filter (fun _ => ∃ i ∈ A, i ∈ E)

private theorem expand_ge (E A : Finset Ω) : A ⊆ expand E A := subset_union_left

private theorem expand_mem {i i'} (h : Exchange E i i') (ha : i' ∈ A) : i ∈ expand E A := by
  rcases h with rfl|⟨he,he'⟩
  · exact expand_ge _ _ ha
  exact mem_union_right _ (mem_filter.mpr ⟨he,_,ha,he'⟩)

private theorem expand_out {i} (hi : i ∈ expand E A) : ∃ j ∈ A, Exchange E i j := by
  rcases mem_union.mp hi with ha|ha
  · exact ⟨i,ha,Or.inl rfl⟩
  obtain ⟨he,j,hj,hj'⟩ := mem_filter.mp ha
  exact ⟨j,hj,Or.inr ⟨he,hj'⟩⟩

private theorem expand_closed (E A : Finset Ω) :
    E ⊆ expand E A ∨ expand E A \ E = expand E A := by
  by_cases hx : ∃ i ∈ A, i ∈ E
  · exact Or.inl (fun i hi => mem_union_right _ (mem_filter.mpr ⟨hi,hx⟩))
  right
  ext i
  simp only [mem_sdiff, expand,mem_union,mem_filter]
  grind


/-! Filtering and then exchanging the two auxiliary relations. -/

private def keep (p : Ω → ℝ) (D b : ℝ) (E : Finset Ω) (t : ℝ) (P : Ω → Ω → Prop)
    (i' j' : Ω) : Prop :=
  ∃ i j, P i j ∧ Exchange E i i' ∧ Exchange E j j' ∧
    (i ∉ E ∨ j ∉ E ∨ t < ∑ a ∈ E, p a) ∧
    (i ∈ E ∨ j ∈ E ∨ (∑ a ∈ E, p a) + t < 2*D+b)

private theorem keep_sub (s : Good p D b G H L) (hle : b ≤ D) {i j}
    (h : keep p D b E D H i j) : keep p D b E b L i j := by
  obtain ⟨k,l,hkl,hk,hl,hx,hy⟩ := h
  refine ⟨k,l,s.sub hkl,hk,hl,?_,?_⟩
  · exact hx.imp_right (fun hz => hz.imp_right (fun hn => lt_of_le_of_lt hle hn))
  exact hy.imp_right (fun hz => hz.imp_right (fun hn => lt_of_le_of_lt (add_le_add_right hle _) hn))

private theorem hit_keep
    (h : Hit (keep p D b E t P) A B) :
    Hit P (expand E A) (expand E B) ∧
    ((∑ a ∈ E, p a) ≤ t →
      Hit P (expand E A \ E) (expand E B) ∨ Hit P (expand E A) (expand E B \ E)) ∧
    (2*D+b ≤ (∑ a ∈ E, p a) + t → E ⊆ expand E A ∨ E ⊆ expand E B) := by
  obtain ⟨i',hi',j',hj',i,j,hij,hi,hj,hx,hy⟩ := h
  have ha := expand_mem hi hi'
  have hb := expand_mem hj hj'
  refine ⟨⟨i,ha,j,hb,hij⟩,?_,?_⟩
  · intro hlt
    rcases hx with h | h | h
    · exact Or.inl ⟨i,mem_sdiff.mpr ⟨ha,h⟩,j,hb,hij⟩
    · exact Or.inr ⟨i,ha,j,mem_sdiff.mpr ⟨hb,h⟩,hij⟩
    exact (not_lt_of_ge hlt h).elim
  intro hge
  rcases hy with h | h | h
  · left
    intro k hk
    exact expand_mem (Or.inr ⟨hk,by rcases hi with rfl|h'; exact h; exact h'.2⟩) hi'
  · right
    intro k hk
    exact expand_mem (Or.inr ⟨hk,by rcases hj with rfl|h'; exact h; exact h'.2⟩) hj'
  exact (not_lt_of_ge hge h).elim

private theorem Dense.kept_hit (d : Dense p t P) (hp : ∀ i, 0 < p i)
    (x : t < ∑ i ∈ E, p i) (b' : B.Nonempty)
    (ha : E ⊆ expand E A) (he : E.Nonempty) :
    Hit (keep p D b E t P) A B := by
  obtain ⟨i,hi,j,hj,hij⟩ := d.hit he b' (x.trans_le (mass_mono hp subset_union_left))
  obtain ⟨i',hi',hs⟩ := expand_out (ha hi)
  exact ⟨i',hi',j,hj,i,j,hij,hs,Or.inl rfl,Or.inr (Or.inr x),Or.inl hi⟩
    -- A positive event used for the first position supplies its requested endpoint.

private theorem cut_pair (hp : ∀ i, 0 < p i) (d : Dense p t P)
    (h : Hit P A B) (hbig : t < ∑ i ∈ A ∪ B, p i)
    (ha : E ⊆ A ∨ A \ E = A) (hb : E ⊆ B ∨ B \ E = B)
    (hn : (∑ i ∈ E, p i) ≤ t) :
    Hit P (A \ E) B ∨ Hit P A (B \ E) := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij⟩ := h
  have hie : i ∈ E := by
    by_contra hh
    exact hc.1 ⟨i,mem_sdiff.mpr ⟨hi,hh⟩,j,hj,hij⟩
  have hje : j ∈ E := by
    by_contra hh
    exact hc.2 ⟨i,hi,j,mem_sdiff.mpr ⟨hj,hh⟩,hij⟩
  -- If both requests meet the event, we can use all of it after exchange.
  have hn' : ((A ∪ B) \ E).Nonempty := by
    by_contra h0
    have sub : A ∪ B ⊆ E := by
      intro k hk
      by_contra h'
      exact h0 ⟨k,mem_sdiff.mpr ⟨hk,h'⟩⟩
    exact (not_lt_of_ge (mass_mono hp sub) (lt_of_le_of_lt hn hbig)).elim
  have ha' : E ⊆ A := ha.resolve_right (fun he => by have := he.symm ▸ hi ; grind)
  have hb' : E ⊆ B := hb.resolve_right (fun he => by have := he.symm ▸ hj ; grind)
  have hsub : A ∪ B ⊆ ((A ∪ B) \ E) ∪ E := by
    intro k hk
    simp only [mem_union,mem_sdiff] at *
    grind
  obtain ⟨k,hk,l,hl,hkl⟩ := d.hit hn' ⟨i,hie⟩ (hbig.trans_le (mass_mono hp hsub))
  rcases mem_sdiff.mp hk with ⟨hk',hk''⟩
  rcases mem_union.mp hk' with h'|h'
  · exact hc.1 ⟨k,mem_sdiff.mpr ⟨h',hk''⟩,l,hb' hl,hkl⟩
  exact hc.2 ⟨l,ha' hl,k,mem_sdiff.mpr ⟨h',hk''⟩,d.symm hkl⟩


variable [Fintype Ω]

private theorem Dense.keep_dense (d : Dense p t P) (hp : ∀ i, 0 < p i) (hb : 0 < b)
    (ht : t ≤ D) (sum : ∑ i, p i = 2*D+b) (E : Finset Ω) :
    Dense p t (keep p D b E t P) := by
  constructor
  · rintro i j ⟨k,l,hkl,hk,hl,hx,hy⟩
    exact ⟨l,k,d.symm hkl,hl,hk,by tauto,by tauto⟩
  intro A B ha hb' hab
  have big : t < ∑ i ∈ expand E A ∪ expand E B, p i :=
    hab.trans_le (mass_mono hp (union_subset_union (expand_ge _ _) (expand_ge _ _)))
  have ea := ha.mono (expand_ge E A)
  have eb := hb'.mono (expand_ge E B)
  by_cases hhigh : 2*D+b ≤ (∑ i ∈ E, p i) + t
  · have lt : t < ∑ i ∈ E, p i := by linarith
    have he : E.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hhigh
      have hu : 0 ≤ ∑ i, p i := sum_nonneg (fun i _ => (hp i).le)
      linarith
    rcases expand_closed E A with ha'|ha'
    · exact d.kept_hit hp lt hb' ha' he
    rcases expand_closed E B with hb''|hb''
    · obtain ⟨i,hi,j,hj,hij⟩ := d.hit ea he (lt.trans_le (mass_mono hp subset_union_right))
      obtain ⟨i',hi',ei⟩ := expand_out hi
      obtain ⟨j',hj',ej⟩ := expand_out (hb'' hj)
      exact ⟨i',hi',j',hj',i,j,hij,ei,ej,Or.inr (Or.inr lt),Or.inr (Or.inl hj)⟩
    have hd : Disjoint (expand E A ∪ expand E B) E := by
      apply disjoint_left.mpr
      intro i hi he'
      rcases mem_union.mp hi with hi|hi
      · have hm : i ∈ expand E A \ E := by rwa [ha']
        exact (mem_sdiff.mp hm).2 he'
      have hm : i ∈ expand E B \ E := by rwa [hb'']
      exact (mem_sdiff.mp hm).2 he'
    have hle := mass_mono hp (subset_univ ((expand E A ∪ expand E B) ∪ E))
    rw [sum_union hd,sum] at hle
    linarith
  have aux {i j} (hi : i ∈ expand E A) (hj : j ∈ expand E B)
      (hij : P i j) (ok : i ∉ E ∨ j ∉ E ∨ t < ∑ a ∈ E, p a) :
      Hit (keep p D b E t P) A B := by
    obtain ⟨i',hi',ei⟩ := expand_out hi
    obtain ⟨j',hj',ej⟩ := expand_out hj
    exact ⟨i',hi',j',hj',i,j,hij,ei,ej,ok,Or.inr (Or.inr (not_le.mp hhigh))⟩
  have h := d.hit ea eb big
  rcases le_or_gt (∑ i ∈ E, p i) t with hh|hh
  · rcases cut_pair hp d h big (expand_closed E A) (expand_closed E B) hh with
      ⟨i,hi,j,hj,hij⟩|⟨i,hi,j,hj,hij⟩
    · exact aux (mem_sdiff.mp hi).1 hj hij (Or.inl (mem_sdiff.mp hi).2)
    exact aux hi (mem_sdiff.mp hj).1 hij (Or.inr (Or.inl (mem_sdiff.mp hj).2))
  obtain ⟨i,hi,j,hj,hij⟩ := h
  exact aux hi hj hij (Or.inr (Or.inr hh))

omit [Fintype Ω] in
private theorem Dense.outside (hp : ∀ i, 0 < p i) (d : Dense p D H)
    (big : D+b < ∑ i ∈ A ∪ B ∪ C, p i) (small : (∑ i ∈ E, p i) < b)
    (hb : (B \ E).Nonempty) (hc : (C \ E).Nonempty)
    (miss : ¬ Hit H (A \ E) (B \ E)) : Hit H (B \ E) (C \ E) := by
  have hle : A ∪ B ∪ C ⊆ ((B \ E) ∪ ((A \ E) ∪ (C \ E))) ∪ E := by
    intro i hi
    simp only [mem_union,mem_sdiff] at *
    tauto
  have aux := split_mass hp hle
  obtain ⟨i,hi,j,hj,hij⟩ := d.hit hb (hc.mono subset_union_right) (by linarith)
  rcases mem_union.mp hj with hj|hj
  · exact (miss ⟨j,hj,i,hi,d.symm hij⟩).elim
  exact ⟨i,hi,j,hj,hij⟩

/- If the first request cannot be moved off the event while keeping a
link to the second, preserve it and move both other requests off. -/
omit [Fintype Ω] in
private theorem must_keep {u v : ℝ} (hp : ∀ i, 0 < p i)
    (d : Dense p D H) (dp : Dense p u P) (dq : Dense p v Q)
    (sp : ∀ {i j}, H i j → P i j) (sr : ∀ {i j}, H i j → R i j)
    (hu : u ≤ D) (huv : u+v ≤ D+b) (ca : E ⊆ A ∨ A \ E = A)
    (big : D+b < ∑ i ∈ A ∪ B ∪ C, p i) (small : (∑ i ∈ E, p i) < b)
    (ab : Hit P (A \ E) B ∨ Hit P A (B \ E))
    (ac : Hit Q (A \ E) C ∨ Hit Q A (C \ E))
    (miss : ¬ Hit P (A \ E) B) :
    Hit P A (B \ E) ∧ Hit Q A (C \ E) ∧ Hit R (B \ E) (C \ E) := by
  have ab' := ab.resolve_left miss
  have ca' : E ⊆ A := ca.resolve_right (fun he => miss (by rw [he]; exact ab'.mono Subset.rfl sdiff_subset (fun h => h)))
  have ac' : Hit Q A (C \ E) := by
    by_contra hn
    have ac₀ := ac.resolve_right hn
    have hb := ab'.right.mono sdiff_subset
    have bound := dp.miss ac₀.left hb miss
    by_cases hc : (C \ E).Nonempty
    · have bound' := dq.miss ab'.left hc hn
      have hle : A ∪ B ∪ C ⊆ ((A \ E) ∪ B) ∪ (A ∪ (C \ E)) := by
        intro i hi
        simp only [mem_union,mem_sdiff] at *
        have hh : i ∈ E → i ∈ A := fun h => ca' h
        tauto
      linarith only [big,huv,bound,bound',split_mass hp hle]
    have hle : A ∪ B ∪ C ⊆ ((A \ E) ∪ B) ∪ E := by
      intro i hi
      have hf : i ∈ C → i ∈ E := by
        intro him
        by_contra h
        exact hc ⟨i,mem_sdiff.mpr ⟨him,h⟩⟩
      simp only [mem_union,mem_sdiff] at *
      tauto
    linarith only [big,hu,bound,small,split_mass hp hle]
  have none : ¬ Hit H (A \ E) (B \ E) :=
    fun h => miss (h.mono Subset.rfl sdiff_subset sp)
  exact ⟨ab',ac',(d.outside hp big small ab'.right ac'.right none).mono Subset.rfl Subset.rfl sr⟩


omit [Fintype Ω] in
private theorem keeps {A B E : Finset Ω}
    (ca : E ⊆ A ∨ A \ E = A) (hab : Hit P A B) (miss : ¬ Hit P (A \ E) B) :
    E ⊆ A := ca.resolve_right (fun he => miss (by rwa [he]))

private def Single (E : Finset Ω) (i j k : Ω) : Prop :=
  (i ∉ E ∧ j ∉ E) ∨ (i ∉ E ∧ k ∉ E) ∨ (j ∉ E ∧ k ∉ E)

omit [Fintype Ω] in
private theorem union_keep (ha : E ⊆ A) (B C : Finset Ω) :
    A ∪ (B \ E) ∪ (C \ E) = A ∪ B ∪ C := by
  ext i
  have : i ∈ E → i ∈ A := fun h => ha h
  simp only [mem_union, mem_sdiff]
  tauto

set_option maxHeartbeats 800000 in
omit [Fintype Ω] in
private theorem lose_two (hp : ∀ i, 0 < p i) (hle : b ≤ D)
    (s : Good p D b G H L)
    (big : D+b < ∑ i ∈ A ∪ B ∪ C, p i) (small : (∑ i ∈ E, p i) < b)
    (ca : E ⊆ A ∨ A \ E = A) (cb : E ⊆ B ∨ B \ E = B) (cc : E ⊆ C ∨ C \ E = C)
    (ab : Hit H (A \ E) B ∨ Hit H A (B \ E))
    (ac : Hit L (A \ E) C ∨ Hit L A (C \ E))
    (bc : Hit L (B \ E) C ∨ Hit L B (C \ E)) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧ Single E i j k := by
  have first (ha : E ⊆ A) (p₁ : Hit H A (B \ E)) (p₂ : Hit L A (C \ E))
      (p₃ : Hit L (B \ E) (C \ E)) :
      ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧ Single E i j k := by
    have he : A ∪ (B \ E) ∪ (C \ E) = A ∪ B ∪ C := by
      simpa only [union_assoc, union_comm, union_left_comm] using union_keep ha B C
    obtain ⟨i,hi,j,hj,k,hk,h⟩ := s.triple p₁ p₂ p₃ (by rwa [he])
    exact ⟨i,hi,j,sdiff_subset hj,k,sdiff_subset hk,h,
      Or.inr (Or.inr ⟨(mem_sdiff.mp hj).2,(mem_sdiff.mp hk).2⟩)⟩
  have second (hb : E ⊆ B) (p₁ : Hit H (A \ E) B) (p₂ : Hit L (A \ E) (C \ E))
      (p₃ : Hit L B (C \ E)) :
      ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧ Single E i j k := by
    have he : (A \ E) ∪ B ∪ (C \ E) = A ∪ B ∪ C := by
      simpa only [union_assoc, union_comm, union_left_comm] using union_keep hb A C
    obtain ⟨i,hi,j,hj,k,hk,h⟩ := s.triple p₁ p₂ p₃ (by rwa [he])
    exact ⟨i,sdiff_subset hi,j,hj,k,sdiff_subset hk,h,
      Or.inr (Or.inl ⟨(mem_sdiff.mp hi).2,(mem_sdiff.mp hk).2⟩)⟩
  have third (hc : E ⊆ C) (p₁ : Hit H (A \ E) (B \ E)) (p₂ : Hit L (A \ E) C)
      (p₃ : Hit L (B \ E) C) :
      ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧ Single E i j k := by
    have he : (A \ E) ∪ (B \ E) ∪ C = A ∪ B ∪ C := by
      simpa only [union_assoc, union_comm, union_left_comm] using union_keep hc A B
    obtain ⟨i,hi,j,hj,k,hk,h⟩ := s.triple p₁ p₂ p₃ (by rwa [he])
    exact ⟨i,sdiff_subset hi,j,sdiff_subset hj,k,hk,h,
      Or.inl ⟨(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2⟩⟩
  have hba : Hit H (B \ E) A ∨ Hit H B (A \ E) :=
    ab.symm.imp s.hh.flip s.hh.flip
  have hca : Hit L (C \ E) A ∨ Hit L C (A \ E) :=
    ac.symm.imp s.hl.flip s.hl.flip
  have hcb : Hit L (C \ E) B ∨ Hit L C (B \ E) :=
    bc.symm.imp s.hl.flip s.hl.flip
  have perm (U V W : Finset Ω) (eq : U ∪ V ∪ W = A ∪ B ∪ C) :
      D+b < ∑ i ∈ U ∪ V ∪ W, p i := by rwa [eq]
  by_cases ab₁ : Hit H (A \ E) B
  case neg =>
    obtain ⟨h₁,h₂,h₃⟩ := must_keep hp s.hh s.hh s.hl (fun h => h) s.sub
      le_rfl le_rfl ca big small ab ac ab₁
    exact first (keeps ca (h₁.mono Subset.rfl sdiff_subset (fun h => h)) ab₁) h₁ h₂ h₃
  by_cases ac₁ : Hit L (A \ E) C
  case neg =>
    obtain ⟨h₁,h₂,h₃⟩ := must_keep hp s.hh s.hl s.hh s.sub s.sub
      hle (by linarith) ca (perm A C B (by ac_rfl)) small ac ab ac₁
    exact first (keeps ca (h₁.mono Subset.rfl sdiff_subset (fun h => h)) ac₁) h₂ h₁ (s.hl.flip h₃)
  by_cases ba₁ : Hit H (B \ E) A
  case neg =>
    obtain ⟨h₁,h₂,h₃⟩ := must_keep hp s.hh s.hh s.hl (fun h => h) s.sub
      le_rfl le_rfl cb (perm B A C (by ac_rfl)) small hba bc ba₁
    exact second (keeps cb (h₁.mono Subset.rfl sdiff_subset (fun h => h)) ba₁) (s.hh.flip h₁) h₃ h₂
  by_cases bc₁ : Hit L (B \ E) C
  case neg =>
    obtain ⟨h₁,h₂,h₃⟩ := must_keep hp s.hh s.hl s.hh s.sub s.sub
      hle (by linarith) cb (perm B C A (by ac_rfl)) small bc hba bc₁
    exact second (keeps cb (h₁.mono Subset.rfl sdiff_subset (fun h => h)) bc₁)
      (s.hh.flip h₂) (s.hl.flip h₃) h₁
  by_cases ca₁ : Hit L (C \ E) A
  case neg =>
    obtain ⟨h₁,h₂,h₃⟩ := must_keep hp s.hh s.hl s.hl s.sub (fun h => h)
      hle (by linarith) cc (perm C A B (by ac_rfl)) small hca hcb ca₁
    exact third (keeps cc (h₁.mono Subset.rfl sdiff_subset (fun h => h)) ca₁)
      h₃ (s.hl.flip h₁) (s.hl.flip h₂)
  by_cases cb₁ : Hit L (C \ E) B
  case neg =>
    obtain ⟨h₁,h₂,h₃⟩ := must_keep hp s.hh s.hl s.hl s.sub (fun h => h)
      hle (by linarith) cc (perm C B A (by ac_rfl)) small hcb hca cb₁
    exact third (keeps cc (h₁.mono Subset.rfl sdiff_subset (fun h => h)) cb₁)
      (s.hh.flip h₃) (s.hl.flip h₂) (s.hl.flip h₁)
  -- With every one-sided link available, only a missing stripped pair
  -- prevents a chosen request from keeping the event.
  rcases ca with eA|a
  · by_cases h : Hit L (B \ E) (C \ E)
    · exact first eA (s.hh.flip ba₁) (s.hl.flip ca₁) h
    have miss : ¬ Hit H (B \ E) (C \ E) :=
      fun h' => h (h'.mono Subset.rfl Subset.rfl s.sub)
    rcases cb with eB|bb
    · have link := s.hh.outside hp (perm B C A (by ac_rfl)) small ca₁.left ab₁.left miss
      exact second eB ab₁ ((s.hh.flip link).mono Subset.rfl Subset.rfl s.sub) (s.hl.flip cb₁)
    have eC : E ⊆ C := cc.resolve_right (fun eq => h (by rwa [eq]))
    have link := s.hh.outside hp (perm C B A (by ac_rfl)) small ba₁.left ab₁.left
      (fun h' => miss (s.hh.flip h'))
    exact third eC (s.hh.flip link) ac₁ bc₁
  rcases cb with eB|bb
  · exact second eB ab₁ (by rw [a]; exact s.hl.flip ca₁) (s.hl.flip cb₁)
  rcases cc with eC|cc'
  · exact third eC (by rw [bb]; exact ab₁) ac₁ bc₁
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := s.triple (by rwa [a] at ab₁) (by rwa [a] at ac₁)
    (by rwa [bb] at bc₁) big
  exact ⟨i,hi,j,hj,k,hk,h,Or.inl ⟨(mem_sdiff.mp (show i ∈ A \ E by rwa [a])).2,
    (mem_sdiff.mp (show j ∈ B \ E by rwa [bb])).2⟩⟩


omit [Fintype Ω] in
private theorem optional (hp : ∀ i, 0 < p i)
    (s : Good p D b G H L)
    (big : D+b < ∑ i ∈ A ∪ B ∪ C, p i)
    (small : (∑ i ∈ E, p i) ≤ D)
    (ca : E ⊆ A ∨ A \ E = A) (cb : E ⊆ B ∨ B \ E = B)
    (ab : Hit H A B) (ac : Hit L A C) (bc : Hit L B C)
    (one : Hit H (A \ E) B ∨ Hit H A (B \ E)) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧ (i ∉ E ∨ j ∉ E) := by
  have answer (h : (Hit H (A \ E) B ∧ Hit L (A \ E) C) ∨
      (Hit H A (B \ E) ∧ Hit L (B \ E) C)) (ea : E ⊆ A) (eb : E ⊆ B) :
      ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧ (i ∉ E ∨ j ∉ E) := by
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have eq : (A \ E) ∪ B = A ∪ B := by
        ext i
        have hi : i ∈ E → i ∈ B := fun h => eb h
        simp only [mem_union,mem_sdiff]
        tauto
      obtain ⟨i,hi,j,hj,k,hk,g⟩ := s.triple h₁ h₂ bc (by rwa [eq])
      exact ⟨i,sdiff_subset hi,j,hj,k,hk,g,Or.inl (mem_sdiff.mp hi).2⟩
    have eq : A ∪ (B \ E) = A ∪ B := by
      ext i
      have hi : i ∈ E → i ∈ A := fun h => ea h
      simp only [mem_union,mem_sdiff]
      tauto
    obtain ⟨i,hi,j,hj,k,hk,g⟩ := s.triple h₁ ac h₂ (by rwa [eq])
    exact ⟨i,hi,j,sdiff_subset hj,k,hk,g,Or.inr (mem_sdiff.mp hj).2⟩
  rcases ca with ea|a
  case inr =>
    obtain ⟨i,hi,j,hj,k,hk,g⟩ := s.triple ab ac bc big
    exact ⟨i,hi,j,hj,k,hk,g,Or.inl (mem_sdiff.mp (show i ∈ A \ E by rwa [a])).2⟩
  rcases cb with eb|b'
  case inr =>
    obtain ⟨i,hi,j,hj,k,hk,g⟩ := s.triple ab ac bc big
    exact ⟨i,hi,j,hj,k,hk,g,Or.inr (mem_sdiff.mp (show j ∈ B \ E by rwa [b'])).2⟩
  refine answer ?_ ea eb
  have either : Hit L (A \ E) C ∨ Hit L (B \ E) C := by
    have hv : ((A \ E) ∪ (B \ E)).Nonempty :=
      one.elim (fun h => h.left.mono subset_union_left) (fun h => h.right.mono subset_union_right)
    have hu : A ∪ B ∪ C ⊆ ((A \ E) ∪ (B \ E) ∪ C) ∪ E := by
      intro i hi
      simp only [mem_union,mem_sdiff] at hi ⊢
      tauto
    obtain ⟨i,hi,j,hj,h⟩ := s.hl.hit hv ac.right (by linarith only [split_mass hp hu,small,big])
    rcases mem_union.mp hi with h'|h'
    · exact Or.inl ⟨i,h',j,hj,h⟩
    exact Or.inr ⟨i,h',j,hj,h⟩
  rcases either with x|x
  · by_cases y : Hit H (A \ E) B
    · exact Or.inl ⟨y,x⟩
    have h := one.resolve_left y
    have w := s.hh.miss x.left ab.right y
    have hu : A ∪ B ∪ C ⊆ ((A \ E) ∪ B) ∪ C := by
      intro i hi
      have hi' : i ∈ E → i ∈ B := fun h' => eb h'
      simp only [mem_union,mem_sdiff] at hi ⊢
      tauto
    have hc : b < ∑ i ∈ C, p i := by linarith only [split_mass hp hu,w,big]
    exact Or.inr ⟨h,s.hl.hit h.right ac.right (hc.trans_le (mass_mono hp subset_union_right))⟩
  by_cases y : Hit H A (B \ E)
  · exact Or.inr ⟨y,x⟩
  have h := one.resolve_right y
  have w := s.hh.miss ab.left x.left y
  have hu : A ∪ B ∪ C ⊆ (A ∪ (B \ E)) ∪ C := by
    intro i hi
    have hi' : i ∈ E → i ∈ A := fun h' => ea h'
    simp only [mem_union,mem_sdiff] at hi ⊢
    tauto
  have hc : b < ∑ i ∈ C, p i := by linarith only [split_mass hp hu,w,big]
  exact Or.inl ⟨h,s.hl.hit h.left ac.right (hc.trans_le (mass_mono hp subset_union_right))⟩


/-! At high mass, one position in the event can be forced by the
thresholds alone. At mass above twice D, force two positions. -/

omit [Fintype Ω] in
private theorem high_union (hp : ∀ i, 0 < p i) (big : D+b < ∑ i ∈ A ∪ B ∪ C, p i)
    (hu : D+b ≤ ∑ i ∈ E, p i) (ab : E ⊆ A ∨ E ⊆ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (ca : E ⊆ A ∨ A \ E = A) (cb : E ⊆ B ∨ B \ E = B) :
    (E ⊆ A ∧ D+b < ∑ i ∈ E ∪ B ∪ C, p i) ∨
    (E ⊆ B ∧ D+b < ∑ i ∈ A ∪ E ∪ C, p i) := by
  have test {X : Finset Ω} (he : E ⊆ X) (bad : ¬ D+b < ∑ i ∈ X, p i) : X ⊆ E := by
    intro i hi
    by_contra hn
    have hx : insert i E ⊆ X := insert_subset hi he
    have ht := mass_mono hp hx
    rw [sum_insert hn] at ht
    linarith only [hp i,hu,bad,ht]
  rcases ab with h|h
  · by_cases yes : D+b < ∑ i ∈ E ∪ B ∪ C, p i
    · exact Or.inl ⟨h,yes⟩
    have sub := test (subset_union_left.trans subset_union_left) yes
    have hle := mass_mono hp (show A ∪ B ∪ C ⊆ A ∪ E ∪ C from
      union_subset_union (union_subset_union Subset.rfl
        ((subset_union_right.trans subset_union_left).trans sub)) Subset.rfl)
    -- If B merely meets the event we need its saturation.
    have ex : ∃ i ∈ B, i ∈ E := by
      obtain ⟨i,hi⟩ := hb
      exact ⟨i,hi,sub (mem_union_left _ (mem_union_right _ hi))⟩
    exact Or.inr ⟨by grind, big.trans_le hle⟩
  by_cases yes : D+b < ∑ i ∈ A ∪ E ∪ C, p i
  · exact Or.inr ⟨h,yes⟩
  have sub := test (subset_union_right.trans subset_union_left) yes
  have hle := mass_mono hp (show A ∪ B ∪ C ⊆ E ∪ B ∪ C from
    union_subset_union (union_subset_union
      ((subset_union_left.trans subset_union_left).trans sub) Subset.rfl) Subset.rfl)
  have ex : ∃ i ∈ A, i ∈ E := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,hi,sub (mem_union_left _ (mem_union_left _ hi))⟩
  exact Or.inl ⟨by grind, big.trans_le hle⟩

omit [Fintype Ω] in
private theorem high (hp : ∀ i, 0 < p i) (hb : 0 < b) (hle : b ≤ D)
    (s : Good p D b G H L)
    (big : D+b < ∑ i ∈ A ∪ B ∪ C, p i)
    (upper : (∑ i ∈ E, p i) ≤ 2*D+b) (hu : D+b ≤ ∑ i ∈ E, p i)
    (ca : E ⊆ A ∨ A \ E = A) (cb : E ⊆ B ∨ B \ E = B)
    (ab : Hit H A B) (ac : Hit L A C) (bc : Hit L B C)
    (x : E ⊆ A ∨ E ⊆ B)
    (y : 2*D < (∑ i ∈ E, p i) → (E ⊆ A ∨ E ⊆ C) ∧ (E ⊆ B ∨ E ⊆ C)) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧
      |load D b E i j k - ∑ a ∈ E, p a| ≤ D := by
  have he : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hu
    linarith
  have hx : D < ∑ i ∈ E, p i := by linarith
  have hits (U : Finset Ω) (h : U.Nonempty) : Hit H E U :=
    s.hh.hit he h (hx.trans_le (mass_mono hp subset_union_left))
  have hits' (U : Finset Ω) (h : U.Nonempty) : Hit L E U :=
    (hits U h).mono Subset.rfl Subset.rfl s.sub
  have finish {U V W : Finset Ω} (h₁ : U ⊆ A) (h₂ : V ⊆ B) (h₃ : W ⊆ C)
      (h₄ : Hit H U V) (h₅ : Hit L U W) (h₆ : Hit L V W)
      (h₇ : D+b < ∑ i ∈ U ∪ V ∪ W, p i)
      (h₈ : ∀ i ∈ U, ∀ j ∈ V, ∀ k ∈ W, (i ∈ E ∨ j ∈ E) ∧
        ((∑ i ∈ E, p i) ≤ 2*D ∨ (i ∈ E ∧ j ∈ E) ∨ k ∈ E)) :
      ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, G i j k ∧
        |load D b E i j k - ∑ a ∈ E, p a| ≤ D := by
    obtain ⟨i,hi,j,hj,k,hk,hg⟩ := s.triple h₄ h₅ h₆ h₇
    refine ⟨i,h₁ hi,j,h₂ hj,k,h₃ hk,hg,?_⟩
    have h₉ := h₈ i hi j hj k hk
    simp only [load,abs_le]
    split_ifs <;> grind
  rcases le_or_gt (∑ i ∈ E, p i) (2*D) with h|h
  · rcases high_union hp big hu x ab.left ab.right ca cb with ⟨ha,hm⟩|⟨hc,hm⟩
    · exact finish ha Subset.rfl Subset.rfl (hits _ ab.right) (hits' _ ac.right) bc hm
        (fun _ hi _ _ _ _ => ⟨Or.inl hi,Or.inl h⟩)
    exact finish Subset.rfl hc Subset.rfl (s.hh.flip (hits _ ab.left)) ac (hits' _ ac.right) hm
      (fun _ _ _ hj _ _ => ⟨Or.inr hj,Or.inl h⟩)
  have hitall (U V W : Finset Ω) (he' : E ⊆ U ∪ V ∪ W) : D+b < ∑ i ∈ U ∪ V ∪ W, p i :=
    lt_of_lt_of_le (by linarith) (mass_mono hp he')
  have hor : (E ⊆ A ∧ E ⊆ B) ∨ (E ⊆ A ∧ E ⊆ C) ∨ (E ⊆ B ∧ E ⊆ C) := by
    have := y h
    tauto
  rcases hor with ⟨ha,hb'⟩|⟨ha,hc⟩|⟨hb',hc⟩
  · exact finish ha hb' Subset.rfl (hits _ he) (hits' _ ac.right) (hits' _ ac.right)
      (hitall _ _ _ (subset_union_left.trans subset_union_left))
      (fun _ hi _ hj _ _ => ⟨Or.inl hi,Or.inr (Or.inl ⟨hi,hj⟩)⟩)
  · exact finish ha Subset.rfl hc (hits _ ab.right) (hits' _ he) (s.hl.flip (hits' _ ab.right))
      (hitall _ _ _ subset_union_right)
      (fun _ hi _ _ _ hk => ⟨Or.inl hi,Or.inr (Or.inr hk)⟩)
  exact finish Subset.rfl hb' hc (s.hh.flip (hits _ ab.left)) (s.hl.flip (hits' _ ab.left))
    (hits' _ he) (hitall _ _ _ subset_union_right)
    (fun _ _ _ hj _ hk => ⟨Or.inr hj,Or.inr (Or.inr hk)⟩)


/-- Transfer the invariant across one event outside the middle interval. -/
theorem Ready.step (h : Ready p D b G) (hp : ∀ i, 0 < p i)
    (hb : 0 < b) (hle : b ≤ D) (sum : ∑ i, p i = 2*D+b) (E : Finset Ω)
    (skip : (∑ i ∈ E, p i) ≤ D ∨ D+b ≤ ∑ i ∈ E, p i)
    (extend : ∀ i j k i' j' k', G i j k →
      |load D b E i j k - ∑ a ∈ E, p a| ≤ D →
      Exchange E i i' → Exchange E j j' → Exchange E k k' → G' i' j' k') :
    Ready p D b G' := by
  obtain ⟨H,L,s⟩ := h
  refine ⟨_,_,s.hh.keep_dense hp hb le_rfl sum E,s.hl.keep_dense hp hb hle sum E,
    keep_sub s hle,?_⟩
  intro A B C hab hac hbc big
  obtain ⟨ab,ab₀,ab₁⟩ := hit_keep hab
  obtain ⟨ac,ac₀,ac₁⟩ := hit_keep hac
  obtain ⟨bc,bc₀,bc₁⟩ := hit_keep hbc
  have big' : D+b < ∑ i ∈ expand E A ∪ expand E B ∪ expand E C, p i :=
    big.trans_le (mass_mono hp (union_subset_union (union_subset_union
      (expand_ge _ _) (expand_ge _ _)) (expand_ge _ _)))
  have finish (hs : ∃ i ∈ expand E A, ∃ j ∈ expand E B, ∃ k ∈ expand E C,
      G i j k ∧ |load D b E i j k - ∑ a ∈ E, p a| ≤ D) : Meets G' A B C := by
    obtain ⟨i,hi,j,hj,k,hk,hg,hb'⟩ := hs
    obtain ⟨i',hi',ei⟩ := expand_out hi
    obtain ⟨j',hj',ej⟩ := expand_out hj
    obtain ⟨k',hk',ek⟩ := expand_out hk
    exact ⟨i',hi',j',hj',k',hk',extend i j k i' j' k' hg hb' ei ej ek⟩
  apply finish
  rcases skip with small|large
  · have nonneg : 0 ≤ ∑ i ∈ E, p i := sum_nonneg (fun i _ => (hp i).le)
    rcases lt_or_ge (∑ i ∈ E, p i) b with tiny|mid
    · obtain ⟨i,hi,j,hj,k,hk,hg,hs⟩ := lose_two hp hle s big' tiny
        (expand_closed _ _) (expand_closed _ _) (expand_closed _ _)
        (ab₀ small) (ac₀ tiny.le) (bc₀ tiny.le)
      refine ⟨i,hi,j,hj,k,hk,hg,?_⟩
      simp only [Single] at hs
      simp only [load,abs_le]
      split_ifs <;> grind
    obtain ⟨i,hi,j,hj,k,hk,hg,hs⟩ := optional hp s big' small
      (expand_closed _ _) (expand_closed _ _) ab ac bc (ab₀ small)
    refine ⟨i,hi,j,hj,k,hk,hg,?_⟩
    simp only [load,abs_le]
    split_ifs <;> grind
  exact high hp hb hle s big' ((mass_mono hp (subset_univ E)).trans_eq sum)
    large (expand_closed _ _) (expand_closed _ _) ab ac bc (ab₁ (by linarith))
    (fun h => ⟨ac₁ (by linarith),bc₁ (by linarith)⟩)

end Msverify.K3.Forward

