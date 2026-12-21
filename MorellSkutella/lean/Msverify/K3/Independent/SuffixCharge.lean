/- A failed prescribed path needs distinct entering and leaving arcs outside
two open load intervals. The outgoing count uses a credit from each exit
in either interval. -/
import Msverify.K3.Independent.Suffix

namespace Msverify.K3.Independent.Suffix

open Q2.JointFractional Finset
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  (X : K3FractionalFlow tail head I)
  (P : DirectedPath tail head I.source (I.terminal 2))

/-- Arcs of P outside the two indicated open intervals. -/
noncomputable def spare : Finset A :=
  P.arcs.toFinset.filter fun a =>
    ¬ (I.d3 < X.aggregate a ∧ X.aggregate a < I.d2) ∧
    ¬ (I.d2 + I.d3 < X.aggregate a ∧ X.aggregate a < 2 * I.d2)

noncomputable def credits (S : Finset V) : Finset A :=
  (outCut tail head S).filter fun a => P.flow a = 1 ∧ a ∉ spare X P

theorem success_of_occupied (he : I.d1 = I.d2) (g : Count X P)
    (hg : ∀ a, P.flow a ≤ g.value a) :
    ∃ q : Routing tail head I.source I.terminal, q 2 = P ∧ FinalGood tail head X q := by
  obtain ⟨q,hq,hn⟩ := extend_third I.dag I.terminal_ne_source g.div_value P hg
  refine ⟨q,hq,fun a => ?_⟩
  have hw := IntegralBoxFlow.floorCeil_error_lt_one tail head g a
  have heq : routingLoad tail head I.demand q a - X.aggregate a =
      ((g.value a : ℝ) - shift X P a) * I.d2 := by
    rw [routingLoad, Fin.sum_univ_three, ← hn, pathLoad, hq, sub_mul,
      shift, div_mul_cancel₀ _ I.d2_pos.ne']
    change I.d1 * ((q 0).flow a : ℝ) + I.d2 * ((q 1).flow a : ℝ) +
      I.d3 * (P.flow a : ℝ) - X.aggregate a = _
    rw [he]
    push_cast
    ring
  rw [heq,abs_mul,abs_of_pos I.d2_pos,he]
  exact mul_le_of_le_one_left I.d2_pos.le hw.le

/-- Each exit on the guide in one of the intervals has at least b of
upper slack when measured in the original mass units. -/
theorem credit (a : A) (ha : P.flow a = 1) (ha' : a ∉ spare X P) :
    (shift X P a - (⌈shift X P a⌉ : ℝ)) * I.d2 ≤ -I.d3 := by
  have h : (I.d3 < X.aggregate a ∧ X.aggregate a < I.d2) ∨
      (I.d2 + I.d3 < X.aggregate a ∧ X.aggregate a < 2 * I.d2) := by
    by_contra! hn
    apply ha'
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem _).mp ha),
      fun h => (h.2.not_ge (hn.1 h.1)),fun h => (h.2.not_ge (hn.2 h.1))⟩
  have hmul : shift X P a * I.d2 = X.aggregate a + (I.d2-I.d3) := by
    rw [shift,ha,Int.cast_one,mul_one,div_mul_cancel₀ _ I.d2_pos.ne']
  rw [sub_mul,hmul]
  rcases h with h|h
  · have hl : (2:ℝ) ≤ ⌈shift X P a⌉ := by
      have hl : (1:ℤ) < ⌈shift X P a⌉ := by
        rw [Int.lt_ceil,Int.cast_one,← mul_lt_mul_iff_left₀ I.d2_pos]
        linarith
      exact_mod_cast (show (2:ℤ) ≤ ⌈shift X P a⌉ by omega)
    linarith [mul_le_mul_of_nonneg_right hl I.d2_pos.le]
  · have hl : (3:ℝ) ≤ ⌈shift X P a⌉ := by
      have hl : (2:ℤ) < ⌈shift X P a⌉ := by
        rw [Int.lt_ceil,← mul_lt_mul_iff_left₀ I.d2_pos]
        push_cast
        linarith
      exact_mod_cast (show (3:ℤ) ≤ ⌈shift X P a⌉ by omega)
    linarith [mul_le_mul_of_nonneg_right hl I.d2_pos.le]

theorem loss_cut (he : I.d1 = I.d2) (hp : ∀ a, P.flow a = 1 → 0 < X.aggregate a)
    (hbad : ¬ ∃ q : Routing tail head I.source I.terminal, q 2 = P ∧ FinalGood tail head X q) :
    ∃ S : Finset V, I.d2 + (credits X P S).card * I.d3 ≤ loss X P (inCut tail head S) := by
  by_contra! h
  let L (a : A) := max ⌊shift X P a⌋ (P.flow a)
  let l (a : A) := if P.flow a = 1 ∧ X.aggregate a < I.d3 then I.d3 - X.aggregate a else 0
  let u (a : A) := if P.flow a = 1 ∧ a ∉ spare X P then -I.d3 else 0
  have hl (a : A) : ⌊shift X P a⌋ ≤ L a ∧ ((L a : ℝ) - shift X P a) * I.d2 ≤ l a := by
    refine ⟨le_max_left _ _,?_⟩
    have hn : 0 ≤ l a := by unfold l; split <;> grind
    by_cases h0 : P.flow a ≤ ⌊shift X P a⌋
    · rw [show L a = ⌊shift X P a⌋ by exact max_eq_left h0]
      exact (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Int.floor_le _)) I.d2_pos.le).trans hn
    have h1 : P.flow a = 1 := by
      have := P.flow_eq_zero_or_one a
      have := Int.floor_nonneg.mpr (nonneg X P a)
      omega
    rw [show L a = P.flow a by exact max_eq_right (not_le.mp h0).le,
      sub_mul,shift,div_mul_cancel₀ _ I.d2_pos.ne']
    simp only [l,h1,true_and,Int.cast_one]
    split <;> linarith
  have hu (a : A) : ⌈shift X P a⌉ ≤ ⌈shift X P a⌉ ∧
      (shift X P a - (⌈shift X P a⌉ : ℝ)) * I.d2 ≤ u a := by
    refine ⟨le_rfl,?_⟩
    unfold u
    split
    · rename_i ha
      exact credit X P a ha.1 ha.2
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Int.le_ceil _)) I.d2_pos.le
  have hlu (a : A) : L a ≤ ⌈shift X P a⌉ := by
    refine max_le (Int.floor_le_ceil _) ?_
    rcases P.flow_eq_zero_or_one a with ha|ha
    · rw [ha]
      exact (Int.floor_nonneg.mpr (nonneg X P a)).trans (Int.floor_le_ceil _)
    rw [ha]
    have h1 : (0:ℤ) < ⌈shift X P a⌉ := by
      rw [Int.lt_ceil,Int.cast_zero,shift,ha,Int.cast_one,mul_one]
      exact div_pos (add_pos_of_pos_of_nonneg (hp a ha) (sub_nonneg.mpr I.d3_le_d2)) I.d2_pos
    omega
  obtain ⟨g,hg⟩ := pick X P he L _ l u hl hu hlu (by
    intro S
    have h1 : ∑ a ∈ inCut tail head S, l a = loss X P (inCut tail head S) := by
      rw [loss,gaps,sum_filter]
    have h2 : ∑ a ∈ outCut tail head S, u a = -((credits X P S).card * I.d3) := by
      rw [← mul_neg,← nsmul_eq_mul,← sum_const,credits,sum_filter]
    rw [h1,h2]
    linarith [h S])
  exact hbad (success_of_occupied X P he g (fun a => (le_max_right _ _).trans (hg a).1))


omit [Fintype V] in
theorem crossing (S : Finset V) :
    (gaps X P (inCut tail head S)).card ≤
      (credits X P S).card + (outCut tail head S ∩ spare X P).card + 1 := by
  have hsub : gaps X P (inCut tail head S) ⊆
      (inCut tail head S).filter fun a => P.flow a = 1 := by
    intro a ha
    obtain ⟨ha,hp,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,hp⟩
  have heq : (outCut tail head S).filter (fun a => P.flow a = 1) =
      credits X P S ∪ (outCut tail head S ∩ spare X P) := by
    ext a
    simp only [credits,mem_union,mem_inter,mem_filter]
    have hh : a ∈ spare X P → P.flow a = 1 := fun ha =>
      (P.flow_eq_one_iff_mem _).mpr (List.mem_toFinset.mp (mem_filter.mp ha).1)
    tauto
  have hdis : Disjoint (credits X P S) (outCut tail head S ∩ spare X P) := by
    exact disjoint_left.mpr fun a ha hb => (mem_filter.mp ha).2.2 (mem_inter.mp hb).2
  have he (T : Finset A) : ∑ a ∈ T, P.flow a =
      ((T.filter fun a => P.flow a = 1).card : ℤ) := by
    rw [← nsmul_one,← sum_const,sum_filter]
    apply sum_congr rfl
    intro a _
    rcases P.flow_eq_zero_or_one a with h|h <;> simp [h]
  have h := crossing_identity tail head P.flow S
  simp_rw [P.div_flow] at h
  rw [sum_endpointBalance,he,he,heq,card_union_of_disjoint hdis] at h
  have := card_le_card hsub
  split_ifs at h <;> omega

theorem spare_cut (he : I.d1 = I.d2) (hp : ∀ a, P.flow a = 1 → 0 < X.aggregate a)
    (hbad : ¬ ∃ q : Routing tail head I.source I.terminal, q 2 = P ∧ FinalGood tail head X q) :
    ∃ (S : Finset V) (n : ℕ), I.d2 < n * I.d3 ∧
      n ≤ (gaps X P (inCut tail head S)).card ∧
      n ≤ (outCut tail head S ∩ spare X P).card + 1 := by
  obtain ⟨S, hS⟩ := loss_cut X P he hp hbad
  let G := gaps X P (inCut tail head S)
  let C := credits X P S
  have hz : 0 ≤ (C.card : ℝ) * I.d3 := by
    exact mul_nonneg (by positivity) I.d3_pos.le
  have hn : G.Nonempty := by
    by_contra h
    have h0 : loss X P (inCut tail head S) = 0 := by
      change ∑ a ∈ G, (I.d3 - X.aggregate a) = 0
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    unfold C at hz
    linarith [I.d2_pos]
  have hi : I.d2 + (C.card : ℝ) * I.d3 < G.card * I.d3 := by
    apply lt_of_le_of_lt hS
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty hn
      (fun a ha => sub_lt_self _ (hp a (mem_filter.mp ha).2.1))
  have hlt : C.card ≤ G.card := by
    by_contra! h
    have he : (G.card : ℝ) < C.card := by exact_mod_cast h
    linarith [mul_lt_mul_of_pos_right he I.d3_pos,I.d2_pos]
  refine ⟨S,G.card - C.card,?_,Nat.sub_le _ _,?_⟩
  · rw [Nat.cast_sub hlt, sub_mul]
    linarith
  · unfold G C
    have := crossing X P S
    omega

theorem spare_bound (he : I.d1 = I.d2) (hp : ∀ a, P.flow a = 1 → 0 < X.aggregate a)
    (hbad : ¬ ∃ q, FinalGood tail head X q) :
    ∃ n : ℕ, I.d2 < n * I.d3 ∧ 2*n-1 ≤ (spare X P).card := by
  obtain ⟨S,n,hn,hg,ho⟩ := spare_cut X P he hp
    (by rintro ⟨q,_,h⟩; exact hbad ⟨q,h⟩)
  have hd : Disjoint (gaps X P (inCut tail head S)) (outCut tail head S ∩ spare X P) := by
    exact disjoint_left.mpr fun a ha hb =>
      (mem_filter.mp (mem_filter.mp ha).1).2.1
        (mem_filter.mp (mem_inter.mp hb).1).2.1
  have hs : gaps X P (inCut tail head S) ∪ (outCut tail head S ∩ spare X P) ⊆ spare X P := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨_,h1,hx⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem _).mp h1),
        fun h => h.1.not_ge hx.le,fun h => by linarith [I.d2_pos]⟩
    · exact (mem_inter.mp h).2
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  exact ⟨n,hn,by omega⟩

end Msverify.K3.Independent.Suffix
