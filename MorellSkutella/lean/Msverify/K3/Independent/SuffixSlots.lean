/- Classify all extra outlets of the late rounding problem by a single tight cut. -/
import Msverify.K3.Independent.SuffixRegion
import Msverify.K3.Independent.Depth

namespace Msverify.K3.Independent.Suffix.Slots

open Finset Frontier Omit Q2.JointFractional Region

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {C S : Finset V} {H a : A}

variable (X C H)

/-- Late mass, vanishing on the crossing itself. -/
noncomputable def amount := late tail C X.aggregate

/-- Crossing mass delivered into a vertex set. -/
noncomputable def received (S : Finset V) := mass tail head X.aggregate C S

noncomputable def L (a : A) : ℤ := max 0 (⌈amount X C a / I.d2⌉ - 1)

noncomputable def U (a : A) : ℤ :=
  if 0 < amount X C a then ⌊amount X C a / I.d2⌋ + 1 else 0

noncomputable def gain (a : A) : ℝ := (U X C a : ℝ) * I.d2 - amount X C a

/-- Two units start at the large crossing, and one is delivered to each
terminal. The extra unit's starting point has not yet been chosen. -/
def base (I : K3Instance tail head) (H : A) (v : V) : ℤ :=
  allBalance (head H) I.terminal v - if v = head H then 1 else 0

noncomputable def room (S : Finset V) : ℤ :=
  (∑ a ∈ outCut tail head S, U X C a) - (∑ a ∈ inCut tail head S, L X C a) -
  ∑ v ∈ S, base I H v

def Slot (f : V) : Prop :=
  ∃ N : A → ℤ, (∀ a, L X C a ≤ N a ∧ N a ≤ U X C a) ∧
    ∀ v, div tail head N v = base I H v + if v = f then 1 else 0

structure Tight (S : Finset V) : Prop where
  zero : room X C H S = 0
  maximal : ∀ T, room X C H T = 0 → T ⊆ S

omit [Fintype V] in
theorem nonneg (a : A) : 0 ≤ amount X C a := by
  unfold amount late
  split
  · exact le_rfl
  exact (X.isFractional tail head).1 a

theorem box (a : A) : 0 ≤ L X C a ∧
    (L X C a : ℝ) * I.d2 ≤ amount X C a ∧ 0 ≤ gain X C a ∧
    L X C a ≤ U X C a := by
  have hl : (L X C a : ℝ) * I.d2 ≤ amount X C a := by
    rw [← le_div_iff₀ I.d2_pos,L]
    push_cast
    exact max_le (div_nonneg (nonneg X C a) I.d2_pos.le)
      (by linarith [Int.ceil_lt_add_one (amount X C a / I.d2)])
  have hu : amount X C a ≤ (U X C a : ℝ) * I.d2 := by
    unfold U
    split
    · rw [← div_le_iff₀ I.d2_pos]
      push_cast
      exact (Int.lt_floor_add_one _).le
    push_cast
    linarith
  refine ⟨le_max_left _ _,hl,sub_nonneg.mpr hu,?_⟩
  exact_mod_cast (mul_le_mul_iff_left₀ I.d2_pos).mp (hl.trans hu)

omit [Fintype V] [DecidableEq A] in
theorem zero_of (a : A) (ha : amount X C a = 0) : U X C a = 0 := by
  simp [U,ha]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem base_sum (I : K3Instance tail head) (H : A) (S : Finset V) :
    ∑ v ∈ S, base I H v =
      (if head H ∈ S then 2 else 0) - (if I.terminal 0 ∈ S then 1 else 0) -
        (if I.terminal 1 ∈ S then 1 else 0) - (if I.terminal 2 ∈ S then 1 else 0) := by
  simp only [base,allBalance,sum_sub_distrib,sum_add_distrib,sum_endpointBalance,sum_ite_eq']
  split_ifs <;> omega


theorem submodular (S T : Finset V) :
    room X C H (S ∪ T) + room X C H (S ∩ T) ≤ room X C H S + room X C H T := by
  let k (Y : Finset V) (a : A) :=
    (if tail a ∈ Y ∧ head a ∉ Y then U X C a else 0) -
    (if tail a ∉ Y ∧ head a ∈ Y then L X C a else 0)
  have he (Y : Finset V) : room X C H Y = (∑ a, k Y a) - ∑ v ∈ Y, base I H v := by
    simp only [room,k,inCut,outCut,sum_filter,sum_sub_distrib]
  have hle (a : A) : k (S ∪ T) a + k (S ∩ T) a ≤ k S a + k T a := by
    have hu := (box X C a).2.2.2
    by_cases hs : tail a ∈ S <;> by_cases ht : tail a ∈ T <;>
      by_cases hi : head a ∈ S <;> by_cases hj : head a ∈ T <;>
      simp [k,hs,ht,hi,hj] <;> omega
  have hs := sum_le_sum (s := univ) fun a _ => hle a
  rw [sum_add_distrib,sum_add_distrib] at hs
  simp only [he]
  linarith [sum_union_inter (s₁ := S) (s₂ := T) (f := base I H)]

variable {X C H}

theorem post (h : Split X C H) (S : Finset V) :
    (∑ a ∈ outCut tail head S, amount X C a) - ∑ a ∈ inCut tail head S, amount X C a =
      received X C S - (if I.terminal 0 ∈ S then I.d2 else 0) -
        (if I.terminal 1 ∈ S then I.d2 else 0) - (if I.terminal 2 ∈ S then I.d3 else 0) := by
  have he := early_sum h.init X.aggregate S
  have ht (i) : I.terminal i ∉ S ∩ C := by simp [h.dest i]
  have hs : I.source ∈ S ∩ C ↔ I.source ∈ S := by simp [h.src]
  rw [crossing_identity,crossing_identity,X.aggregate_cut_identity,if_neg (ht 0),
    if_neg (ht 1),if_neg (ht 2),h.tied,if_congr hs rfl rfl] at he
  have ha (a : A) : amount X C a = X.aggregate a - early tail C X.aggregate a := by
    by_cases hh : tail a ∈ C <;> simp [amount,late,early,hh]
  simp_rw [ha]
  rw [sum_sub_distrib,sum_sub_distrib]
  unfold received mass
  have hb := X.aggregate_cut_identity S
  rw [h.tied] at hb
  linarith

theorem weighted (h : Split X C H) (S : Finset V) :
    received X C S - (if head H ∈ S then 2*I.d2 else 0) +
      (if I.terminal 2 ∈ S then I.d2-I.d3 else 0) +
      ∑ a ∈ outCut tail head S, gain X C a ≤ (room X C H S : ℝ) * I.d2 := by
  have hl := sum_le_sum (s := inCut tail head S) fun a _ => (box X C a).2.1
  have hb : ((∑ v ∈ S, base I H v : ℤ) : ℝ) * I.d2 =
      (if head H ∈ S then 2*I.d2 else 0) - (if I.terminal 0 ∈ S then I.d2 else 0) -
        (if I.terminal 1 ∈ S then I.d2 else 0) - (if I.terminal 2 ∈ S then I.d2 else 0) := by
    rw [base_sum]
    split_ifs <;> push_cast <;> ring
  rw [← sum_mul] at hl
  rw [room,Int.cast_sub,sub_mul,hb]
  simp only [Int.cast_sub,sub_mul,gain,sum_sub_distrib,← sum_mul,Int.cast_sum]
  by_cases ht : I.terminal 2 ∈ S <;>
    have hp := post h S <;> simp only [ht,if_true,if_false] at hp ⊢ <;> linarith


omit [Fintype V] in
theorem include_H (h : Split X C H) (S : Finset V) :
    (if head H ∈ S then X.aggregate H else 0) ≤ received X C S := by
  have ht : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  exact single_le_sum (f := fun a => if head a ∈ S then X.aggregate a else 0)
    (fun a _ => by split <;> first | exact le_rfl | exact (X.isFractional tail head).1 a) ht

theorem room_nonneg (h : Split X C H) (S : Finset V) : 0 ≤ room X C H S := by
  have h0 := weighted h S
  have h1 := include_H h S
  have ht : 0 ≤ if I.terminal 2 ∈ S then I.d2-I.d3 else 0 := by
    split <;> linarith [I.d3_le_d2]
  have hg : 0 ≤ ∑ a ∈ outCut tail head S, gain X C a :=
    sum_nonneg fun a _ => (box X C a).2.2.1
  by_contra! hz
  have he : (room X C H S : ℝ) ≤ -1 := by exact_mod_cast (show room X C H S ≤ -1 by omega)
  have hm := mul_le_mul_of_nonneg_right he I.d2_pos.le
  by_cases hu : head H ∈ S <;>
    simp only [hu,if_true,if_false] at h0 h1 <;> linarith [h.high,I.d2_pos,I.d3_pos]

theorem tight (h : Split X C H) : ∃ S, Tight X C H S := by
  let K : Finset (Finset V) := univ.filter fun S => room X C H S = 0
  have hk : ∅ ∈ K := by simp [K,room,outCut,inCut]
  obtain ⟨S,hS,hmax⟩ := exists_max_image K Finset.card ⟨∅,hk⟩
  have hz := (mem_filter.mp hS).2
  refine ⟨S,hz,fun T ht => ?_⟩
  have hu : room X C H (S ∪ T) = 0 := by
    have := room_nonneg h (S ∪ T)
    have := room_nonneg h (S ∩ T)
    have := submodular X C H S T
    omega
  have hle := hmax _ (show S ∪ T ∈ K from mem_filter.mpr ⟨mem_univ _,hu⟩)
  have he := eq_of_subset_of_card_le (show S ⊆ S ∪ T from subset_union_left) hle
  exact he.symm ▸ (show T ⊆ S ∪ T from subset_union_right)

theorem Tight.slot (h : Split X C H) (hs : Tight X C H S) (f : V) :
    Slot X C H f ↔ f ∉ S := by
  let B (v) := base I H v + if v = f then 1 else 0
  have he (Y : Finset V) : ∑ v ∈ Y, B v = (∑ v ∈ Y, base I H v) +
      if f ∈ Y then 1 else 0 := by simp [B,sum_add_distrib]
  constructor
  · rintro ⟨N,hN,hd⟩ hf
    have hx : ∑ v ∈ S, div tail head N v = ∑ v ∈ S, B v :=
      sum_congr rfl fun v _ => hd v
    rw [crossing_identity,he,if_pos hf] at hx
    have hu := sum_le_sum (s := outCut tail head S) fun a _ => (hN a).2
    have hl := sum_le_sum (s := inCut tail head S) fun a _ => (hN a).1
    have hz := hs.zero
    unfold room at hz
    omega
  intro hf
  have hb : ∑ v, B v = 0 := by simp [he,base_sum]
  apply boundedTransshipment_of_cut tail head (fun a => (box X C a).2.2.2) hb
  intro Y
  have hu : (if f ∈ Y then 1 else 0) ≤ room X C H Y := by
    have := room_nonneg h Y
    split
    · rename_i hy
      have hn : room X C H Y ≠ 0 := fun hz => hf (hs.maximal Y hz hy)
      omega
    assumption
  rw [he]
  unfold room at hu
  omega


/-- No strictly large arc remains available on a supported light continuation. -/
def Clear (X : K3FractionalFlow tail head I) (C : Finset V) : Prop :=
  ∀ P : DirectedPath tail head I.source (I.terminal 2), Supported X.aggregate P →
    ∀ a, tail a ∉ C → P.flow a = 1 → X.aggregate a ≤ I.d2+I.d3

theorem Tight.budget (h : Split X C H) (hs : Tight X C H S) (hu : head H ∈ S) :
    I.terminal 2 ∉ S ∧
      X.aggregate H ≤ received X C S ∧
      received X C S + ∑ a ∈ outCut tail head S, gain X C a ≤ 2*I.d2 := by
  have hh := weighted h S
  have hx := include_H h S
  have hg : 0 ≤ ∑ a ∈ outCut tail head S, gain X C a :=
    sum_nonneg fun a _ => (box X C a).2.2.1
  rw [if_pos hu,hs.zero,Int.cast_zero] at hh
  rw [if_pos hu] at hx
  split at hh
  · linarith [h.high]
  exact ⟨‹_›,hx,by linarith⟩

theorem Tight.price (h : Split X C H) (hs : Tight X C H S) (hu : head H ∈ S)
    (ha : a ∈ outCut tail head S) (hl : tail a ∉ C)
    (hx : 0 < X.aggregate a) (ha' : X.aggregate a ≤ I.d2+I.d3) :
    I.d3 < X.aggregate a ∧ X.aggregate a < I.d2 ∧
      received X C S ≤ I.d2 + X.aggregate a := by
  obtain ⟨_,h0,h1⟩ := hs.budget h hu
  have hg : gain X C a ≤ ∑ a ∈ outCut tail head S, gain X C a :=
    single_le_sum (fun j _ => (box X C j).2.2.1) ha
  have he : amount X C a = X.aggregate a := if_neg hl
  have hf : (0:ℤ) ≤ ⌊X.aggregate a / I.d2⌋ := Int.floor_nonneg.mpr
    (div_nonneg hx.le I.d2_pos.le)
  have hz : (0:ℝ) ≤ ⌊X.aggregate a / I.d2⌋ := by exact_mod_cast hf
  rw [gain,U,he,if_pos hx] at hg
  push_cast at hg
  have hle := mul_nonneg hz I.d2_pos.le
  have hd : X.aggregate a < I.d2 := by
    by_contra! ht
    have hh : (1:ℤ) ≤ ⌊X.aggregate a / I.d2⌋ :=
      Int.le_floor.mpr (by rw [Int.cast_one,le_div_iff₀ I.d2_pos,one_mul]; exact ht)
    have hb : (1:ℝ) ≤ ⌊X.aggregate a / I.d2⌋ := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_right hb I.d2_pos.le,h.high]
  exact ⟨by linarith [h.high],hd,by linarith⟩

theorem Tight.exit (h : Split X C H) (hs : Tight X C H S) (hu : head H ∈ S)
    (hc : Clear X C) {P : DirectedPath tail head I.source (I.terminal 2)}
    (hp : Supported X.aggregate P) (hh : P.flow H = 1) :
    ∃ a ∈ outCut tail head S, tail a ∉ C ∧ P.flow a = 1 ∧
      I.d3 < X.aggregate a ∧ X.aggregate a < I.d2 ∧
      received X C S ≤ I.d2 + X.aggregate a := by
  have ht := (hs.budget h hu).1
  let q (a) := P.flow a - early tail C P.flow a
  have h0 : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hd (v) : div tail head q v = endpointBalance (head H) (I.terminal 2) 1 v := by
    have he : div tail head q v = div tail head P.flow v -
        div tail head (early tail C P.flow) v := by
      simp only [div,q,sum_sub_distrib]
      ring
    rw [he,P.div_flow,early_path h.init h.src (h.dest 2) P h0 hh]
    unfold endpointBalance
    ring
  have hex : ∃ a ∈ outCut tail head S, 0 < q a := by
    by_contra! hn
    have he := crossing_identity tail head q S
    simp_rw [hd] at he
    rw [sum_endpointBalance,if_pos hu,if_neg ht] at he
    have hi : 0 ≤ ∑ a ∈ inCut tail head S, q a := by
      refine sum_nonneg fun a _ => ?_
      unfold q early
      split <;> simp [P.flow_nonneg]
    have := sum_nonpos hn
    omega
  obtain ⟨a,ha,hq⟩ := hex
  have hl : tail a ∉ C := fun hy => by simp [q,early,hy] at hq
  have hf : P.flow a = 1 := (P.flow_eq_zero_or_one a).resolve_left fun hz => by
    simp [q,early,hl,hz] at hq
  exact ⟨a,ha,hl,hf,hs.price h hu ha hl (hp a hf) (hc P hp a hl hf)⟩

theorem total_free (h : Split X C H) (S : Finset V) :
    ∑ a ∈ (outCut tail head C).filter (fun a => head a ∉ S), X.aggregate a =
      2*I.d2 + I.d3 - received X C S := by
  rw [← h.total,received,mass,← sum_filter]
  exact eq_sub_of_add_eq (by rw [add_comm,sum_filter_add_sum_filter_not])

end Msverify.K3.Independent.Suffix.Slots
