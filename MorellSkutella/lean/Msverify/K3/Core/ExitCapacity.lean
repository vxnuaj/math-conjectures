/- K24 and K30. Raw capacity and a separate labelled single-cut result. -/
import Msverify.K3.Core.DistinctThinExits
import Msverify.K3.Core.LightMass
import Msverify.K3.Live.JointSelection

namespace Msverify.K3.ExitCapacity

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

def count (K : K3Instance tail head) (S : Finset V) : ℕ :=
  (if K.terminal 0 ∈ S then 0 else 1) + (if K.terminal 1 ∈ S then 0 else 1) +
  (if K.terminal 2 ∈ S then 0 else 1)

noncomputable def required (K : K3Instance tail head) (S : Finset V) : ℤ :=
  (if K.terminal 0 ∈ S then 0 else K.q) + (if K.terminal 1 ∈ S then 0 else 1)

theorem places (K : K3Instance tail head) (S : Finset V) :
    count K S ≤ 3 ∧
    (count K S : ℝ) * K.d3 ≤ outsideDemand K S ∧
    (2 ≤ count K S → 1 ≤ required K S ∧ K.d2 + K.d3 ≤ outsideDemand K S) ∧
    (3 ≤ count K S → K.q + 1 ≤ required K S ∧
      K.d1 + K.d2 + K.d3 ≤ outsideDemand K S) := by
  rw [outsideDemand,Fin.sum_univ_three]
  simp only [count,required,ite_not]
  change _ ∧ _ ≤ (if K.terminal 0 ∈ S then 0 else K.d1) +
    (if K.terminal 1 ∈ S then 0 else K.d2) + (if K.terminal 2 ∈ S then 0 else K.d3) ∧ _
  have hp := K.d3_pos
  have hd := K.d2_le_d1
  have he := K.d3_le_d2
  have hq := K.one_le_q
  unfold K3Instance.d1 K3Instance.d2 K3Instance.d3 at *
  split_ifs <;> norm_num <;> grind

theorem thin_count (S : Finset V) (hs : I.source ∈ S)
    (hthin : ∀ a ∈ outCut tail head S, X.Thin a) (ho : 0 < count I S) :
    count I S < (outCut tail head S).card := by
  have h := (places I S).2.1
  have hp : 0 < outsideDemand I S := lt_of_lt_of_le
    (mul_pos (by exact_mod_cast ho) I.d3_pos) h
  have ht := h.trans_lt (X.outsideDemand_lt_thinExitCapacity S hs hthin hp)
  exact_mod_cast (mul_lt_mul_iff_left₀ I.d3_pos).mp ht

/-- Conservative pattern sizes. A full-value large exit needs all three slots
only when all three destinations are outside. -/
noncomputable def slots (n : A → ℤ) (a : A) : ℕ := by
  classical
  exact if 0 < n a ∧ I.d3 ≤ X.aggregate a then
    if I.q < n a ∧ I.d2 + I.d3 ≤ X.aggregate a then 3 else 2
  else 1

theorem lower_exit (n : A → ℤ) (hn : ∀ a, 0 ≤ n a)
    (hd : ∀ v, div tail head n v = lowerSupply tail head I v)
    (S : Finset V) (hs : I.source ∈ S) :
    required I S ≤ ∑ a ∈ outCut tail head S, n a := by
  have H := crossing_identity tail head n S
  simp_rw [hd] at H
  rw [lowerSupply_sum,if_pos hs] at H
  have ht : 0 ≤ ∑ a ∈ inCut tail head S, n a := Finset.sum_nonneg fun a _ => hn a
  unfold required
  split_ifs at * <;> omega

theorem raw (n : A → ℤ) (hn : ∀ a, 0 ≤ n a)
    (hd : ∀ v, div tail head n v = lowerSupply tail head I v)
    (hz : ∀ a, n a = 0 → X.aggregate a ≤ I.d1 + I.d3)
    (S : Finset V) (hs : I.source ∈ S) :
    count I S ≤ ∑ a ∈ outCut tail head S, slots X n a := by
  have hmass := X.outsideDemand_le_outCut_sum S hs
  have hout := lower_exit n hn hd S hs
  obtain ⟨hc,hx,h2,h3⟩ := places I S
  have one (a : A) : 1 ≤ slots X n a := by unfold slots; split_ifs <;> decide
  have hcard : (outCut tail head S).card ≤ ∑ a ∈ outCut tail head S, slots X n a := by
    simpa using Finset.sum_le_sum (s := outCut tail head S) (fun a _ => one a)
  have hp := I.d3_pos
  have hd2 := I.d3_le_d2
  have hd1 := I.d2_le_d1
  have hq := I.one_le_q
  by_contra! h
  have small : (outCut tail head S).card = 0 ∨ (outCut tail head S).card = 1 ∨
      (outCut tail head S).card = 2 := by omega
  rcases small with he|he|he
  · have he' := Finset.card_eq_zero.mp he
    rw [he',Finset.sum_empty] at hmass
    have ht : 0 < count I S := by omega
    exact (mul_pos (by exact_mod_cast ht : (0:ℝ) < count I S) hp).not_ge (hx.trans hmass)
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp he
    rw [ha,Finset.sum_singleton] at hmass hout h
    have hmin := one a
    obtain ⟨hb,hy⟩ := h2 (by omega)
    have hh : 0 < n a ∧ I.d3 ≤ X.aggregate a := ⟨by omega,by linarith⟩
    rw [slots,if_pos hh] at h
    split at h
    · omega
    · obtain ⟨hb',hy'⟩ := h3 (by omega)
      exact (‹¬ (I.q < n a ∧ I.d2 + I.d3 ≤ X.aggregate a)›) ⟨by omega,by linarith⟩
  · obtain ⟨a,b,hab,he'⟩ := Finset.card_eq_two.mp he
    have ht := h3 (by omega)
    rw [he',Finset.sum_pair hab] at hmass hout h
    have small' (e : A) (hs' : slots X n e ≤ 1) (hn' : 0 < n e) :
        X.aggregate e < I.d3 := by
      by_contra! h0
      rw [slots,if_pos ⟨hn',h0⟩] at hs'
      split at hs' <;> omega
    have hsa := one a
    have hsb := one b
    have ha := hn a
    have hb := hn b
    by_cases h0 : n a = 0
    · linarith [hz a h0,small' b (by omega) (by omega)]
    by_cases h1 : n b = 0
    · linarith [hz b h1,small' a (by omega) (by omega)]
    linarith [small' a (by omega) (by omega),small' b (by omega) (by omega)]

theorem of_lower (n : A → ℤ) (hn : ∀ a, 0 ≤ n a)
    (hd : ∀ v, div tail head n v = lowerSupply tail head I v)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hl : ∀ a, X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ))
    (S : Finset V) (hs : I.source ∈ S) :
    count I S ≤ ∑ a ∈ outCut tail head S, slots X n a := by
  apply raw X n hn hd _ S hs
  intro a ha
  have h := ((JS.lower_iff X a _).mp (hl a)).2
  rw [ha,Int.cast_zero,mul_zero,zero_add] at h
  have hc : I.c + I.rho1 ≤ I.d1 := by
    unfold K3Instance.rho1 K3Instance.e1
    have hq : (1:ℝ) ≤ I.q := by exact_mod_cast I.one_le_q
    have hb : I.e2 ≤ I.q * I.e2 := le_mul_of_one_le_left I.e2_pos.le hq
    unfold K3Instance.c
    linarith
  have hp : (P.flow a : ℝ) ≤ 1 := by exact_mod_cast P.flow_le_one a
  have he : I.e3 = I.d3 := rfl
  linarith [mul_le_of_le_one_right I.d3_pos.le hp,congrArg (fun t => t*(P.flow a : ℝ)) he]

/-- Only one nominated exit per outside terminal is counted.
The nominations need not arise from a flow. -/
theorem local_slot (S : Finset V) (hs : I.source ∈ S) (ht : I.terminal 2 ∉ S)
    (Q R : A → ℤ)
    (hq : ∑ a ∈ outCut tail head S, Q a = if I.terminal 0 ∈ S then 0 else 1)
    (hr : ∑ a ∈ outCut tail head S, R a = if I.terminal 1 ∈ S then 0 else 1) :
    ∃ a ∈ outCut tail head S, I.d1 * (Q a : ℝ) + I.d2 * (R a : ℝ) < X.aggregate a := by
  have H := X.outsideDemand_le_outCut_sum S hs
  have hlt : (∑ a ∈ outCut tail head S, (I.d1 * (Q a : ℝ) + I.d2 * (R a : ℝ))) <
      ∑ a ∈ outCut tail head S, X.aggregate a := by
    refine lt_of_lt_of_le ?_ H
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Int.cast_sum,
      ← Int.cast_sum,hq,hr,outsideDemand,Fin.sum_univ_three,if_pos ht]
    have hd := I.d3_pos
    unfold K3Instance.d1 K3Instance.d2 K3Instance.d3 at *
    split_ifs <;> push_cast <;> linarith
  by_contra! hn
  exact hlt.not_ge (Finset.sum_le_sum fun a ha => hn a ha)


theorem local_safe (S : Finset V) (hs : I.source ∈ S) (ht : I.terminal 2 ∉ S)
    (Q R : A → ℤ) (hn : ∀ a, 0 ≤ Q a ∧ 0 ≤ R a)
    (hq : ∑ a ∈ outCut tail head S, Q a = if I.terminal 0 ∈ S then 0 else 1)
    (hr : ∑ a ∈ outCut tail head S, R a = if I.terminal 1 ∈ S then 0 else 1) :
    ∃ a ∈ outCut tail head S, 0 < X.aggregate a ∧
      (0 < Q a + R a → I.d3 < X.aggregate a) ∧
      (0 < Q a → 0 < R a → I.d2 + I.d3 < X.aggregate a) := by
  obtain ⟨a,ha,he⟩ := local_slot X S hs ht Q R hq hr
  have hQ := mul_nonneg I.d1_pos.le (show (0:ℝ) ≤ Q a by exact_mod_cast (hn a).1)
  have hR := mul_nonneg I.d2_pos.le (show (0:ℝ) ≤ R a by exact_mod_cast (hn a).2)
  have hq' (hq' : 0 < Q a) := le_mul_of_one_le_right I.d1_pos.le
    (show (1:ℝ) ≤ Q a by exact_mod_cast (show 1 ≤ Q a by omega))
  have hr' (hr' : 0 < R a) := le_mul_of_one_le_right I.d2_pos.le
    (show (1:ℝ) ≤ R a by exact_mod_cast (show 1 ≤ R a by omega))
  refine ⟨a,ha,by linarith,?_,?_⟩
  · intro h
    rcases (show 0 < Q a ∨ 0 < R a by omega) with h'|h'
    · linarith [hq' h',I.d2_le_d1,I.d3_le_d2]
    · linarith [hr' h',I.d3_le_d2]
  · intro h₁ h₂
    linarith [hq' h₁,hr' h₂,I.d2_le_d1,I.d3_le_d2]


end Msverify.K3.ExitCapacity
