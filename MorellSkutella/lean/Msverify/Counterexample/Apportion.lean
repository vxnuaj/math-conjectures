/- Assigning indivisible central demands to copies of a complemented gadget.
See Apportion.md for the scope and proof. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

namespace Msverify.Apportion

variable {n m : ℕ}

private noncomputable def err (v : Fin n → ℝ) (w : Fin m → ℝ)
    (s : Finset (Fin m)) (a : Fin m → Fin n) (i : Fin n) : ℝ :=
  (∑ b ∈ s with a b = i, w b) - v i

/-- Give each new item to a bin with minimum current signed error.
Every positive error stays within one of every other error. -/
private theorem greedy (hn : 0 < n) (v : Fin n → ℝ) (w : Fin m → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ b, 0 < w b) (hu : ∀ b, w b ≤ 1)
    (s : Finset (Fin m)) :
    ∃ a : Fin m → Fin n, ∀ i j, err v w s a i ≤ 0 ∨ err v w s a i ≤ err v w s a j + 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨0, hn⟩, fun i _ => Or.inl ?_⟩
    simpa [err] using hv i
  | @insert b s hb ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (err v w s a)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let a' := Function.update a b k
    have step (i : Fin n) : err v w (insert b s) a' i =
        (if k = i then w b else 0) + err v w s a i := by
      have eq : s.filter (fun c => a' c = i) = s.filter (fun c => a c = i) := by
        apply Finset.filter_congr
        intro c hc
        have hcb : c ≠ b := by rintro rfl; contradiction
        rw [show a' c = a c from Function.update_of_ne hcb k a]
      unfold err
      rw [Finset.filter_insert, eq, show a' b = k from Function.update_self ..]
      by_cases h : k = i
      · rw [if_pos h, if_pos h, Finset.sum_insert (by simp [hb]), add_sub_assoc]
      · rw [if_neg h, if_neg h, zero_add]
    have mono (i : Fin n) : err v w s a i ≤ err v w (insert b s) a' i := by
      rw [step]
      exact le_add_of_nonneg_left (by split <;> linarith [hw b])
    refine ⟨a', fun i j => ?_⟩
    by_cases hi : k = i
    · subst i
      right
      rw [step, if_pos rfl]
      linarith [hk j (Finset.mem_univ _), mono j, hu b]
    rw [step, if_neg hi, zero_add]
    exact (ha i j).imp_right fun h => h.trans (add_le_add_left (mono j) 1)

private theorem lower (e c : Fin n → ℝ) (he : ∑ i, e i = 0)
    (hr : ∀ i j, e i ≤ 0 ∨ e i ≤ e j + 1)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 < e i → 1 ≤ c i)
    (hsize : n ≤ 3 ∨ ∑ i, c i ≤ 2) (j : Fin n) : -(2/3 : ℝ) ≤ e j := by
  by_contra! h
  have bound (i : Fin n) : e i ≤ 1/3 := by
    rcases hr i j with hi|hi <;> linarith
  rcases hsize with hn|hm
  · have hsum := Finset.single_le_sum (f := fun i => 1/3 - e i)
      (fun i _ => sub_nonneg.mpr (bound i)) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib, he, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith [show (n : ℝ) ≤ 3 by exact_mod_cast hn]
  · have bound' (i : Fin n) : e i ≤ c i / 3 := by
      rcases le_or_gt (e i) 0 with hi|hi
      · linarith [hc i]
      · linarith [bound i, hp i hi]
    have hsum := Finset.single_le_sum (f := fun i => c i / 3 - e i)
      (fun i _ => sub_nonneg.mpr (bound' i)) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib, he, ← Finset.sum_div] at hsum
    linarith [hc j]

private theorem upper (e : Fin n → ℝ) (he : ∑ i, e i = 0)
    (hr : ∀ i j, e i ≤ 0 ∨ e i ≤ e j + 1)
    (hn : n ≤ 3) (i : Fin n) : e i ≤ 2/3 := by
  by_contra! h
  have bound (j : Fin n) : 0 ≤ e j + 1/3 := by
    rcases hr i j with hj|hj <;> linarith
  have hsum := Finset.single_le_sum (f := fun j => e j + 1/3)
    (fun j _ => bound j) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith [show (n : ℝ) ≤ 3 by exact_mod_cast hn]

/-- With at most two items, a bin that contains two items contains them all.
If its excess exceeds 2/3, we can separate the items without creating a deficit
larger than 2/3 anywhere. -/
private theorem separate (hn : 3 < n) (hm : m ≤ 2) (v : Fin n → ℝ) (w : Fin m → ℝ)
    (hw : ∀ b, 0 < w b) (hu : ∀ b, w b ≤ 1) (a : Fin m → Fin n)
    (hl : ∀ k, -(2/3 : ℝ) ≤ err v w Finset.univ a k)
    (i : Fin n) (hi : 2/3 < err v w Finset.univ a i)
    (hc : 1 < (Finset.univ.filter fun b => a b = i).card) :
    ∃ a' : Fin m → Fin n, ∀ k, -(2/3 : ℝ) ≤ err v w Finset.univ a' k ∧
      (Finset.univ.filter fun b => a' b = k).card ≤ 1 := by
  have full : (Finset.univ.filter fun b => a b = i) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, _⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hc)
  have hn' : 1 < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne hn' i
  let a' := fun c => if c = b then j else i
  refine ⟨a', fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    have eq : (Finset.univ.filter fun c => a' c = i) = Finset.univ.erase b := by
      rw [← Finset.filter_ne']
      apply Finset.filter_congr
      intro c _
      by_cases h : c = b <;> simp [a', h, hji]
    constructor
    · unfold err at hi ⊢
      rw [full] at hi
      rw [eq]
      linarith [Finset.sum_erase_add Finset.univ w (Finset.mem_univ b), hu b]
    · rw [eq, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      omega
  · have empty : (Finset.univ.filter fun c => a c = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro c h
      rw [Finset.filter_eq_self.mp full c h]
      exact Ne.symm hk
    constructor
    · have old := hl k
      unfold err at old ⊢
      rw [empty, Finset.sum_empty] at old
      exact old.trans (sub_le_sub (Finset.sum_nonneg fun c _ => (hw c).le) le_rfl)
    · have sub : (Finset.univ.filter fun c => a' c = k) ⊆ {b} := by
        intro c h
        have eq := (Finset.mem_filter.mp h).2
        by_contra hc'
        simp only [Finset.mem_singleton] at hc'
        exact hk (eq.symm.trans (if_neg hc'))
      simpa using Finset.card_le_card sub

/-- The targets v are normalized fractional visits and w are the weights of
the central labels. A single assignment meets the lower bound everywhere
and the tighter upper bound in each bin receiving more than one label. -/
theorem assign (hn : 0 < n) (hsize : n ≤ 3 ∨ m ≤ 2)
    (v : Fin n → ℝ) (w : Fin m → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ b, 0 < w b) (hu : ∀ b, w b ≤ 1)
    (ht : ∑ i, v i = ∑ b, w b) :
    ∃ a : Fin m → Fin n, ∀ i,
      let s := Finset.univ.filter (fun b => a b = i)
      let z := ∑ b ∈ s, w b;
      -(2/3 : ℝ) ≤ z - v i ∧ z - v i ≤ 1 ∧ (z - v i ≤ 2/3 ∨ s.card ≤ 1) := by
  obtain ⟨a, hr⟩ := greedy hn v w hv hw hu Finset.univ
  let e := err v w Finset.univ a
  let c := fun i => ((Finset.univ.filter (fun b => a b = i)).card : ℝ)
  have he : ∑ i, e i = 0 := by
    unfold e err
    rw [Finset.sum_sub_distrib, Finset.sum_fiberwise, ht, sub_self]
  have hc : ∑ i, c i = m := by
    simpa [c] using Finset.sum_fiberwise Finset.univ a (fun _ => (1 : ℝ))
  have hp (i : Fin n) (hi : 0 < e i) : 1 ≤ c i := by
    apply Nat.one_le_cast.mpr
    by_contra! h
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    unfold e err at hi
    rw [empty, Finset.sum_empty] at hi
    linarith [hv i]
  have hl := lower e c he hr (fun i => by unfold c; positivity) hp
    (hsize.imp_right fun hm => by rw [hc]; exact_mod_cast hm)
  have core : ∃ a' : Fin m → Fin n, ∀ i, -(2/3 : ℝ) ≤ err v w Finset.univ a' i ∧
      (err v w Finset.univ a' i ≤ 2/3 ∨ (Finset.univ.filter fun b => a' b = i).card ≤ 1) := by
    by_cases h : n ≤ 3
    · exact ⟨a, fun i => ⟨hl i, Or.inl (upper e he hr h i)⟩⟩
    by_cases good : ∀ i, e i ≤ 2/3 ∨ (Finset.univ.filter fun b => a b = i).card ≤ 1
    · exact ⟨a, fun i => ⟨hl i, good i⟩⟩
    push Not at good
    obtain ⟨i, hi, hcard⟩ := good
    obtain ⟨a', ha'⟩ := separate (lt_of_not_ge h) (hsize.resolve_left h) v w hw hu a hl i hi hcard
    exact ⟨a', fun k => ⟨(ha' k).1, Or.inr (ha' k).2⟩⟩
  obtain ⟨a', ha'⟩ := core
  refine ⟨a', fun i => ⟨(ha' i).1, ?_, (ha' i).2⟩⟩
  rcases (ha' i).2 with h|h
  · exact h.trans (by norm_num)
  · let s := Finset.univ.filter fun b => a' b = i
    have bound : (∑ b ∈ s, w b) ≤ (s.card : ℝ) := by
      simpa using Finset.sum_le_sum (s := s) (fun b _ => hu b)
    exact (sub_le_self _ (hv i)).trans (bound.trans (Nat.cast_le_one.mpr h))

end Msverify.Apportion
