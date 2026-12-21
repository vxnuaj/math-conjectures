import Covering.Dirty

/-! The anchor incidence identity for arbitrary charges. The weights correct
for the bias toward words with many nonzero letters. -/
open Finset
noncomputable section
namespace Cube

def weight (q d h b j : ℕ) : ℝ :=
  if b ≤ j then (d.choose h : ℝ) * (q-1 : ℕ)^h / j.choose h else 0

def tail (q d l b : ℕ) := ∑ j ∈ range (d+1), if b ≤ j then size q d l j else 0

variable {q d l h j b : ℕ}

lemma weight_nn : 0 ≤ weight q d h b j := by
  unfold weight; split <;> positivity

lemma weight_one (q d j : ℕ) : weight q d 0 0 j = 1 := by simp [weight]

lemma weight_links (hb : h ≤ b) :
    (links d l h j : ℝ) * weight q d h b j =
      if b ≤ j then size q d l h else 0 := by
  unfold weight
  split
  next he =>
    have hp : (0:ℝ) < j.choose h := by exact_mod_cast Nat.choose_pos (hb.trans he)
    rw [size,links]
    push_cast
    field_simp
  simp

variable {I : Type} [Fintype I] [DecidableEq I] [NeZero q]
    {D : Finset I} {x : I → Fin q} {A : Cell I q}

lemma tail_card (D : Finset I) (x : I → Fin q) (l b : ℕ) :
    ((row D x l).filter fun P => b ≤ level D P).card = tail q D.card l b := by
  have ht : Set.MapsTo (level D)
      (↑((row D x l).filter fun P => b ≤ level D P) : Set (Cell I q)) ↑(range (D.card+1)) :=
    fun P hp => mem_range.mpr (Nat.lt_succ_of_le
      (le_trans (level_le (mem_filter.mp hp).1) (Nat.sub_le ..)))
  rw [card_eq_sum_card_fiberwise ht,tail]
  apply sum_congr rfl
  intro j _
  by_cases hj : b ≤ j
  · rw [if_pos hj,← part_card D x l]
    congr 1; ext P; simp only [mem_filter,mem_part]
    constructor
    · exact fun he => ⟨he.1.1,he.2⟩
    exact fun he => ⟨⟨he.1,he.2.symm ▸ hj⟩,he.2⟩
  rw [if_neg hj,card_eq_zero,eq_empty_iff_forall_notMem]
  intro P hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact hj (he ▸ (mem_filter.mp hp).2)

lemma tail_zero (q d l : ℕ) [NeZero q] : tail q d l 0 = number q d l := by
  have he := tail_card univ (fun _ : Fin d => (0 : Fin q)) l 0
  simpa [row_card] using he.symm

theorem incidence (D : Finset I) (x : I → Fin q) (l : ℕ) (hb : h ≤ b)
    (g : Cell I q → ℝ) :
    (∑ A ∈ part D x l h, ∑ P ∈ cont D A l,
      weight q D.card h b (level D P) * g P) =
    (size q D.card l h : ℝ) * ∑ P ∈ row D x l, if b ≤ level D P then g P else 0 := by
  let w := fun P => weight q D.card h b (level D P) * g P
  have e : ∀ A ∈ part D x l h, (∑ P ∈ cont D A l, w P) =
      ∑ P ∈ row D x l, if P ∈ cont D A l then w P else 0 := by
    intro A ha
    rw [← sum_filter]
    have he : (row D x l).filter (fun P => P ∈ cont D A l) = cont D A l := by
      ext P
      exact mem_filter.trans ⟨And.right,fun hp => ⟨cont_sub (mem_part.mp ha).1 hp,hp⟩⟩
    rw [he]
  rw [sum_congr rfl e,sum_comm,mul_sum]
  apply sum_congr rfl
  intro P hp
  rw [← sum_filter,sum_const,nsmul_eq_mul,links_card hp]
  unfold w
  rw [← mul_assoc,weight_links hb]
  split <;> simp

def testWeight (q d l h b : ℕ) [NeZero q] :=
  ∑ f ∈ layer (Fin (d-h)) q l, weight q d h b (h + (bottom f).card)

lemma mass_cont (ha : A ∈ part D x l h) (b : ℕ) :
    (∑ P ∈ cont D A l, weight q D.card h b (level D P)) = testWeight q D.card l h b := by
  have hc : (dirs D A).card = D.card-h := by rw [dirs_card,(mem_part.mp ha).2]
  obtain ⟨e,he⟩ := enumerate hc
  rw [testWeight,← cut_image hc he (read A),sum_image (cut_inj he ..)]
  exact sum_congr rfl fun P hp => by rw [cont_level he hp,(mem_part.mp ha).2]

theorem mass_eq (hb : h ≤ b) (ha : 0 < size q d l h) :
    testWeight q d l h b = (tail q d l b : ℝ) := by
  let D := (univ : Finset (Fin d))
  let x := fun _ : Fin d => (0 : Fin q)
  have hd : D.card = d := by simp [D]
  have hs : ∀ A ∈ part D x l h, (∑ P ∈ cont D A l,
      weight q D.card h b (level D P) * (1:ℝ)) = testWeight q D.card l h b := by
    intro A ha'
    simp only [mul_one]; exact mass_cont ha' b
  have he := incidence D x l hb (fun _ => 1)
  rw [sum_congr rfl hs,sum_const,nsmul_eq_mul,part_card,← sum_filter,sum_const,
    nsmul_eq_mul,tail_card,hd,mul_one] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne') he

end Cube
