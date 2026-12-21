import Ferrers.Glue
open Matrix Finset
noncomputable section
namespace Ferrers
variable {J X : Type} [Fintype J] [LinearOrder J] [Fintype X] [DecidableEq X]

omit [LinearOrder J] [Fintype X] in
theorem load_le (S : J → Finset X) {p q : J → ℝ} (h : ∀ a, p a ≤ q a) (i : X) :
    load S p i ≤ load S q i :=
  sum_le_sum fun a _ => by split <;> [exact h _;exact le_rfl]

theorem thin (G : Matrix X X ℝ) (hg : G.PosSemidef) (S : J → Finset X)
    (p q : J → ℝ) (hp : ∀ j, 0 ≤ p j) (le : ∀ a, p a ≤ q a)
    (ht : ∑ a, q a ≤ 1) (hb : ∀ i, load S q i < 1) :
    (stack q S G).det / vert S q ≤ (stack p S G).det / vert S p := by
  let t (s : Finset J) := fun j => if j ∈ s then q j else p j
  have h (s : Finset J) : (stack (t s) S G).det / vert S (t s) ≤
      (stack p S G).det / vert S p := by
    induction s using Finset.induction_on with
    | empty => simp [t]
    | @insert j s hj ih =>
      refine le_trans ?_ ih
      rcases (le j).eq_or_lt with he|lt
      · have e : t (insert j s) = t s := by
          funext k
          by_cases ne : k = j
          · subst k; simp [t,hj,he]
          · simp [t,ne]
        rw [e]
      have e : t (insert j s) = bump (t s) j (q j - p j) := by
        funext k
        by_cases ne : k = j
        · subst k; simp [bump,t,hj]
        · simp [bump,t,ne]
      have bound (k) : t (insert j s) k ≤ q k := by unfold t; split <;> [exact le_rfl;exact le k]
      rw [e] at bound ⊢
      exact bump_bound _ hg _ _ _ _ (sub_pos.mpr lt)
        (fun k => by unfold t; split <;> [exact (hp k).trans (le k);exact hp k])
        ((sum_le_sum fun a _ => bound a).trans ht)
        (fun i => (load_le S bound i).trans_lt (hb i))
  simpa [t] using h univ

def dual (a b : J) (p q : ℝ) := bump (bump (fun _ => 0) a p) b q

theorem dual_vert (S : J → Finset X) (a b : J) (p q s : ℝ) (hs : s*((1-p)*(1-q)) = p*q) :
    vert S (dual a b p q) =
    (1-p)^(S a).card * (1-q)^(S b).card * (1-s)^(S a ∩ S b).card := by
  have e (T : Finset X) (r : ℝ) : r^T.card = ∏ i, if i ∈ T then r else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [e,e,e,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [dual,load_bump,load_bump]
  by_cases ha : i ∈ S a <;> by_cases hb : i ∈ S b <;>
    simp [ha,hb,load]
  linarith only [hs]

theorem dual_formula (W : Matrix X X ℝ) (S : J → Finset X)
    (h : ∀ j, Free W (S j)) (a b : J) (p q s : ℝ) (hs : s*((1-p)*(1-q)) = p*q)
    (hp : ∀ j, 0 ≤ dual a b p q j) (hv : 0 < vert S (dual a b p q)) :
    (stack (dual a b p q) S (Wᴴ * W)).det / vert S (dual a b p q) =
      (∏ j, vol W (S j)) * (1 - s • overlap W (S a) (S b)).det := by
  rw [stack_factor W S h _ hp,dual,mix_bump,mix_bump,
    show mix (fun j => spanP W (S j)) (fun _ => 0) = 0 by simp [mix],zero_add,
    pair_det W (h a) (h b) p q s hs,← dual_vert S a b p q s hs]
  apply (div_eq_iff hv.ne').mpr
  ring

theorem gram_root (G : Matrix X X ℝ) (hg : G.PosSemidef) :
    ∃ W : Matrix X X ℝ, Wᴴ * W = G := by
  open scoped MatrixOrder in
    exact ⟨CFC.sqrt G, by rw [(CFC.sqrt_nonneg G).posSemidef.isHermitian.eq,
      ← sq,CFC.sq_sqrt G hg.nonneg]⟩

theorem prod_pair (d h : J → ℝ) (hd : ∀ j, 0 ≤ d j) (le : ∀ j, d j ≤ h j)
    {a b : J} (ne : a ≠ b) :
    (∏ j, d j) * (h a * h b) ≤ (∏ j, h j) * (d a * d b) := by
  have m : b ∈ univ.erase a := by simp [ne.symm]
  rw [← prod_erase_mul _ d (mem_univ a),← prod_erase_mul _ h (mem_univ a),
    ← prod_erase_mul _ d m,← prod_erase_mul _ h m]
  have hn (j) := (hd j).trans (le j)
  have h' := prod_le_prod (s := (univ.erase a).erase b) (fun j _ => hd j) (fun j _ => le j)
  have x := mul_le_mul_of_nonneg_right h'
    (mul_nonneg (mul_nonneg (hd a) (hd b)) (mul_nonneg (hn a) (hn b)))
  linarith only [x]
end Ferrers
