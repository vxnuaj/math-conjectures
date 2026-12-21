import Ferrers.Kernel

noncomputable section
open Matrix Finset
namespace Ferrers.Law
variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (w : Law V)

def odds (i : I) (a b : V i) := w.p i a * w.p i b / ((1-w.p i a) * (1-w.p i b))

theorem pair_sum (i : I) {a b : V i} (ne : a ≠ b) : w.p i a + w.p i b ≤ 1 := by
  have h := sum_le_sum_of_subset_of_nonneg (s := ({a,b} : Finset (V i)))
    (subset_univ _) (fun c _ _ => (w.pos i c).le)
  simpa [ne] using h.trans (w.total i)

theorem bounds (i : I) {a b : V i} (ne : a ≠ b) :
    0 < w.odds i a b ∧ w.odds i a b ≤ 1 := by
  have h := w.pair_sum i ne
  have ha := w.pos i a
  have hb := w.pos i b
  have hd := mul_pos (show 0 < 1 - w.p i a by linarith) (show 0 < 1 - w.p i b by linarith)
  exact ⟨div_pos (mul_pos ha hb) hd, (div_le_one hd).mpr (by linarith)⟩

theorem minima [∀ i, Nontrivial (V i)] :
    ∃ x y : Point V, ∀ i, x i ≠ y i ∧ ∀ a b : V i, a ≠ b → w.odds i (x i) (y i) ≤ w.odds i a b := by
  have aux (i : I) : ∃ z : V i × V i, z.1 ≠ z.2 ∧
      ∀ a b : V i, a ≠ b → w.odds i z.1 z.2 ≤ w.odds i a b := by
    obtain ⟨a,b,ne⟩ := exists_pair_ne (V i)
    let s := univ.filter (fun z : V i × V i => z.1 ≠ z.2)
    obtain ⟨z,hz,h⟩ := exists_min_image s (fun z => w.odds i z.1 z.2)
      ⟨(a,b), by simp [s, ne]⟩
    exact ⟨z, (mem_filter.mp hz).2, fun c d e => h (c,d) (by simp [s,e])⟩
  choose z hz using aux
  exact ⟨fun i => (z i).1, fun i => (z i).2, hz⟩

def corr (i : I) (a b : V i) := if a = b then (1 : ℝ) else w.odds i a b

theorem corr_id (i : I) (a b : V i) :
    w.entry i a b * w.entry i b a = w.corr i a b * ((1-w.p i a) * (1-w.p i b)) := by
  by_cases ne : a = b
  · subst b; simp [corr]
  have h := w.pair_sum i ne
  have ha := w.pos i a
  have hb := w.pos i b
  have hd := mul_pos (show 0 < 1 - w.p i a by linarith) (show 0 < 1 - w.p i b by linarith)
  simp only [corr, entry, odds, if_neg ne, if_neg (Ne.symm ne), div_mul_cancel₀ _ hd.ne']
  linear_combination Real.sqrt (w.p i b) ^ 2 * Real.sq_sqrt ha.le +
    w.p i a * Real.sq_sqrt hb.le

def diagProd {J : Type} [Fintype J] (s : Finset I) (x : J → Point V) :=
  ∏ j, ∏ i ∈ s, (1-w.p i (x j i))

theorem two (s : Finset I) (x : Fin 2 → Point V) :
    (w.gram s x).det = (1 - ∏ i ∈ s, w.corr i (x 0 i) (x 1 i)) * w.diagProd s x := by
  rw [det_fin_two, diagonal, diagonal]
  simp only [gram, of_apply, diagProd, Fin.prod_univ_two]
  rw [← prod_mul_distrib (f := fun i => w.entry i (x 0 i) (x 1 i))
    (g := fun i => w.entry i (x 1 i) (x 0 i))]
  simp_rw [corr_id]
  rw [prod_mul_distrib (f := fun i => w.corr i (x 0 i) (x 1 i)), prod_mul_distrib]
  ring

/-- A uniform loss against the diagonal product, even without a code assumption. -/
theorem loss (s : Finset I) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hl : ∀ i (a b : V i), a ≠ b → g i ≤ w.odds i a b)
    {n : ℕ} (x : Fin (n+2) → Point V) :
    (w.gram s x).det ≤ (1 - ∏ i ∈ s, g i) * w.diagProd s x := by
  induction n with
  | zero =>
    rw [two]
    apply mul_le_mul_of_nonneg_right
    · refine sub_le_sub_left (prod_le_prod (fun i _ => (hg i).1) ?_) _
      intro i _
      unfold corr
      split
      · exact (hg i).2
      · exact hl _ _ _ (by assumption)
    · exact prod_nonneg fun j _ => (w.diagonal s x j) ▸
        (w.gram_psd s x).diag_nonneg (i := j)
  | succ n ih =>
    refine (peel _ (w.gram_psd s x)).trans ?_
    have h := mul_le_mul_of_nonneg_left (ih (x ∘ Fin.succ))
      ((w.gram_psd s x).diag_nonneg (i := 0))
    refine h.trans_eq ?_
    rw [diagonal, diagProd, diagProd, Fin.prod_univ_succ (n := n+2)]
    exact mul_left_comm _ _ _

end Ferrers.Law
