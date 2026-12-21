import Ferrers.Thin
open Matrix Finset
noncomputable section
namespace Ferrers
variable {J X : Type} [Fintype J] [LinearOrder J] [Fintype X] [DecidableEq X]

theorem stack_loss (S : J → Finset X) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ a, p a ≤ 1) (hl : ∀ i, load S p i < 1)
    (G : Matrix X X ℝ) (hg : G.PosSemidef) (H : J → ℝ) (hh : ∀ j, 0 < H j)
    (le : ∀ j, (cut G (S j)).det ≤ H j)
    {a b : J} (ne : a ≠ b) (s : ℝ) (hs : s*((1-p a)*(1-p b)) = p a*p b)
    (lo : 0 ≤ s) (hi : s ≤ 1) :
    (stack p S G).det / ((∏ j, H j) * vert S p) ≤ 1 - s *
    (1 - (cut G (S a ∪ S b)).det * (cut G (S a ∩ S b)).det / (H a * H b)) := by
  obtain ⟨W,rfl⟩ := gram_root G hg
  let d := fun j => vol W (S j)
  let y := vol W (S a ∪ S b) * vol W (S a ∩ S b)
  have nn (T : Finset X) : 0 ≤ vol W T := (hg.submatrix _).det_nonneg
  have yy : 0 ≤ y := mul_nonneg (nn _) (nn _)
  have hd (j) : 0 ≤ d j := nn _
  have hu : 0 < ∏ j, H j := prod_pos fun j _ => hh j
  have hab := mul_pos (hh a) (hh b)
  have ps := stack_psd _ hg S p hp ht
  by_cases z : (stack p S (Wᴴ * W)).det = 0
  · rw [z,zero_div]
    change 0 ≤ 1-s*(1-y/(H a * H b))
    linarith only [hi,mul_nonneg lo (div_nonneg yy hab.le)]
  have vd : 0 < ∏ j, d j := by
    have res := (ps.det_nonneg.lt_of_ne (Ne.symm z)).trans_le (stack_bound S p hp ht _ hg ps)
    exact pos_of_mul_pos_left res (vert_pos S p hl).le
  have fr (j) : Free W (S j) := by
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    exact fun e => vd.ne' (prod_eq_zero (mem_univ j) (show d j = 0 from e))
  let q := dual a b (p a) (p b)
  have hq (j) : 0 ≤ q j := by
    simp only [q,dual,bump,zero_add]
    exact add_nonneg (by split <;> [exact hp _;exact le_rfl])
      (by split <;> [exact hp _;exact le_rfl])
  have lp (j) : q j ≤ p j := by
    by_cases ja : j = a
    · subst j; simp [q,dual,bump,ne]
    by_cases jb : j = b
    · subst j; simp [q,dual,bump,ne.symm]
    simp [q,dual,bump,ja,jb,hp]
  have high := thin _ hg S q p hq lp ht hl
  have vq := vert_pos S q fun i => (load_le S lp i).trans_lt (hl i)
  rw [dual_formula W S fr a b _ _ s hs hq vq] at high
  let L := overlap W (S a) (S b)
  obtain ⟨l,r⟩ := compression (residual_proj W (fr a)
    (show S a ∩ S b ⊆ S a from inter_subset_left)) (proj_cut W (fr b)).1
  have ch : (1-s • L).det ≤ 1 - s * (1 - (1-L).det) := (spectral_chord _ l r).2 s lo hi
  have bound := high.trans (mul_le_mul_of_nonneg_left ch vd.le)
  have base := prod_le_prod (s := univ) (fun j _ => hd j) (fun j _ => le j)
  have pair := prod_pair d H hd le ne
  have ov : d a * d b * (1-L).det = y := overlap_eq W (fr a) (fr b)
  have endpt : (∏ j, d j) * (1-L).det ≤ (∏ j, H j) * (y / (H a * H b)) := by
    rw [← mul_div_assoc,le_div_iff₀ hab,← ov]
    linarith only [mul_le_mul_of_nonneg_right pair (show 0 ≤ (1-L).det from r.det_nonneg)]
  rw [mul_comm (∏ j, H j),← div_div,div_le_iff₀ hu]
  change _ ≤ (1 - s*(1-y/(H a * H b))) * _
  refine bound.trans ?_
  change (∏ j, d j) * (1 - s * (1 - (1-L).det)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left base (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left endpt lo]
end Ferrers
