import Covering.FlatPiece

/-! Exactly any positive number of points of nondifferentiability
for the exponential rate, using only two coarsest colorings. -/
open Real Finset
noncomputable section
namespace Covers.Product.Column
open Tilt

variable {M : TripleSystem Bool} {s t u a b : ℝ}

lemma branch (h : optimal M.G t a) : ∃ c, objective M.G t (M.f c) a = rate M.G t := by
  obtain ⟨ha,g,hg,he⟩ := h
  obtain ⟨c,hc⟩ := M.covers g hg
  exact ⟨c,le_antisymm ((sub_le_sub (log_le_log (Z_pos ..)
    (coarse_Z M.G hc ha.2)) le_rfl).trans he.le)
    ((rate_spec M.G t).2 _ (M.valid c) _ ha)⟩

lemma crosses {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hn : ¬optimal M.G t v)
    (ha : optimal M.G t a) (hb : optimal M.G t b) (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, spectrum M false x = spectrum M true x := by
  obtain ⟨c,hc⟩ := branch ha
  obtain ⟨d,hd⟩ := branch hb
  have ht (e : Bool) (h : objective M.G t (M.f e) a = rate M.G t)
      (h' : objective M.G t (M.f e) b = rate M.G t) : False :=
    hn (flat_all (M.valid e) h (flat_piece (M.valid e) ha.1 hb.1 hab h h') v hv)
  have hcd : c ≠ d := by rintro rfl; exact ht _ hc hd
  have h₁ : spectrum M c a < spectrum M d a := by
    by_contra! he
    exact ht _ (le_antisymm ((sub_le_sub (log_le_log (Z_pos ..) he) le_rfl).trans hc.le)
      ((rate_spec M.G t).2 _ (M.valid d) _ ha.1)) hd
  have h₂ : spectrum M d b < spectrum M c b := by
    by_contra! he
    exact ht _ hc (le_antisymm ((sub_le_sub (log_le_log (Z_pos ..) he) le_rfl).trans hd.le)
      ((rate_spec M.G t).2 _ (M.valid c) _ hb.1))
  have hcon (i) : Continuous (spectrum M i) := Z_cont _
  obtain ⟨x,hx,he⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (hcon c).continuousOn (hcon d).continuousOn h₁.le h₂.le
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,?_⟩
  · rintro rfl
    exact h₁.ne he
  · rintro rfl
    exact h₂.ne he.symm
  cases c <;> cases d
  · exact (hcd rfl).elim
  · exact he
  · exact he.symm
  · exact (hcd rfl).elim

lemma between_unique (hs : between M s u) (ht : between M t u) : s = t := by
  obtain ⟨a,b,ha,hb,hx,hy⟩ := hs
  obtain ⟨a',b',ha',hb',hx',hy'⟩ := ht
  rcases lt_trichotomy s t with h|h|h
  · exact ((ha'.trans hb).not_ge (hy.order hx' h)).elim
  · exact h
  exact ((ha.trans hb').not_ge (hy'.order hx h)).elim

variable {n : ℕ} {q : Fin n → ℚ} {v r : Fin n → ℝ}
theorem split.exhaustive (h : split M q v r) (hn : 0 < n) (t : ℝ) :
    ¬DifferentiableAt ℝ (rate M.G) t ↔ ∃ i, r i = t := by
  rw [← corner_iff]
  constructor
  · rintro ⟨⟨a,b,hab,ha,hb⟩,_⟩
    obtain ⟨hv,_,hnot,_⟩ := h.2.2 ⟨0,hn⟩
    obtain ⟨x,hx,he⟩ := crosses (Set.Ioo_subset_Icc_self hv) (hnot t) ha hb hab
    have h0 := h.1 x
    rw [he,sub_self,(cut q _).1,(cut q _).2,sub_zero] at h0
    have hp := (mul_eq_zero.mp h0.symm).resolve_left
      (sub_pos.mpr (X_lt (hx.2.trans_le hb.1.2))).ne'
    obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hp
    have hvx : x = v i := X_strict.injective
      ((by by_contra h; exact factor_ne _ i h hi : X x = q i).trans (h.2.2 i).2.1.symm)
    subst x
    exact ⟨i,between_unique (h.2.2 i).2.2.2.2.2 ⟨a,b,hx.1,hx.2,ha,hb⟩⟩
  rintro ⟨i,rfl⟩
  exact (h.2.2 i).2.2.2.2.1

theorem exact_corners (hn : 0 < n) :
    ∃ (M : TripleSystem Bool) (r : Fin n → ℝ), StrictMono r ∧
    (∀ i, r i ∈ Set.Ioo 0 (log (Fintype.card M.J)) ∧ corner M.G (r i)) ∧
    ∀ t, ¬DifferentiableAt ℝ (rate M.G) t ↔ ∃ i, r i = t := by
  let z (i : Fin (n+1)) := ((i.val:ℝ)+1)/((n:ℝ)+2)
  have hz : StrictMono z := by
    intro i j hij
    exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast Fin.lt_def.mp hij) _)
      (by positivity)
  have hi (i : Fin (n+1)) : z i ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨by unfold z; positivity,(div_lt_one (by positivity)).mpr ?_⟩
    have h : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    linarith
  obtain ⟨q,hq⟩ := interlace_exists z hz
  obtain ⟨M,u,r,hr⟩ := interlacing z q hz hi hq
  exact ⟨M,r,hr.2.1,fun i => ⟨(hr.2.2 i).2.2.2.1,(hr.2.2 i).2.2.2.2.1⟩,
    hr.exhaustive hn⟩

end Covers.Product.Column
