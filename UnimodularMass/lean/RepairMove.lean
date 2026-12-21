import RepairPath
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
open Filter
open scoped Topology
variable [DecidableEq I] {X Y D : Board J I} {a b : I} {p s ε : ℝ}

def move (X D : Board J I) (p ε : ℝ) := X + (ε/p) • D

theorem Path.rev (d : Path X Y a b D) : Path Y X b a (-D) := by
  constructor
  · exact fun j i h => d.lose _ _ (neg_pos.mp h)
  · exact fun j i h => d.gain _ _ (neg_lt_zero.mp h)
  · intro j
    rw [show col (-D) j = -col D j from sum_neg_distrib (s := univ) (D j),d.same,neg_zero]
  intro i
  rw [show row (-D) i = -row D i from sum_neg_distrib (s := univ) (fun j => D j i),d.flow,jump,jump,neg_sub]

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem entry (X D : Board J I) (p ε : ℝ) (j : J) (i : I) :
    move X D p ε j i = X j i + ε/p*D j i := rfl

theorem moveCol (d : Path X Y a b D) (p ε : ℝ) (j : J) :
    col (move X D p ε) j = col X j := by
  simp only [col,entry,sum_add_distrib,← mul_sum,show ∑ i, D j i = 0 from d.same j,mul_zero,add_zero]

theorem moveRow (d : Path X Y a b D) (p ε : ℝ) (i : I) :
    row (move X D p ε) i = row X i + ε/p*jump a b i := by
  simp only [row,entry,sum_add_distrib,← mul_sum,show ∑ j, D j i = _ from d.flow i]

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem conservation (X Y D : Board J I) (hp : 0 < p) (hs : 0 < s)
    (ε : ℝ) (j : J) (i : I) :
    p * move X D p ε j i + s * move Y (-D) s ε j i = p * X j i + s * Y j i := by
  simp only [entry,Pi.neg_apply]
  field_simp
  ring

theorem smallStep (d : Path X Y a b D) (hp : 0 < p)
    (hx : X ∈ Set.Icc 0 1) (hy : Y ∈ Set.Icc 0 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), move X D p ε ∈ Set.Icc 0 1 := by
  have eq : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j i,
      (0:ℝ) ≤ move X D p ε j i ∧ move X D p ε j i ≤ 1 := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro i
    have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    have c : Tendsto (fun ε => X j i + ε/p*D j i) (𝓝[>] (0:ℝ)) (𝓝 (X j i)) := by
      have t : Continuous (fun ε => X j i + ε/p*D j i) := by fun_prop
      simpa using (t.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have l : 0 ≤ X j i := hx.1 j i
    have r : X j i ≤ 1 := hx.2 j i
    rcases lt_trichotomy (D j i) 0 with e|e|e
    · filter_upwards [pos,c.eventually (eventually_gt_nhds
        ((show 0 ≤ Y j i from hy.1 j i).trans_lt (d.lose j i e)))] with ε he hl
      exact ⟨hl.le,(add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg he.le hp.le) e.le)).trans r⟩
    · simp only [entry,e,mul_zero,add_zero]
      exact Eventually.of_forall fun _ => ⟨l,r⟩
    · filter_upwards [pos,c.eventually (eventually_lt_nhds
        ((d.gain j i e).trans_le (show Y j i ≤ 1 from hy.2 j i)))] with ε he hr
      exact ⟨l.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg he.le hp.le) e.le)),hr.le⟩
  exact eq.mono fun _ e => ⟨fun j i => (e j i).1,fun j i => (e j i).2⟩

omit [DecidableEq I] in
theorem lengthNeg (D : Board J I) : length (-D) = length D := by simp [length]

omit [DecidableEq I] in
theorem moveCost (X D A : Board J I) (hp : 0 < p) (he : 0 < ε) :
    p*length (move X D p ε - A) ≤ p*length (X-A) + ε*length D := by
  have e : length ((ε/p) • D) = ε/p*length D := by
    simp only [length,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos he hp),mul_sum]
  rw [move,add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left (lengthAdd _ _) hp.le).trans ?_
  rw [e,mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']
end Mass.Repair
