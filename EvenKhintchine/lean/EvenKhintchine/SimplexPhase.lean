import EvenKhintchine.SimplexCompare

noncomputable section
namespace EK.Simplex
open Real Set Filter Topology
variable {n : ℕ} {p q : ℝ}

/-- The switch is unique on the entire half-line p > 2. -/
def Switch (n : ℕ) (q : ℝ) :=
  2 < q ∧ (∀ p, 2 < p → p < q → vertexValue n p < pairValue p) ∧
  vertexValue n q = pairValue q ∧ (∀ p, q < p → pairValue p < vertexValue n p)

theorem switch_of_equal (hn : 3 ≤ n) (hq : 2 < q) (he : compareValue n q = 2) :
    Switch n q := by
  have hm {x y : ℝ} (h1 : 2 < x) (h2 : x < y) :=
    (compare_strict hn).secant_strict_mono (mem_univ (2:ℝ)) (mem_univ x)
      (mem_univ y) h1.ne' (h1.trans h2).ne' h2
  refine ⟨hq,?_,?_,?_⟩
  · intro p hp hpq
    have h := hm hp hpq
    rw [he,compare_two hn,sub_self,zero_div,div_lt_iff₀ (by linarith : 0 < p-2),zero_mul,
      compare_eq hn] at h
    exact sub_neg.mp (neg_of_mul_neg_right h (by positivity))
  · have h := compare_eq hn q
    rw [he,sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity))
  · intro p hp
    have h := hm hq hp
    rw [he,compare_two hn,sub_self,zero_div,lt_div_iff₀ (by linarith : 0 < p-2),zero_mul,
      compare_eq hn] at h
    exact sub_pos.mp (pos_of_mul_pos_right h (by positivity))

theorem switch_three : Switch 3 4 := by
  apply switch_of_equal (by decide) (by norm_num)
  norm_num [compareValue,base,tiny,rpow_two]

theorem vertex_large (hn : 7 ≤ n) (hp : 2 < p) :
    pairValue p < vertexValue n p := by
  have hn' : 3 ≤ n := by omega
  have hs := (compare_strict hn').lt_slope_of_hasDerivAt (mem_univ _) (mem_univ _)
    hp (compare_deriv hn')
  have h := (div_pos (scale_pos hn) (by positivity)).trans hs
  rw [slope_def_field,compare_two hn',lt_div_iff₀ (sub_pos.mpr hp),zero_mul,
    compare_eq hn'] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (by positivity))

theorem vertex_cubic (hn : 4 ≤ n) : pairValue 3 < vertexValue n 3 := by
  have hn' : 3 ≤ n := by omega
  rw [← path_zero (alpha n) (by norm_num : (2:ℝ)<3),← path_one hn']
  exact path_increase (alpha_mem hn') (by norm_num) le_rfl le_rfl zero_lt_one
    (fun _ ht => H_positive hn ht (by norm_num))

theorem switch_small (hn : 4 ≤ n) (hu : n ≤ 6) : ∃ q, q < 3 ∧ Switch n q := by
  have hn' : 3 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by positivity
  have hd := (compare_deriv hn').tendsto_slope_zero_right
  obtain ⟨t,ht,ht0,ht1⟩ := ((hd.eventually (gt_mem_nhds (div_neg_of_neg_of_pos
    (scale_neg hn' hu) hn0))).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  change 0 < t at ht0
  change t < 1 at ht1
  simp only [smul_eq_mul,compare_two hn'] at ht
  have h1 : compareValue n (2+t) < 2 := sub_neg.mp (neg_of_mul_neg_right ht (by positivity))
  have h2 : 2 < compareValue n 3 := by
    apply sub_pos.mp
    rw [compare_eq hn']
    exact mul_pos (by positivity) (sub_pos.mpr (vertex_cubic hn))
  obtain ⟨h3,h4,-⟩ := bases hn'
  have h5 := zero_lt_one.trans h3
  have hc : Continuous (compareValue n) := by
    unfold compareValue
    fun_prop (disch := positivity)
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (by linarith : 2+t ≤ 3) hc.continuousOn
    (show (2:ℝ) ∈ Icc _ _ from ⟨h1.le,h2.le⟩)
  exact ⟨q,lt_of_le_of_ne hq.2 (by rintro rfl;linarith),switch_of_equal hn'
    (by linarith [hq.1]) he⟩

theorem Switch.unique (h : Switch n p) (hq : 2 < q) (he : vertexValue n q = pairValue q) :
    q = p := by
  rcases lt_trichotomy q p with ht|ht|ht
  · exact ((h.2.1 q hq ht).ne he).elim
  · exact ht
  · exact ((h.2.2.2 q ht).ne' he).elim

end EK.Simplex
