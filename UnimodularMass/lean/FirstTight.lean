import InputSequence
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass.Discrete
variable {n : ℕ} {B : Finset (Vec n)} {p q u : Vec n → ℝ}

theorem coordBound (x : Vec n) (i : Fin n) : |(x i:ℝ)| ≤ size x :=
  single_le_sum (f := fun j => |(x j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem sizeBound (hp : First p) (d : ∀ x, u x ≤ 2*p x) (ord : boxOrder B u q) :
    ∑ x ∈ B, size x * q x ≤ 2 * ∑' x, size x * p x := by
  have H : ∑ x ∈ B, size x * q x ≤ ∑ x ∈ B, size x * u x := by
    simp only [size,sum_mul]
    rw [sum_comm,sum_comm (s := B)]
    have cv : ConvexOn ℝ Set.univ (fun z : ℝ => |z|) := convexOn_norm convex_univ
    exact sum_le_sum fun i _ => ord i _ cv
  refine H.trans ((sum_le_sum (g := fun x => 2 * (size x * p x)) (fun x _ => ?_)).trans ?_)
  · rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (d x) (sizeNN x)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hp.sizeSum.sum_le_tsum B (fun x _ => mul_nonneg (sizeNN x)
    (hp.nn x))) (by norm_num)

variable {S : ℕ → Finset (Vec n)} {g : ℕ → Vec n → ℝ} {M : ℝ}

theorem firstLimit (hg : ∀ k, OnSet (S k) (g k))
    (b : ∀ k, ∑ x ∈ S k, size x * g k x ≤ M)
    (lim : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (q x))) : First q := by
  have nn (k x) := (hg k).nn x
  have prob (k) := (probOfOnSet (hg k)).norm
  obtain ⟨P,hP,H⟩ := seriesLimit nn (fun k => ⟨1,le_rfl,prob k⟩) lim tendsto_const_nhds
  have qn (x) := ge_of_tendsto (lim x) (Eventually.of_forall fun k => nn k x)
  have e (R : ℝ) (hr : 0 < R) : R ≤ R * P + M := by
    let T : Finset (Vec n) := Icc (fun _ => ⌈-R⌉) (fun _ => ⌊R⌋)
    have high (x) (hx : x ∉ T) : R ≤ size x := by
      by_contra! lt
      apply hx
      apply Fintype.mem_piFinset.mpr
      intro i
      rw [mem_Icc,Int.ceil_le,Int.le_floor]
      exact abs_le.mp ((coordBound x i).trans lt.le)
    have c (k) : R ≤ R * ∑ x ∈ T, g k x + M := by
      let W (x) := if x ∈ T then g k x else 0
      have le : ∑ x ∈ S k, W x ≤ ∑ x ∈ T, g k x := by
        rw [show ∑ x ∈ S k, W x = ∑ x ∈ (S k).filter (· ∈ T), g k x from
          (sum_filter _ _).symm]
        exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
          (fun _ _ _ => nn _ _)
      have pt (x) (_hx : x ∈ S k) :
          R * g k x ≤ R * W x + size x * g k x := by
        by_cases hx : x ∈ T
        · simp only [W,if_pos hx]
          exact le_add_of_nonneg_right (mul_nonneg (sizeNN x) (nn _ _))
        simp only [W,if_neg hx,mul_zero,zero_add]
        exact mul_le_mul_of_nonneg_right (high x hx) (nn _ _)
      have a := sum_le_sum pt
      rw [← mul_sum,(hg k).norm,mul_one,sum_add_distrib,← mul_sum] at a
      exact a.trans (add_le_add (mul_le_mul_of_nonneg_left le hr.le) (b k))
    have upper := (H.summable.sum_le_tsum T fun x _ => qn x).trans H.tsum_eq.le
    exact (ge_of_tendsto (((tendsto_finsetSum T (fun x _ => lim x)).const_mul R).add_const M)
      (Eventually.of_forall c)).trans (by gcongr)
  have one : P = 1 := by
    by_contra h
    have d : 0 < 1-P := sub_pos.mpr (hP.lt_of_ne h)
    let R := (|M|+1)/(1-P)
    have a := e R (by unfold R; positivity)
    have E : R * (1-P) = _ := div_mul_cancel₀ _ d.ne'
    linarith [le_abs_self M]
  refine ⟨⟨qn,one ▸ H⟩,fun i => ?_⟩
  have bound (k) : ∃ v ≤ M, HasSum (fun x => size x * g k x) v :=
    ⟨_,b k,hasSum_sum_of_ne_finset_zero (fun x hx => by rw [(hg k).off x hx,mul_zero])⟩
  obtain ⟨_,_,sm⟩ := seriesLimit (fun k x => mul_nonneg (sizeNN x) (nn k x)) bound
    (fun x => (lim x).const_mul (size x)) tendsto_const_nhds
  apply Summable.of_norm_bounded sm.summable
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (qn x)]
  exact mul_le_mul_of_nonneg_right (coordBound x i) (qn x)

end Mass.Discrete
