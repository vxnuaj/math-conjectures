import FirstTight
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass.Discrete
variable {n : ℕ} {p q : Vec n → ℝ}

def convexNN (p q : Vec n → ℝ) : Prop :=
  ∀ i (G : ℝ → ℝ), ConvexOn ℝ Set.univ G → (∀ j : ℤ, 0 ≤ G j) →
    ∀ v, HasSum (fun x => G (x i) * p x) v →
      ∃ w ≤ v, HasSum (fun x => G (x i) * q x) w

/-- Full real-valued convex order. A real HasSum on the input forces one on the output. -/
def convexOrder (p q : Vec n → ℝ) : Prop :=
  ∀ i (G : ℝ → ℝ), ConvexOn ℝ Set.univ G →
    ∀ v, HasSum (fun x => G (x i) * p x) v →
      ∃ w ≤ v, HasSum (fun x => G (x i) * q x) w

theorem orderFatou {S : ℕ → Finset (Vec n)} {f g : ℕ → Vec n → ℝ}
    (hf : ∀ k, OnSet (S k) (f k)) (hg : ∀ k, OnSet (S k) (g k))
    (d : ∀ k x, f k x ≤ 2 * p x)
    (lim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (p x)))
    (lq : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (q x)))
    (ord : ∀ k, boxOrder (S k) (f k) (g k)) : convexNN p q := by
  intro i G cv nn v h
  let V (x : Vec n) := G (x i)
  have bd (k : ℕ) (x) : ‖V x * f k x‖ ≤ 2 * (V x * p x) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn _) ((hf k).nn x)),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (d k x) (nn _)
  have cl : Tendsto (fun k => ∑ x ∈ S k, V x * f k x) atTop (𝓝 v) := by
    have a : Tendsto (fun k => ∑' x, V x * f k x) atTop (𝓝 v) := by
      rw [← h.tsum_eq]
      exact tendsto_tsum_of_dominated_convergence (h.summable.mul_left 2)
        (fun x => (lim x).const_mul (V x)) (Eventually.of_forall bd)
    exact a.congr (fun k => tsum_eq_sum (fun x hx => by rw [(hf k).off _ hx,mul_zero]))
  exact seriesLimit (f := fun k x => V x * g k x)
    (fun k x => mul_nonneg (nn _) ((hg k).nn x))
    (fun k => ⟨_,ord k i G cv,hasSum_sum_of_ne_finset_zero
      (fun x hx => by rw [(hg k).off _ hx,mul_zero])⟩)
    (fun x => (lq x).const_mul (V x)) cl

theorem lowerClip (F : Vec n → ℝ) {v : ℝ}
    (h : HasSum (fun x => F x * p x) v) :
    (∀ t : ℝ, 0 ≤ t → Summable (fun x => max (F x) (-t) * p x)) ∧
    Tendsto (fun t : ℝ => ∑' x, max (F x) (-t) * p x) atTop (𝓝 v) := by
  have b (t : ℝ) (ht : 0 ≤ t) (x) : ‖max (F x) (-t) * p x‖ ≤ ‖F x * p x‖ := by
    simp only [Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases a : -t ≤ F x
    · rw [max_eq_left a]
    rw [max_eq_right (not_le.mp a).le,abs_of_nonpos (neg_nonpos.mpr ht)]
    linarith [not_le.mp a,neg_le_abs (F x)]
  refine ⟨fun t ht => Summable.of_norm_bounded h.summable.norm (b t ht),?_⟩
  rw [← h.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence h.summable.norm (fun x => ?_)
    ((eventually_ge_atTop (0:ℝ)).mono b)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (-F x)] with t ht
  rw [max_eq_left (show -t ≤ F x by linarith)]

theorem signOrder (hp : First p) (hq : First q) (e : convexNN p q) : convexOrder p q := by
  intro i F cv v h
  have sm : Summable (fun x => F (x i) * q x) := by
    obtain ⟨t,c,low,_⟩ := integerLower cv 0
    have sl (w : Vec n → ℝ) (hw : First w) :
        Summable (fun x => (t * x i + c) * w x) := by
      simp only [add_mul,mul_assoc]
      exact ((hw.coord i).mul_left _).add (hw.norm.summable.mul_left _)
    let G (z : ℝ) := F z - (t*z+c)
    have cc : ConcaveOn ℝ Set.univ (fun z : ℝ => t*z+c) := by
      refine ⟨convex_univ,fun x _ y _ a b _ _ h => ?_⟩
      simp only [smul_eq_mul]
      rw [show b = 1-a by linarith]
      exact le_of_eq (by ring)
    have gs : Summable (fun x => G (x i) * p x) := by
      simpa only [G,sub_mul] using h.summable.sub (sl p hp)
    obtain ⟨_,_,sq⟩ := e i G (cv.sub cc) (fun j => sub_nonneg.mpr (low j)) _ gs.hasSum
    simpa only [G,sub_mul,sub_add_cancel] using sq.summable.add (sl q hq)
  refine ⟨_,?_,sm.hasSum⟩
  obtain ⟨sh,lim⟩ := lowerClip (fun x => F (x i)) h
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  let G (z : ℝ) := max (F z) (-t) + t
  have gc : ConvexOn ℝ Set.univ G := (cv.sup (convexOn_const (-t) convex_univ)).add_const t
  have gn (j : ℤ) : 0 ≤ G j := by unfold G; linarith [le_max_right (F j) (-t)]
  have a := (sh t ht).hasSum.add (hp.norm.mul_left t)
  simp only [mul_one,← add_mul] at a
  obtain ⟨w,ub,ss⟩ := e i G gc gn _ a
  have b := hasSum_le (fun x => show F (x i) * q x + t * q x ≤ G (x i) * q x from by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left _ _) _) (hq.nn x))
    (sm.hasSum.add (hq.norm.mul_left t)) ss
  rw [mul_one] at b
  exact le_of_add_le_add_right (b.trans ub)

theorem orderMean (hp : First p) (e : convexOrder p q) : avg q = avg p := by
  funext i
  obtain ⟨v,hv,s⟩ := e i id (convexOn_id convex_univ) _ (hp.coord i).hasSum
  have c : ConvexOn ℝ Set.univ (fun z : ℝ => -z) := (concaveOn_id convex_univ).neg
  have h := (hp.coord i).hasSum.neg
  simp only [← neg_mul] at h
  obtain ⟨u,hu,t⟩ := e i _ c _ h
  have eq : -v = u := s.neg.unique (by simpa only [id,neg_mul] using t)
  exact s.tsum_eq.trans (le_antisymm hv (by unfold avg; linarith))

end Mass.Discrete
