import IntervalDimension
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix Topology
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {I : Fin n → Set ℤ} {w : Fin n → ℤ → ℝ}

/-- Loss-parametric version of WeightedSeries.weightedSeries.
Transfer from arbitrary finite subboxes with no loss at infinity. -/
theorem transferBalance {a : ℝ} (box : ∀ i, (I i).OrdConnected)
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ub : uniformBalance A I b a)
    (Z : Vec r → ℝ) (center : HasSum (term A I w b) (Z b))
    (ne : ∀ y, 0 < p y → 0 < Z y ∧ HasSum (term A I w y) (Z y)) :
    0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
    ∀ v, HasSum (fun y => log (Z y)*p y) v →
      exp v ≤ exp a * Z b := by
  classical
  let K := exp a
  have kn : 0 ≤ K := by unfold K; positivity
  suffices B : 0 < K * Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v → exp v ≤ K * Z b from
    ⟨pos_of_mul_pos_right B.1 kn,B.2⟩
  apply signedTransfer p (fun y => log (Z y)) pos norm b mean
  intro T q sup tot m
  have tn : T.Nonempty := by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e] at tot
  let f := term A I w
  have nn (y x) : 0 ≤ f y x := by
    unfold f term
    split
    · rename_i h
      exact prod_nonneg fun i _ =>
        (s i (x i) (x i) (by simpa using h.1 i)).pos _ le_rfl le_rfl |>.le
    exact le_rfl
  let P (S : Finset (Vec n)) (y) := ∑ x ∈ S, f y x
  have lim (y) (hy : y ∈ T) : Tendsto (fun S => P S y) atTop (𝓝 (Z y)) :=
    (ne y (sup y hy).1).2
  have good : ∀ᶠ S in atTop, ∀ y ∈ T, 0 < P S y := (eventually_all_finset T).mpr
    fun y hy => (lim y hy).eventually_const_lt (ne y (sup y hy).1).1
  have conv : Tendsto (fun S => exp (∑ y ∈ T, log (P S y) * q y)) atTop
      (𝓝 (exp (∑ y ∈ T, log (Z y) * q y))) :=
    continuous_exp.continuousAt.tendsto.comp (tendsto_finsetSum T (fun y hy =>
      ((lim y hy).log (ne y (sup y hy).1).1.ne').mul_const (q y)))
  apply le_of_tendsto conv
  filter_upwards [good] with S hs
  let U := S.filter fun x => ∀ i, x i ∈ I i
  have small (y) : P S y = ∑ x ∈ fiber A U y, f y x := by
    refine (sum_subset ((filter_subset _ _).trans (filter_subset _ _)) ?_).symm
    intro x hx h
    exact if_neg (fun e : x ∈ points A I y =>
      h (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,e.1⟩,e.2⟩))
  have has (y) (hy : y ∈ T) : (fiber A U y).Nonempty := by
    by_contra e
    have z := hs y hy
    simp [small,not_nonempty_iff_eq_empty.mp e] at z
  obtain ⟨y,hy⟩ := tn
  have un := (has y hy).mono (filter_subset _ _)
  choose L hl low using fun i : Fin n => exists_min_image U (fun x => x i) un
  choose R hr high using fun i : Fin n => exists_max_image U (fun x => x i) un
  let l i := L i i
  let u i := R i i
  have inside (i) : Set.Icc (l i) (u i) ⊆ I i :=
    (box i).out ((mem_filter.mp (hl i)).2 i) ((mem_filter.mp (hr i)).2 i)
  have inc (a) : fiber A U a ⊆ fiber A (Icc l u) a :=
    filter_subset_filter _ (fun x hx => mem_Icc.mpr ⟨fun i => low i x hx,fun i => high i x hx⟩)
  have eq (a) : count A l u w a = ∑ x ∈ fiber A (Icc l u) a, f a x := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact (if_pos (show x ∈ points A I a from
      ⟨fun i => inside i ⟨(mem_Icc.mp h).1 i,(mem_Icc.mp h).2 i⟩,e⟩)).symm
  have upper : count A l u w b ≤ Z b := by
    rw [eq,← center.tsum_eq]
    exact Summable.sum_le_tsum _ (fun x _ => nn _ _) center.summable
  have lower (a) : P S a ≤ count A l u w a := by
    rw [small,eq]
    exact sum_le_sum_of_subset_of_nonneg (inc a) fun x _ _ => nn a x
  have h := weightedOfBalance (ub _ _ inside) (fun i => s i _ _ (inside i))
    T q (fun a ha => (sup a ha).2) tot m (fun a ha => (has _ ha).mono (inc _))
  exact le_trans (exp_le_exp.mpr (sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_right (log_le_log (hs a ha) (lower a)) (sup a ha).2.le))
    (h.2.trans (mul_le_mul_of_nonneg_left upper kn))

theorem intervalOfBalance {a : ℝ} (box : ∀ i, (I i).OrdConnected)
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ub : uniformBalance A I b a)
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ Summable (term A I w y)) :
    ∃ Z : Vec r → ℝ, (∀ y, HasSum (term A I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v →
        exp v ≤ exp a * Z b := by
  have ex : ∃ y, 0 < p y := by
    by_contra! neg
    have h : p = 0 := funext fun y => le_antisymm (neg y) (pos y)
    have e := norm.tsum_eq
    simp [h] at e
  obtain ⟨a,ha⟩ := ex
  have sm := transferWeight box s (ne a ha).2 (ne a ha).1
  refine ⟨fun y => ∑' x, term A I w y x,fun y => (sm y).hasSum,
    transferBalance box s p pos norm b mean ub _ (sm b).hasSum (fun y hy => ⟨?_,(sm y).hasSum⟩)⟩
  obtain ⟨x,hx⟩ := (ne _ hy).1
  refine lt_of_lt_of_le ?_ ((sm y).le_tsum x (fun i _ => termNN s _ _))
  rw [term,if_pos hx]
  exact sitePositive s hx.1

theorem intervalDimJensen (box : ∀ i, (I i).OrdConnected)
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (hi : intervalIntegral A I b)
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ Summable (term A I w y)) :
    ∃ Z : Vec r → ℝ, (∀ y, HasSum (term A I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v →
        exp v ≤ 2^(intervalDim A I b - 1) * Z b := by
  rw [← expDimLoss]
  exact intervalOfBalance box s p pos norm b mean (uniformDim hi) ne

theorem intervalCombined (box : ∀ i, (I i).OrdConnected)
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (tu : A.IsTotallyUnimodular)
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ Summable (term A I w y)) :
    ∃ Z : Vec r → ℝ, (∀ y, HasSum (term A I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v →
        exp v ≤ min ((2*√constant)^(liftA A).rank) (2^(intervalDim A I b - 1)) * Z b := by
  rw [← expCombined]
  exact intervalOfBalance box s p pos norm b mean (uniformCombined tu) ne

end Mass.Counting
