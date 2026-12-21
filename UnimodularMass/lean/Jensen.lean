import ActiveBox
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r} {w : Fin n → ℤ → ℝ}

theorem countPos (s : ∀ i, Site (w i) (l i) (u i))
    (ne : (fiber A (Icc l u) b).Nonempty) : 0 < count A l u w b :=
  sum_pos (fun _ hx => prod_pos fun i _ => (s i).pos _
    ((mem_Icc.mp (mem_filter.mp hx).1).1 i) ((mem_Icc.mp (mem_filter.mp hx).1).2 i)) ne

theorem shifted (tu : A.IsTotallyUnimodular) (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < count A l u w b ∧ ∃ a : Param r, ∀ y ∈ Y,
      count A l u w y * exp (a ⬝ᵥ (liftV y - liftV b)) ≤
        (2*√constant)^r * count A l u w b := by
  obtain ⟨L,U,hL,hU,c,e⟩ := active A l u b Y p pos norm mean ne
  have t (i) : Site (w i) (L i) (U i) :=
    ⟨fun k a d => (s i).pos k ((hL i).trans a) (d.trans (hU i)),
      fun k a d => (s i).lc k (lt_of_le_of_lt (hL i) a) (lt_of_lt_of_le d (hU i))⟩
  obtain ⟨_,a,_,_,_,_,_,_,_,_,pn,h⟩ := centerCount tu c t
  have le : count A L U w b ≤ count A l u w b :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc hL hU))
      fun x hx _ => prod_nonneg fun i _ => ((s i).pos _
        ((mem_Icc.mp (mem_filter.mp hx).1).1 i) ((mem_Icc.mp (mem_filter.mp hx).1).2 i)).le
  refine ⟨pn.trans_le le,a,fun y hy => ?_⟩
  have eq : count A L U w y = count A l u w y := by rw [count,e y hy,count]
  rw [← eq]
  exact (h y).trans (mul_le_mul_of_nonneg_left le (by positivity))

/-- Arbitrary real demand probabilities on their positive support. Site weights
are specified on their positive intervals, so exterior zeros need no logarithm. -/
theorem weightedJensen (tu : A.IsTotallyUnimodular) (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < count A l u w b ∧ exp (∑ y ∈ Y, log (count A l u w y) * p y) ≤
      (2*√constant)^r * count A l u w b := by
  obtain ⟨pn,a,h⟩ := shifted tu s Y p pos norm mean ne
  have cp : 0 < constant := by unfold constant; positivity
  refine ⟨pn,le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (by positivity)).le⟩
  have cancel : ∑ y ∈ Y, (a ⬝ᵥ (liftV y - liftV b)) * p y = 0 := by
    simp only [dotProduct,liftV,Pi.sub_apply,sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by
      rw [← mul_sum]; simp only [sub_mul,sum_sub_distrib,← mul_sum,mean,norm,mul_one,
        sub_self,mul_zero]
  have e (y) (hy : y ∈ Y) := mul_le_mul_of_nonneg_right
    (log_le_log (mul_pos (countPos s (ne y hy)) (exp_pos _)) (h y hy)) (pos _ hy).le
  have H := sum_le_sum (s := Y) (f := fun y => (log (count A l u w y) +
    a ⬝ᵥ (liftV y - liftV b)) * p y)
    (g := fun y => log ((2*√constant)^r * count A l u w b) * p y)
    (fun y hy => by
      have g := e y hy
      rw [log_mul (countPos s (ne y hy)).ne' (exp_pos _).ne',log_exp] at g
      exact g)
  rwa [← mul_sum,norm,mul_one,show (∑ y ∈ Y, (log (count A l u w y) +
    a ⬝ᵥ (liftV y - liftV b)) * p y) = ∑ y ∈ Y, log (count A l u w y) * p y by
      simp only [add_mul,sum_add_distrib,cancel,add_zero]] at H

theorem finiteJensen (tu : A.IsTotallyUnimodular) (l u : Vec n)
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < (fiber A (Icc l u) b).card ∧
    exp (∑ y ∈ Y, log ((fiber A (Icc l u) y).card:ℝ) * p y) ≤
      (2*√constant)^r * (fiber A (Icc l u) b).card := by
  have s (i : Fin n) : Site (fun _ => 1) (l i) (u i) :=
    ⟨by intros; norm_num,by intros; norm_num⟩
  simpa [count,wt] using weightedJensen tu (w := fun _ _ => 1) s Y p pos norm mean ne
end Mass.Counting
