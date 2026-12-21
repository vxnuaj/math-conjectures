import Duality
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Dual
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {B T : Finset (Vec n)}
    {b : Vec r} {p : Vec n → ℝ} {a : ℝ}

theorem force (h : ∀ g ∈ cone n, ∃ q ∈ laws (fiber A B b),
    loss (fiber A B b) B p q g ≤ a - Hcond A B p) : balanceAt A B b p a := by
  obtain ⟨q,hq,m⟩ := dual h
  let T := fiber A B b
  change OnSet T q at hq
  have eq (f : Vec n → ℝ) (z : ∀ x, q x = 0 → f x = 0) :
      ∑ x ∈ T, f x = ∑ x ∈ B, f x :=
    sum_subset (filter_subset _ _) fun x _ hx => z x (hq.off x hx)
  refine ⟨q,⟨hq.nn,fun x hx => hq.off x (fun e => hx (mem_filter.mp e).1),
    (eq _ (fun _ e => e)).symm.trans hq.norm⟩,fun x hx =>
    hq.off x (fun e => hx (mem_filter.mp e).2),?_,?_⟩
  · intro i f hf
    let L := ∑ x ∈ T, f (x i)*q x
    let R := ∑ x ∈ B, f (x i)*p x
    rw [← eq _ (fun _ e => by simp [e])]
    change L ≤ R
    by_contra! lt
    let t := (|a - Hcond A B p + Hfin T q| + 1)/(L-R)
    have tp : 0 ≤ t := div_nonneg (by positivity) (sub_pos.mpr lt).le
    let g : Pot n := fun j => if j=i then t • f else 0
    have hg : g ∈ cone n := by
      intro j; unfold g; split
      · exact hf.smul tp
      · exact convexOn_const _ convex_univ
    have v (x) : V g x = t * f (x i) := by
      unfold V
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [g]
      intro j _ ne; simp [g,ne]
    have H := m g hg
    simp only [loss,E,v,mul_assoc,← mul_sum] at H
    change -Hfin T q + t * L - t * R ≤ _ at H
    have e : t * (L-R) = |a - Hcond A B p + Hfin T q| + 1 :=
      div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    linarith [le_abs_self (a - Hcond A B p + Hfin T q)]
  · have H := m 0 (fun _ => convexOn_const _ convex_univ)
    simp [loss,E,V] at H
    rw [Hfin,← eq _ (fun _ e => by simp [e])]
    unfold Hfin at H
    unfold T
    linarith

def site (g : Pot n) (i : Fin n) (k : ℤ) := exp (-g i k)

theorem siteOk {g : Pot n} (hg : g ∈ cone n) (l u : Vec n) (i : Fin n) :
    Site (site g i) (l i) (u i) := by
  refine ⟨fun _ _ _ => exp_pos _,fun k _ _ => ?_⟩
  have e := (hg i).2 (Set.mem_univ ((k:ℝ)-1)) (Set.mem_univ ((k:ℝ)+1))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*(k-1)+(1/2:ℝ)*(k+1) = k by ring] at e
  rw [site,site,site,← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

theorem productSite (g : Pot n) (x : Vec n) : wt (site g) x = exp (-V g x) := by
  rw [wt,V,← sum_neg_distrib,exp_sum]; rfl

theorem gibbs (g : Pot n) (h : 0 < count A l u (site g) b) :
    ∃ q ∈ laws (fiber A (Icc l u) b), -Hfin (fiber A (Icc l u) b) q +
      E (fiber A (Icc l u) b) q g = -log (count A l u (site g) b) := by
  let T := fiber A (Icc l u) b
  let Z := count A l u (site g) b
  let q (x) := if x ∈ T then exp (-V g x) / Z else 0
  have good (x) (hx : x ∈ T) : q x = exp (-V g x) / Z := if_pos hx
  have s : ∑ x ∈ T, q x = 1 := by
    rw [sum_congr rfl good,← sum_div]
    simp_rw [← productSite]
    exact div_self h.ne'
  refine ⟨q,⟨fun x => ?_,fun x hx => if_neg hx,s⟩,?_⟩
  · unfold q; split
    · exact div_nonneg (exp_pos _).le h.le
    exact le_rfl
  have e (x) (hx : x ∈ T) : -(-q x * log (q x)) + V g x * q x = -log Z * q x := by
    rw [good x hx,log_div (exp_pos _).ne' h.ne',log_exp]
    ring
  change -(∑ x ∈ T, -q x * log (q x)) + (∑ x ∈ T, V g x * q x) = -log Z
  rw [← sum_neg_distrib,← sum_add_distrib,sum_congr rfl e,← mul_sum,s,mul_one]
end Mass.Dual
