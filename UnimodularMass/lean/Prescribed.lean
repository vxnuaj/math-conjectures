import SeriesJensen
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Counting
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r} {T : Finset (Vec n)}

def candidates (T : Finset (Vec n)) (p : Fin n → Law) : Set (Vec n → ℝ) :=
  Dual.laws T ∩ ⋂ i, {q | ∑ x ∈ T, Trunc.x (p i) (x i) * q x = 0}

theorem eligible {q : Vec n → ℝ} (h : Witness A p b q)
    (inc : ∀ x, A *ᵥ x = b → joint p x ≠ 0 → x ∈ T) :
    q ∈ candidates T p := by
  have off (x) (hx : x ∉ T) : q x = 0 := by
    by_contra e
    exact hx (inc x (Classical.byContradiction fun ne => e (h.onFiber _ ne)) fun z => e (h.ac _ z))
  refine ⟨⟨h.nonneg,off,?_⟩,Set.mem_iInter.mpr fun i => ?_⟩
  · exact (hasSum_sum_of_ne_finset_zero off).unique h.prob
  exact (hasSum_sum_of_ne_finset_zero (s := T)
    (f := fun x => Trunc.x (p i) (x i) * q x) fun x hx => by rw [off x hx,mul_zero]).unique
    (h.mean i)

theorem cancelAffine {q : Vec n → ℝ} (h : q ∈ candidates T p)
    (ac : ∀ x ∈ T, q x ≠ 0 → joint p x ≠ 0)
    {a : Param n} {G : ℝ} (lin : ∀ x ∈ T, joint p x ≠ 0 →
      log (joint p x) = (∑ i, a i * Trunc.x (p i) (x i)) - G) :
    ∑ x ∈ T, relative (q x) (joint p x) = G - Hfin T q := by
  have norm : ∑ x ∈ T, q x = 1 := (show OnSet T q from h.1).norm
  have e (x) (hx : x ∈ T) : relative (q x) (joint p x) =
      G * q x - (-q x * log (q x)) - (∑ i, a i * Trunc.x (p i) (x i)) * q x := by
    by_cases z : q x = 0
    · simp [relative,z]
    rw [relative,log_div z (ac _ hx z),lin x hx (ac _ hx z)]; ring
  rw [sum_congr rfl e,sum_sub_distrib,sum_sub_distrib,← mul_sum,norm,mul_one,Hfin]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm (s := T) (t := univ)]
  have E (i) : ∑ x ∈ T, Trunc.x (p i) (x i) * q x = 0 := Set.mem_iInter.mp h.2 i
  simp only [← mul_sum,E,mul_zero,sum_const_zero,sub_zero]

/-- Prescribed-mean comparison in the affine log-density parametrization.
The finite fiber may include points outside the product support, provided every
law of the prescribed means is forced to vanish there. -/
theorem prescribed (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (sub : ∀ x ∈ T, A *ᵥ x = b) (inc : ∀ x, A *ᵥ x = b → joint p x ≠ 0 → x ∈ T)
    (ac : ∀ q ∈ candidates T p, ∀ x ∈ T, q x ≠ 0 → joint p x ≠ 0)
    {a : Param n} {G : ℝ} (lin : ∀ x ∈ T, joint p x ≠ 0 →
      log (joint p x) = (∑ i, a i * Trunc.x (p i) (x i)) - G) :
    ∃ q ∈ candidates T p, IsMaxOn (Hfin T) (candidates T p) q ∧
      G - log (S A p).det/2 - r * log constant/2 ≤ Hfin T q ∧
      Hfin T q ≤ G - log (S A p).det/2 + r * log 2 := by
  obtain ⟨q,h,_,d,hs,_,hd⟩ := convexLocal tu p b hb
  have mem := eligible h inc
  have compact : IsCompact (candidates T p) := (Dual.compactLaws T).inter_right
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)
  have cont : Continuous (Hfin T) := by
    change Continuous (fun q : Vec n → ℝ => ∑ x ∈ T, negMulLog (q x))
    fun_prop
  obtain ⟨w,hw,m⟩ := compact.exists_isMaxOn ⟨q,mem⟩ cont.continuousOn
  have Q : OnSet T q := mem.1
  have W : OnSet T w := hw.1
  refine ⟨w,hw,m,?_,?_⟩
  · have eq : G - Hfin T q = d := by
      rw [← cancelAffine mem (ac q mem) lin]
      exact (hasSum_sum_of_ne_finset_zero (s := T)
        (f := fun x => relative (q x) (joint p x)) fun x hx => by
          simp [Q.off x hx,relative]).unique hs
    have e : Hfin T q ≤ Hfin T w := m mem
    unfold sharpCost at hd
    linarith
  let U := T.filter fun x => w x ≠ 0
  have onU (x) (hx : x ∈ U) : w x ≠ 0 := (mem_filter.mp hx).2
  have off (x) (hx : x ∈ T) (hu : x ∉ U) : w x = 0 := by
    by_contra e
    exact hu (mem_filter.mpr ⟨hx,e⟩)
  have sm : ∑ x ∈ U, w x = 1 :=
    (sum_subset (filter_subset _ _) off).trans W.norm
  have pm := massPositive tu hb
  have wt : ∑ x ∈ U, joint p x ≤ mass A p b := by
    let f := fun x => if A *ᵥ x = b then joint p x else 0
    have nnf (x) : 0 ≤ f x := by unfold f; split <;> simp [nn]
    have sf := (normalized p).summable.of_nonneg_of_le nnf
      (fun x => by unfold f; split <;> simp [nn])
    refine le_trans (le_of_eq ?_) (sf.sum_le_tsum U (fun x _ => nnf x))
    exact sum_congr rfl fun x hx => (if_pos (sub x (mem_filter.mp hx).1)).symm
  have t := cost U w (joint p) _ (fun x hx => (W.nn x).lt_of_ne (onU x hx).symm)
    (fun x hx => (nn p x).lt_of_ne (ac w hw x (mem_filter.mp hx).1 (onU x hx)).symm)
    pm sm wt
  have e : ∑ x ∈ U, w x * log (w x / joint p x) = G - Hfin T w := by
    rw [← cancelAffine hw (ac w hw) lin]
    exact sum_subset (filter_subset _ _) fun x hx hu => by simp [off x hx hu]
  rw [e] at t
  have g := log_le_log pm (upperSharp tu p b)
  have D := detPositive A p
  rw [log_div (by positivity) (by positivity),log_pow,log_sqrt D.le] at g
  linarith
end Mass.Counting
