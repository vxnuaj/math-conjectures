import ReplicaFeasible

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n k r : ℕ} {l u : Vec n} {p : Fin n → Law} {A : Mat r n}
  {b : Vec r} {a : Param n} {h : SupportBox p l u} {q : Sheet n k → ℝ}

/-- The minimum is defined over arbitrary laws on the entire product support. -/
def D (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (k : ℕ) :=
  sInf {d | ∃ q : Sheet n k → ℝ, Feasible A p l u b q ∧ kl A p l u b q = d}

theorem product (h : SupportBox p l u) (k : ℕ) : OnSet (sheetBox k l u) (base p) := by
  constructor
  · exact fun _ => prod_nonneg fun i _ => prod_nonneg fun _ _ => (p i).nonneg _
  · intro x hx
    rw [mem] at hx
    push Not at hx
    obtain ⟨i,j,hx⟩ := hx
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (h.outside i _ hx))
  · simpa only [one_mul,(box h k).norm] using project h k (fun _ => 1)

theorem identity (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : MinTilt h A b k a) (f : Feasible A p l u b q) :
    kl A p l u b q =
      -log (Z h A b k a) + ∑ x ∈ pool A k l u b, divergenceTerm (q x) (law h A b k a x) := by
  have F := feasible tu hb m
  let γ := -log (Z h A b k a) - a ⬝ᵥ ((k:ℝ) • means p)
  have e := affineSum f γ a
  rw [show γ + a ⬝ᵥ ((k:ℝ) • means p) = -log (Z h A b k a) from sub_add_cancel _ _] at e
  simp only [divergenceTerm,sum_sub_distrib,sum_add_distrib,f.norm,F.norm,add_sub_cancel_right]
  rw [← e,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases z : q x = 0
  · simp [relative,z]
  have y := (basePos h (mem_filter.mp hx).1).ne'
  have w := (lawPos tu hb h a hx).ne'
  rw [relative,relative,log_div z y,log_div z w,affine tu hb h a hx,
      log_mul y (exp_pos _).ne',log_exp]
  unfold γ
  ring

theorem value (tu : A.IsTotallyUnimodular) (hb : Central A p b) (m : MinTilt h A b k a) :
    kl A p l u b (law h A b k a) = -log (Z h A b k a) := by
  rw [identity tu hb m (feasible tu hb m),sum_eq_zero,add_zero]
  exact fun x hx => by simp [divergenceTerm,relative,div_self (lawPos tu hb h a hx).ne']

theorem compare (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : MinTilt h A b k a) (f : Feasible A p l u b q) :
    -log (Z h A b k a) ≤ kl A p l u b q := by
  rw [identity tu hb m f]
  exact le_add_of_nonneg_right (sum_nonneg fun x hx =>
    divergenceNN (f.nn _) (lawPos tu hb h a hx).le (fun z => ((lawPos tu hb h a hx).ne' z).elim))

theorem unique (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : MinTilt h A b k a) (f : Feasible A p l u b q)
    (v : kl A p l u b q = -log (Z h A b k a)) : q = law h A b k a := by
  have E := identity tu hb m f
  rw [v,eq_comm,add_eq_left] at E
  have z := (sum_eq_zero_iff_of_nonneg (fun x (hx : x ∈ pool A k l u b) =>
    divergenceNN (f.nn x) (lawPos tu hb h a hx).le (fun w => ((lawPos tu hb h a hx).ne' w).elim))).mp E
  funext x
  by_cases hx : x ∈ pool A k l u b
  · by_contra ne
    have w := lawPos tu hb h a hx
    have lt := Rays.strictPoint (f.nn x) w.le (fun _ => w.ne') ne
    have zero := z x hx
    by_cases t : q x = 0
    · simp [divergenceTerm,relative,t,w.ne'] at zero
    rw [divergenceTerm,relative,log_div t w.ne'] at zero
    unfold negMulLog at lt
    linarith
  rw [f.off x hx,(feasible tu hb m).off x hx]

theorem optimum (tu : A.IsTotallyUnimodular) (hb : Central A p b) (m : MinTilt h A b k a) :
    D A p l u b k = -log (Z h A b k a) := by
  exact IsLeast.csInf_eq (s := {d | ∃ q : Sheet n k → ℝ, Feasible A p l u b q ∧ kl A p l u b q = d})
    ⟨⟨_,feasible tu hb m,value tu hb m⟩, by
      rintro d ⟨q,f,rfl⟩
      exact compare tu hb m f⟩

end Mass.Replicas
