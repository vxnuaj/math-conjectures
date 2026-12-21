import EntropyDual
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Dual
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {B : Finset (Vec n)}
    {b : Vec r} {p : Vec n → ℝ}

theorem pushExp (A : Mat r n) (B : Finset (Vec n)) (p : Vec n → ℝ) (f : Vec r → ℝ) :
    ∑ y ∈ B.image A.mulVec, f y * pushed A B p y =
      ∑ x ∈ B, f (A *ᵥ x) * p x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := B) (t := B.image A.mulVec)
    (g := A.mulVec) (fun x hx => mem_image_of_mem _ hx) (fun x => f (A *ᵥ x)*p x))
  apply sum_congr rfl
  intro y _
  rw [pushed,mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

def demands (A : Mat r n) (B : Finset (Vec n)) (p : Vec n → ℝ) :=
  (B.image A.mulVec).filter (fun y => 0 < pushed A B p y)

theorem pushSupport (A : Mat r n) (hp : OnSet B p) (f : Vec r → ℝ) :
    ∑ y ∈ demands A B p, f y * pushed A B p y = ∑ x ∈ B, f (A *ᵥ x)*p x := by
  refine Eq.trans (sum_subset (filter_subset _ _) ?_) (pushExp A B p f)
  intro y hy h
  have z := le_of_not_gt fun e : 0 < pushed A B p y => h (mem_filter.mpr ⟨hy,e⟩)
  rw [le_antisymm z (sum_nonneg fun _ _ => hp.nn _),mul_zero]

theorem sumEnergy (A : Mat r n) (B : Finset (Vec n)) (p : Vec n → ℝ) :
    Hcond A B p = ∑ x ∈ B, p x * (log (pushed A B p (A *ᵥ x)) - log (p x)) := by
  have h := pushExp A B p (fun y => log (pushed A B p y))
  simp only [Hcond,Hfin,neg_mul,sum_neg_distrib,mul_sub,sum_sub_distrib]
  simp only [mul_comm _ (log _)]
  rw [← h]; ring

theorem pushMass (A : Mat r n) (hp : OnSet B p) (g : Vec n → ℝ) :
    ∑ x ∈ B, pushed A B p (A *ᵥ x) * g x =
      ∑ y ∈ demands A B p, (∑ x ∈ fiber A B y, g x) * pushed A B p y := by
  rw [pushSupport A hp]
  rw [← pushExp A B p (fun y => ∑ x ∈ fiber A B y, g x)]
  rw [← sum_fiberwise_of_maps_to (s := B) (t := B.image A.mulVec) (g := A.mulVec)
    (fun x hx => mem_image_of_mem _ hx) (fun x => pushed A B p (A *ᵥ x) * g x)]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2,mul_comm]

theorem cancelTilt (hp : OnSet B p) (mean : meanOutput A B p b) (a : Param r) :
    ∑ x ∈ B, p x * Counting.out A b a x = 0 := by
  simp only [Counting.out,liftV,Pi.sub_apply,dotProduct,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp only [mul_comm (p _) (_ * _)]
  simp only [mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,mean j, hp.norm, mul_one, sub_self,mul_zero]

theorem jointCost (hp : OnSet B p) (mean : meanOutput A B p b) (a : Param r)
    (g : Pot n) {Z : ℝ} (pos : 0 < Z)
    (bound : ∑ x ∈ B, pushed A B p (A *ᵥ x) * Counting.raw A (site g) b a x ≤ Z) :
    Hcond A B p ≤ E B p g + log Z := by
  let q (x) := pushed A B p (A *ᵥ x) * Counting.raw A (site g) b a x
  let S := B.filter fun x => 0 < p x
  have z (x) (hx : x ∉ S) (e : x ∈ B) : p x = 0 :=
    le_antisymm (le_of_not_gt fun h => hx (mem_filter.mpr ⟨e,h⟩)) (hp.nn _)
  have ps : ∑ x ∈ S, p x = 1 :=
    (sum_subset (filter_subset _ _) (fun x e hx => z x hx e)).trans hp.norm
  have py (x) : 0 ≤ pushed A B p (A *ᵥ x) := sum_nonneg fun _ _ => hp.nn _
  have py' (x) (hx : x ∈ S) : 0 < pushed A B p (A *ᵥ x) :=
    lt_of_lt_of_le (mem_filter.mp hx).2 (single_le_sum (fun i _ => hp.nn i)
      (mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩))
  have eq (x) : q x = pushed A B p (A *ᵥ x) * (exp (-V g x) * exp (Counting.out A b a x)) :=
    by simp only [q,Counting.raw,productSite]
  have qp (x) (hx : x ∈ S) : 0 < q x := by
    rw [eq]; exact mul_pos (py' x hx) (by positivity)
  have t := cost S p q Z (fun x hx => (mem_filter.mp hx).2) qp pos ps
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ =>
      show 0 ≤ q x by rw [eq]; exact mul_nonneg (py x) (by positivity))).trans bound)
  let f (x) := -(p x * (log (pushed A B p (A *ᵥ x)) - log (p x))) + V g x * p x -
    p x * Counting.out A b a x
  have e (x) (hx : x ∈ S) : p x * log (p x / q x) = f x := by
    rw [log_div (mem_filter.mp hx).2.ne' (qp x hx).ne',eq,log_mul (py' x hx).ne'
      (by positivity),log_mul (by positivity) (by positivity),log_exp,log_exp]
    unfold f; ring
  have off : ∑ x ∈ S, f x = ∑ x ∈ B, f x :=
    sum_subset (filter_subset _ _) fun x ex hx => by simp [f,z x hx ex]
  rw [sum_congr rfl e,off] at t
  simp only [f,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,cancelTilt hp mean] at t
  rw [sumEnergy,E]
  linarith

end Mass.Dual
