import IntervalCounts
noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass.Discrete
variable {α β : Type} {p : α → ℝ} {B : Finset α}

structure Prob (p : α → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  norm : HasSum p 1

def entropy (p : α → ℝ) := ∑' x, negMulLog (p x)

def mapLaw (p : α → ℝ) (f : α → β) (y : β) := ∑' x : f ⁻¹' {y}, p x

theorem probOfOnSet (h : OnSet B p) : Prob p := by
  refine ⟨h.nn,?_⟩
  rw [← h.norm]
  exact hasSum_sum_of_ne_finset_zero h.off

theorem Prob.le (h : Prob p) (x : α) : p x ≤ 1 :=
  (h.norm.summable.le_tsum x (fun _ _ => h.nn _)).trans h.norm.tsum_eq.le

theorem Prob.project (h : Prob p) (f : α → β) : Prob (mapLaw p f) :=
  ⟨fun _ => tsum_nonneg (fun x => h.nn x),h.norm.tsum_fiberwise f⟩

theorem Prob.change (_hp : Prob p) (f : α → β) (g : β → ℝ) (y : β) :
    (∑' x : f ⁻¹' {y}, g (f x) * p x) = g y * mapLaw p f y := by
  rw [mapLaw,← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [show f x = y from x.property]

theorem Prob.projectSum (hp : Prob p) (f : α → β) (g : β → ℝ) {v : ℝ}
    (h : HasSum (fun x => g (f x) * p x) v) :
    HasSum (fun y => g y * mapLaw p f y) v := by
  simpa only [hp.change] using h.tsum_fiberwise f

theorem mapOnSet [DecidableEq β] (hp : OnSet B p) (f : α → β) :
    mapLaw p f = Info.push B p f := by
  funext y
  rw [mapLaw,_root_.tsum_subtype]
  change ∑' x, (f ⁻¹' {y} : Set α).indicator p x = _
  rw [tsum_eq_sum (s := B),Info.push,sum_filter]
  · apply sum_congr rfl
    intro x _
    by_cases h : f x = y <;> simp [Set.indicator,h]
  intro x hx
  simp [Set.indicator,hp.off x hx]

theorem entOnSet (hp : OnSet B p) : entropy p = Hfin B p := by
  rw [entropy,tsum_eq_sum (s := B) (fun x hx => by rw [hp.off x hx,negMulLog_zero])]
  rfl

variable {n r : ℕ} {P : Vec n → ℝ}

structure First (P : Vec n → ℝ) : Prop extends Prob P where
  coord : ∀ i, Summable (fun x => (x i : ℝ) * P x)

def avg (P : Vec n → ℝ) : Param n := fun i => ∑' x, (x i : ℝ) * P x

def inBox (P : Vec n → ℝ) (I : Fin n → Set ℤ) := ∀ x, P x ≠ 0 → ∀ i, x i ∈ I i

def size (x : Vec n) := ∑ i, |(x i:ℝ)|

theorem sizeNN (x : Vec n) : 0 ≤ size x := sum_nonneg fun _ _ => abs_nonneg _

theorem First.absCoord (h : First P) (i : Fin n) :
    Summable (fun x => |(x i:ℝ)| * P x) := by
  simpa only [abs_mul,abs_of_nonneg (h.nn _)] using (h.coord i).abs

theorem First.sizeSum (h : First P) : Summable (fun x => size x * P x) := by
  simp only [size,sum_mul]
  exact summable_sum (fun i _ => h.absCoord i)

theorem firstOfOnSet (h : OnSet B p) {X : α → Vec n} : First (mapLaw p X) := by
  rw [mapOnSet h X]
  have a := Info.pushLaw h X
  exact ⟨probOfOnSet a,fun _ => summable_of_ne_finset_zero (s := B.image X)
    (fun x hx => by rw [a.off _ hx,mul_zero])⟩

theorem finiteFirst {D : Finset (Vec n)} (h : OnSet D P) : First P :=
  ⟨probOfOnSet h,fun _ => summable_of_ne_finset_zero (s := D)
    (fun x hx => by rw [h.off _ hx,mul_zero])⟩

theorem First.imageMean (h : First P) (A : Mat r n) (j : Fin r) :
    HasSum (fun x => ((A *ᵥ x) j:ℝ) * P x) ((liftA A *ᵥ avg P) j) := by
  simp only [mulVec,dotProduct,liftA,map_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc]
  exact hasSum_sum (f := fun i x => (A j i:ℝ) * (x i * P x))
    (fun i _ => (h.coord i).hasSum.mul_left (A j i:ℝ))

theorem First.output (h : First P) (A : Mat r n) : First (mapLaw P A.mulVec) :=
  ⟨h.project _,fun j => (h.projectSum A.mulVec (fun y => y j) (h.imageMean A j)).summable⟩

theorem First.outputMean (h : First P) (A : Mat r n) :
    avg (mapLaw P A.mulVec) = liftA A *ᵥ avg P :=
  funext fun j => (h.projectSum A.mulVec (fun y => y j) (h.imageMean A j)).tsum_eq

end Mass.Discrete
