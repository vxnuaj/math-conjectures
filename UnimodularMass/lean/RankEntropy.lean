import Conditional

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r} {p : Vec n → ℝ}

open Dual in
theorem rowEntropy (tu : A.IsTotallyUnimodular) (hp : OnSet (Icc l u) p)
    (mean : meanOutput A (Icc l u) p b) :
    balanceAt A (Icc l u) b p (r * log (2*√constant)) := by
  let B := Icc l u
  let Y := demands A B p
  let P := pushed A B p
  have ps (y) (hy : y ∈ Y) : 0 < P y := (mem_filter.mp hy).2
  have norm : ∑ y ∈ Y, P y = 1 := by
    simpa only [one_mul] using (pushSupport A hp (fun _ => 1)).trans (by
      simp only [one_mul,hp.norm] : (∑ x ∈ Icc l u, (1:ℝ)*p x) = 1)
  have m (j) : ∑ y ∈ Y, (y j:ℝ)*P y = (b j:ℝ) :=
    (pushSupport A hp (fun y => (y j:ℝ))).trans (mean j)
  have ne (y) (hy : y ∈ Y) : (fiber A B y).Nonempty := by
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_filter.mp hy).1
    exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  apply force
  intro g hg
  obtain ⟨pn,a,h⟩ := Counting.shifted tu (siteOk hg l u) Y P ps norm m ne
  let Z := (2*√constant)^r * count A l u (site g) b
  have cp : 0 < constant := by unfold constant; positivity
  have zp : 0 < Z := by unfold Z; positivity
  have e : ∑ x ∈ B, P (A *ᵥ x) * Counting.raw A (site g) b a x ≤ Z := by
    rw [pushMass A hp]
    refine le_trans (sum_le_sum (g := fun y => Z * P y) ?_) ?_
    · intro y hy
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (h y hy)) (ps y hy).le
      rw [count,sum_mul]
      exact sum_congr rfl fun x hx => by rw [Counting.raw,Counting.out,(mem_filter.mp hx).2]
    · rw [← mul_sum,norm,mul_one]
  obtain ⟨q,hq,E⟩ := gibbs g pn
  have t := jointCost hp mean a g zp e
  unfold Z at t
  rw [log_mul (by positivity) pn.ne',log_pow] at t
  refine ⟨q,hq,?_⟩
  rw [loss,E]
  linarith

theorem selectRows (A : Mat r n) :
    ∃ f : Fin (liftA A).rank → Fin r, ∀ x z : Vec n,
      (A.submatrix f id) *ᵥ x = (A.submatrix f id) *ᵥ z ↔ A *ᵥ x = A *ᵥ z := by
  classical
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent ℝ (Set.range (liftA A).row)
  have hs : s.Finite := (Set.finite_range _).subset sub
  letI := hs.fintype
  have e : Fintype.card s = (liftA A).rank := by
    rw [rank_eq_finrank_span_row,← sp,← finrank_span_eq_card li,Subtype.range_coe]
  let g := Fintype.equivFinOfCardEq e
  choose ix hix using fun v : s => Set.mem_range.mp (sub v.property)
  let f := ix ∘ g.symm
  refine ⟨f,fun x z => ⟨fun eq => ?_,fun h => funext fun i => congrFun h (f i)⟩⟩
  have t (v : Param n) (h : v ∈ Submodule.span ℝ s) : v ⬝ᵥ liftV x = v ⬝ᵥ liftV z := by
    induction h using Submodule.span_induction with
    | mem y hy =>
      let v : s := ⟨y,hy⟩
      have a : (A *ᵥ x) (ix v) = (A *ᵥ z) (ix v) := by
        change (fun i => (A *ᵥ x) (ix (g.symm i))) = (fun i => (A *ᵥ z) (ix (g.symm i))) at eq
        simpa using congrFun eq (g v)
      change v.val ⬝ᵥ _ = v.val ⬝ᵥ _
      rw [← hix v]
      change (liftA A *ᵥ liftV x) (ix v) = (liftA A *ᵥ liftV z) (ix v)
      rw [liftAction,liftAction]; simp only [liftV,a]
    | zero => simp
    | add a b _ _ h k => rw [add_dotProduct,add_dotProduct,h,k]
    | smul a b _ h => rw [smul_dotProduct,smul_dotProduct,h]
  apply liftInjective
  rw [← liftAction,← liftAction]
  exact funext fun i => t ((liftA A).row i)
    (by rw [sp]; exact Submodule.subset_span (Set.mem_range_self _))

theorem rankEntropy (tu : A.IsTotallyUnimodular) (hp : OnSet (Icc l u) p)
    (mean : meanOutput A (Icc l u) p b) : balanceAt A (Icc l u) b p (rankCost A) := by
  obtain ⟨f,h⟩ := selectRows A
  let M := A.submatrix f id
  let B := Icc l u
  have m : meanOutput M B p (b ∘ f) := fun i => mean (f i)
  have eq (x) : pushed M B p (M *ᵥ x) = pushed A B p (A *ᵥ x) := by
    simp only [pushed,fiber,M,h]
  have cond : Hcond M B p = Hcond A B p := by rw [Dual.sumEnergy,Dual.sumEnergy]; simp_rw [eq]
  obtain ⟨q,pq,z,cx,v⟩ := rowEntropy (tu.submatrix f id) hp m
  obtain ⟨q',pq',z',_⟩ := rowEntropy tu hp mean
  have ne : ∃ x, A *ᵥ x = b := by
    by_contra! empty
    have e := pq'.norm
    simp only [fun x => z' x (empty x),sum_const_zero,zero_ne_one] at e
  obtain ⟨x,hx⟩ := ne
  refine ⟨q,pq,fun y hy => z y (fun e => hy ?_),cx,?_⟩
  · exact ((h y x).mp (e.trans (funext fun i => congrFun hx.symm (f i)))).trans hx
  · change Hcond M B p - _ ≤ _ at v
    rw [cond] at v
    exact v

end Mass
