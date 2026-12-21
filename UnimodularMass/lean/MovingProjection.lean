import MovingTableBound
/-! Project the augmented output onto the original central fiber.
The output entropy and all three comparisons hold for one finite law. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}

open Counting
variable {J : Fin n → Set ℤ} {d : Vec (width r n)} {w f g : Fin n → ℤ → ℝ}
  {p Q : Vec (width n n) → ℝ} {L F : ℝ}

def witness (A : Mat r n) (J : Fin n → Set ℤ) (d : Vec (width r n))
    (p : Vec (width n n) → ℝ) (L : ℝ) :=
  ∃ q, OnSet (allowed A J d) q ∧
    (∀ i, ∑ x ∈ allowed A J d, (lift x (low d) (high d) i:ℝ) * q x = Discrete.avg p i) ∧
    (∀ i (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ →
      ∀ v, HasSum (fun y => φ (y i) * p y) v →
        ∑ x ∈ allowed A J d, φ (lift x (low d) (high d) i) * q x ≤ v) ∧
    Discrete.conditional (matrix A) p - L ≤ Hfin (allowed A J d) q

theorem projectSum (f : Vec (width n n) → ℝ) {v : ℝ} (hs : HasSum f v)
    (off : ∀ w, f w ≠ 0 → w ∈ points (matrix A) (intervals J) d) :
    ∑ x ∈ allowed A J d, f (lift x (low d) (high d)) = v := by
  have e : ∀ w, w ∉ Set.range (fun x => lift x (low d) (high d)) → f w = 0 := by
    intro w hw
    exact by_contra fun h => hw ⟨val w,(projected (off w h)).2⟩
  have h := ((inject (low d) (high d)).hasSum_iff e).mpr hs
  rw [← h.tsum_eq,tsum_eq_sum (s := allowed A J d)]
  · rfl
  exact fun x hx => by_contra fun n => hx (liftIff.mp (off _ n))

theorem Guarantee.output (H : Guarantee A L F) (box : ∀ i, (J i).OrdConnected)
    (hp : Discrete.First p) (hs : Discrete.inBox p (intervals J))
    (hm : liftA (matrix A) *ᵥ Discrete.avg p = liftV d) : witness A J d p L := by
  obtain ⟨Q,hQ,bQ,fQ,eq,ord,_,_,ent,h⟩ := H.entropy box hp hs hm
  have off (y) (hy : Q y ≠ 0) : y ∈ points (matrix A) (intervals J) d :=
    ⟨bQ y hy,by_contra fun n => hy (fQ y n)⟩
  let q := fun x => Q (lift x (low d) (high d))
  have norm : OnSet (allowed A J d) q :=
    ⟨fun _ => hQ.nn _,fun x hx => by_contra fun n => hx (liftIff.mp (off _ n)),
      projectSum Q hQ.norm off⟩
  refine ⟨q,norm,fun i => ?_,fun i φ cv v hv => ?_,?_⟩
  · rw [← eq]
    exact projectSum _ (hQ.coord i).hasSum (fun _ n => off _ (right_ne_zero_of_mul n))
  · obtain ⟨w,hw,e⟩ := ord i φ cv v hv
    exact (projectSum _ e (A := A) (J := J) (d := d)
      (fun _ n => off _ (right_ne_zero_of_mul n))).le.trans hw
  have a := projectSum _ ent (A := A) (J := J) (d := d)
    (fun y n => off y (fun k => n (by rw [k,negMulLog_zero])))
  rw [← a] at h
  exact h

end Mass.Moving
