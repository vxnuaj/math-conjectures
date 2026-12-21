import SignedConvex
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass.Discrete
variable {n : ℕ} {g : ℕ → Vec n → ℝ} {q : Vec n → ℝ}
    {S : ℕ → Finset (Vec n)} {B : ℕ → ℝ} {L M : ℝ}

theorem upperEntropy (hg : ∀ k, OnSet (S k) (g k)) (hq : First q)
    (b : ∀ k, ∑ x ∈ S k, size x * g k x ≤ M)
    (lim : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (q x)))
    (lo : ∀ k, B k ≤ Hfin (S k) (g k)) (cl : Tendsto B atTop (𝓝 L)) :
    L ≤ entropy q := by
  have bound (t : ℝ) (ht : 0 < t) : L ≤ entropy q + t*M := by
    let G (x : Vec n) := exp (-t * size x)
    let D (u : Vec n → ℝ) (x : Vec n) := G x + t * (size x * u x) - negMulLog (u x)
    let C := ∑' x, G x
    have s : HasSum G C := (laplaceSum n ht).hasSum
    have d (k x) : 0 ≤ D (g k) x := sub_nonneg.mpr (crossExp _ _ ((hg k).nn x))
    have h (k) : ∃ v ≤ C + t*M - B k, HasSum (D (g k)) v := by
      have m : HasSum (fun x => size x * g k x) (∑ x ∈ S k, size x * g k x) :=
        hasSum_sum_of_ne_finset_zero (fun x hx => by rw [(hg k).off _ hx,mul_zero])
      refine ⟨_,?_,(s.add (m.mul_left t)).sub (finiteFirst (hg k)).entSum⟩
      rw [entOnSet (hg k)]
      exact sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left (b k) ht.le) _) (lo k)
    have dl (x) : Tendsto (fun k => D (g k) x) atTop (𝓝 (D q x)) :=
      (((lim x).const_mul (size x)).const_mul t |>.const_add (G x)).sub
        ((continuous_negMulLog.tendsto _).comp (lim x))
    obtain ⟨v,ub,e⟩ := seriesLimit d h dl (tendsto_const_nhds.sub cl)
    have eq := e.unique ((s.add (hq.sizeSum.hasSum.mul_left t)).sub hq.entSum)
    have nn : 0 ≤ ∑' x, size x * q x := tsum_nonneg (fun x => mul_nonneg (sizeNN x) (hq.nn x))
    linarith [mul_nonneg ht.le nn]
  by_contra! lt
  let t := (L-entropy q)/(|M|+1)
  have tp : 0 < t := div_pos (sub_pos.mpr lt) (by positivity)
  have e : t * (|M|+1) = L-entropy q := div_mul_cancel₀ _ (by positivity)
  linarith [bound t tp,mul_le_mul_of_nonneg_left (le_abs_self M) tp.le]

end Mass.Discrete
