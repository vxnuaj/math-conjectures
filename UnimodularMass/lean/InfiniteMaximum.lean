import EndpointControl
noncomputable section
open Finset Real Matrix
namespace Mass.Rays
open Discrete
variable {n : ℕ} {p : Vec n → ℝ} {I : Fin n → Set ℤ} {z : Param n}
    {P : Fin n → Law} {a G : Param n}

theorem sumCross (h : compatible I z P a G) (f : p ∈ fixed I z) :
    HasSum (fun x => -log (joint P x) * p x) (∑ i, G i) := by
  have m (i) : HasSum (fun x => (x i:ℝ)*p x) ((P i).mean) := by
    rw [(h i).mean,← f.2.2]
    exact (f.1.coord i).hasSum
  have s (i) : HasSum (fun x => a i * Trunc.x (P i) (x i) * p x) 0 := by
    have v := ((m i).sub (f.1.norm.mul_left (P i).mean)).mul_left (a i)
    simpa only [Trunc.x,sub_mul,mul_assoc,sub_self,mul_one,mul_zero] using v
  have v := (f.1.norm.mul_left (∑ i, G i)).sub (hasSum_sum (s := univ) (fun i _ => s i))
  rw [mul_one,sum_const_zero,sub_zero] at v
  refine v.congr_fun fun x => ?_
  by_cases e : p x = 0
  · simp [e]
  rw [givesLog h _ (givesAC h f x e),← sum_mul]
  ring

theorem siteEntropy {J : Set ℤ} {z a G : ℝ} {p : Law} (h : Fit J z p a G) :
    HasSum (fun x => negMulLog (p.p x)) G := by
  have s := (p.prob.mul_left G).sub ((Trunc.centered p).mul_left a)
  rw [mul_one,mul_zero,sub_zero] at s
  apply s.congr_fun
  intro x
  by_cases e : p.p x = 0
  · simp [Trunc.m1,e]
  rw [negMulLog,h.lin x e,Trunc.m1,Trunc.x,h.mean]
  ring

theorem givesEntropy (h : compatible I z P a G) : entropy (joint P) = ∑ i, G i :=
  (entropyProduct P (fun i => (siteEntropy (h i)).summable)).trans
    (sum_congr rfl fun i _ => (siteEntropy (h i)).tsum_eq)

theorem strictPoint {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (ac : v ≠ 0 → w ≠ 0)
    (ne : v ≠ w) : negMulLog v < -log w * v + w - v := by
  rcases hv.eq_or_lt with z|pos
  · rw [← z] at ne ⊢
    simpa using hw.lt_of_ne ne
  have pw := hw.lt_of_ne (ac pos.ne').symm
  have a := log_lt_sub_one_of_pos (div_pos pw pos)
    (fun e => ne ((div_eq_one_iff_eq pos.ne').mp e).symm)
  rw [log_div pw.ne' pos.ne'] at a
  have s := mul_lt_mul_of_pos_right a pos
  rw [sub_mul _ 1,div_mul_cancel₀ _ pos.ne',one_mul] at s
  unfold negMulLog
  linarith

theorem uniqueAt (h : compatible I z P a G) (f : p ∈ fixed I z) :
    p = joint P ∨ entropy p < entropy (joint P) := by
  by_cases he : p = joint P
  · exact Or.inl he
  obtain ⟨x,hx⟩ := Function.ne_iff.mp he
  have le (y) : negMulLog (p y) ≤ -log (joint P y)*p y + joint P y - p y := by
    by_cases e : p y = joint P y
    · rw [e,negMulLog]
      exact le_of_eq (by ring)
    exact (strictPoint (f.1.nn _) (nn P y) (givesAC h f y) e).le
  have c := ((sumCross h f).add (normalized P)).sub f.1.norm
  have u := f.1.entSum.summable.tsum_lt_tsum le
    (strictPoint (f.1.nn x) (nn P x) (givesAC h f x) hx) c.summable
  rw [c.tsum_eq,add_sub_cancel_right] at u
  exact Or.inr (u.trans_eq (givesEntropy h).symm)

theorem maxAt (h : compatible I z P a G) :
    IsMaxOn entropy (fixed I z) (joint P) := by
  intro p f
  rcases uniqueAt h f with e|e
  · exact le_of_eq (congrArg entropy e)
  exact e.le

theorem productMaximum (box : ∀ i, allowed (I i)) (hz : ∀ i, bracket (I i) (z i)) :
    ∃ P a G, compatible I z P a G ∧ joint P ∈ fixed I z ∧
      IsMaxOn entropy (fixed I z) (joint P) ∧
      ∀ p ∈ fixed I z, entropy (joint P) ≤ entropy p → p = joint P := by
  choose P a G h using fun i => mixedSite (box i) (hz i)
  refine ⟨P,a,G,h,givesLaw h,maxAt h,fun p f le => ?_⟩
  exact (uniqueAt h f).resolve_right (not_lt.mpr le)

end Mass.Rays
