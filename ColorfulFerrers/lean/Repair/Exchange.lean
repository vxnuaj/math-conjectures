import Repair.Checker
import Repair.Holdout
import Repair.Leave

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i))

/-- Select a single empirical law that preserves the risk bound and
controls false negatives detectable on a heavy section of a j-line. -/
theorem choose_heavy (v : ∀ i, Dist (V i)) (P S : Rel V) (i j : I)
    (heq : v i = w i) (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 < t)
    (hc : ∀ q : Dist (V i), (∀ a, 0 < q.p a → 1 ≤ (m:ℝ)*q.p a) →
      risk (update v i q) S ≤ 2 * risk v S → incoherent w (profile i q P) j ≤ t^2) :
    ∃ q : Dist (V i), (∀ a, 0 < q.p a → 1 ≤ (m:ℝ)*q.p a) ∧
      risk (update v i q) S ≤ 2 * risk v S ∧ heavyPairs w i j q P t ≤ 6 / (m:ℝ) := by
  let u := (tensor v).times (tensor v)
  let f := fun a b => u.mass (fun z => failed univ S (update z.1 i a) (update z.2 i b))
  have hn : ∀ a b, 0 ≤ f a b := fun _ _ => u.mass_nn _
  have hd : ∀ a b, f a a ≤ f a b :=
    fun a b => u.mass_mono fun z => bad_duplicate S i a b z.1 z.2
  let G (q : Dist (V i)) := q.avg (fun a => q.avg (f a)) ≤
    2 * (w i).avg (fun a => (w i).avg (f a))
  have good (q) (h : G q) : risk (update v i q) S ≤ 2 * risk v S := by
    have e := split_risk v S i (v i)
    rw [update_eq_self,heq] at e
    rw [split_risk,e]
    exact h
  suffices count : ∀ (x : Fin (m+1) → V i) (q : Fin (m+1) → Dist (V i)),
      (∀ h a, 0 < (q h).p a → 1 ≤ (m:ℝ)*(q h).p a) →
      (∀ h k, h ≠ k → 0 < (q h).p (x k)) →
      (∑ h, if (q h).avg (fun a => (q h).avg (f a)) ≤ 2 * (w i).avg
        (fun a => (w i).avg (f a)) then holdCost w P i j t (q h) (x h) else 0) ≤ 3 by
    obtain ⟨q,hq,hr,he⟩ := select_hold (w i) m hm f hn hd (holdCost w P i j t)
      (holdCost_nn w P i j t) count
    exact ⟨q,hq,good q hr,he⟩
  intro x q hq hs
  by_cases ex : ∃ l, G (q l)
  · obtain ⟨l,hl⟩ := ex
    refine le_trans ?_ (holdCost_sum w P i j t ht x q hs l (hc _ (hq l) (good _ hl)))
    exact sum_le_sum fun _ _ => by split <;> [exact le_rfl; exact holdCost_nn ..]
  push Not at ex
  unfold G at ex
  simp only [ex,if_false,sum_const_zero]
  norm_num

end Ferrers.Stab
