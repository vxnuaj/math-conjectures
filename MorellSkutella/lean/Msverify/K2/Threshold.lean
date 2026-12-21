/- Cost questions at each positive count. See Threshold.md. -/
import Msverify.K2.Cost
import Msverify.K2.Cyclic
import Msverify.Counterexample.Padding

namespace Msverify.CostQuestion

open EstablishedBounds C1.Padding

variable {k : ℕ} [NeZero k] {both : Bool}

theorem unpad (h : At (k+1) both) : At k both := by
  intro V A fv fa ev ea u v s t d x c hg hi ht hd hx hc
  let price : Option A → ℝ := fun a => a.elim 0 c
  have hp : both = false → ∀ a, 0 ≤ price a := by
    rintro hb (_ | a)
    · exact le_rfl
    exact hc hb a
  have pos (i : Fin (k+1)) : 0 < demands d i := by
    cases i using Fin.cases with
    | zero => exact hd 0
    | succ j => exact hd j
  obtain ⟨r,hu,hl,hc'⟩ := h (Option V) (Option A) (src s u) (dst v) (some s)
    (terminals t) (demands d) (loads d x) price (acyclic hg) (distinct hi) (off ht) pos
    (equation hi ht hd hx) hp
  have hr (i : Fin k) : ∃ p : DirectedPath u v s (t i),
      ∀ a, p.flow a = (r i.succ).flow (some a) :=
    C1.Padding.restrict (v := t i) (r i.succ)
  choose p he using hr
  have load (a) : routingLoad (src s u) (dst v) (demands d) r (some a) =
      routingLoad u v d p a := by
    unfold routingLoad
    have hzero : (r 0).flow (some a) = 0 := forced (r 0) a
    rw [Fin.sum_univ_succ, hzero, Int.cast_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]; rfl
  refine ⟨p,fun a => ?_,fun hb a => ?_,?_⟩
  · simpa [maximum,load,loads] using hu (some a)
  · simpa [maximum,load,loads] using hl hb (some a)
  · simpa [cost,Fintype.sum_option,price,load,loads] using hc'

theorem fails (hk : 3 ≤ k) : ¬ At k both := by
  have general : ∀ j, 3 ≤ j → ∀ [inst : NeZero j], ¬ At j both := by
    apply Nat.le_induction
    · intro
      exact CostInstance.no_cost both
    · intro j hj ih _
      letI : NeZero j := ⟨by omega⟩
      exact fun h => ih (inst := inferInstance) (unpad h)
  exact general k hk

theorem valid_iff (k : ℕ) [NeZero k] (both : Bool) : At k both ↔ k ≤ 2 := by
  refine ⟨fun h => by_contra fun hn => fails (by omega) h, fun hk => ?_⟩
  have := NeZero.ne k
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact one both
  · exact two both

theorem strict_iff (k : ℕ) [NeZero k] : Strict k ↔ k ≤ 2 := by
  refine ⟨fun h => (valid_iff k true).mp (of_strict h true), fun hk => ?_⟩
  have := NeZero.ne k
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact strict_one
  · exact strict_two

theorem strict_mixture_iff (k : ℕ) [NeZero k] : StrictMixture k ↔ k ≤ 2 := by
  refine ⟨fun hm => (strict_iff k).mp ?_, fun hk => strict_mixture ((strict_iff k).mpr hk)⟩
  intro V A fv fa ev ea u v s t d x c hg hi ht hd hx
  obtain ⟨p,hp,he⟩ := hm V A u v s t d x hg hi ht hd hx
  exact TwoCost.select p hp he c

/-- The fixed-count weak mixture in the wording of Conjecture 2. -/
def MixtureAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x : A → ℝ),
    C1.Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x →
    let y := fun p : Routing u v s t => routingLoad u v d p
    x ∈ convexHull ℝ (y '' {p | ∀ a,
      x a - C1.largest d ≤ y p a ∧ y p a ≤ x a + C1.largest d})

theorem mixture_iff (k : ℕ) [NeZero k] : MixtureAt k ↔ k ≤ 2 := by
  rw [← valid_iff k true]
  constructor
  · intro hm V A fv fa ev ea u v s t d x c hg hi ht hd hx _
    obtain ⟨p,hp,hc⟩ := (two_sided_hull_iff_cost u v s t d x (C1.largest d)).mp
      (hm V A u v s t d x hg hi ht hd hx) c
    exact ⟨p,fun a => (hp a).2,fun _ a => (hp a).1,hc⟩
  · intro h V A fv fa ev ea u v s t d x hg hi ht hd hx
    apply (two_sided_hull_iff_cost u v s t d x (C1.largest d)).mpr
    intro c
    obtain ⟨p,hu,hl,hc⟩ := h V A u v s t d x c hg hi ht hd hx (by simp)
    exact ⟨p,fun a => ⟨hl rfl a,hu a⟩,hc⟩

end Msverify.CostQuestion

namespace Msverify.Goemans

theorem first_failures : FirstFailure AggregateAt 3 ∧ FirstFailure PathAt 3 :=
  minimum (CostQuestion.one false) (CostQuestion.two false)

theorem aggregate_valid_iff (k : ℕ) [NeZero k] : AggregateAt k ↔ k ≤ 2 :=
  aggregate_iff.trans (CostQuestion.valid_iff k false)

theorem path_valid_iff (k : ℕ) [NeZero k] : PathAt k ↔ k ≤ 2 :=
  path_iff.trans (CostQuestion.valid_iff k false)

theorem strict_path_iff (k : ℕ) [NeZero k] : StrictPathAt k ↔ k ≤ 2 := by
  refine ⟨fun h => (path_valid_iff k).mp ?_,
    fun hk => (strict_transfer ((CostQuestion.strict_iff k).mpr hk)).2.2⟩
  intro V A fv fa ev ea u v s t d w c hi ht hd hw hs hc
  obtain ⟨p,hp,hc'⟩ := h V A u v s t d w c hi ht hd hw hs hc
  exact ⟨p,fun a => (hp a).1.le,hc'⟩

theorem strict_iff (k : ℕ) [NeZero k] : StrictAt k ↔ k ≤ 2 := by
  refine ⟨fun h => (aggregate_valid_iff k).mp ?_,
    fun hk => (strict_transfer ((CostQuestion.strict_iff k).mpr hk)).2.1⟩
  intro V A fv fa ev ea u v s t d x c hi ht hd hx hc
  obtain ⟨p,hp,hc'⟩ := h V A u v s t d x c hi ht hd hx hc
  exact ⟨p,fun a => (hp a).1.le,hc'⟩

theorem dominated_iff (k : ℕ) [NeZero k] : DominatedAt k ↔ k ≤ 2 :=
  ⟨fun h => (strict_iff k).mp (strict_of_dominated h),
    fun hk => (strict_transfer ((CostQuestion.strict_iff k).mpr hk)).1⟩

end Msverify.Goemans
