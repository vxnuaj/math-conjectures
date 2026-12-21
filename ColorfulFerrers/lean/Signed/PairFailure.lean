import Signed.Boxes

/-!
# Failure probability for omissions on a pair

The two omitted tuples differ on each axis. A sampled box fails exactly
when it contains them both. The two orders on every axis give the
factor two in the probability.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed
open Stab

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  (a b : Point V) (h : ∀ i, a i ≠ b i)

def twoPoints : Rel V := fun z => z = a ∨ z = b

/-- Any sampled box meeting the family in at most one point passes. -/
theorem unique_point_passes (P : Rel V) (x y : Point V)
    (h : ∀ u v, P (pick x y u) → P (pick x y v) → pick x y u = pick x y v) :
    ¬failed univ P x y := by
  rw [failed,not_not,cube_iff]
  intro s hs
  obtain ⟨v,hv⟩ := hs (origin I)
  refine ⟨v,fun u => ?_⟩
  obtain ⟨w,hw⟩ := hs u
  have he : pick x y (joinBits s u v) = pick x y (joinBits s u w) := by
    funext i
    by_cases hi : i ∈ s
    · simp [joinBits,pick,hi]
    simpa [joinBits,pick,hi] using congrFun (h _ _ hv hw) i
  exact he.symm ▸ hw

variable [Nontrivial I]
include h

theorem pair_obstruction : failed univ (twoPoints a b) a b := by
  refine Layer.obstruction univ (by rw [card_univ]; exact Fintype.one_lt_card) _ ?_
  intro z
  constructor
  · rintro (ha | hb)
    · refine ⟨false,fun i _ => ?_⟩
      have e := congrFun ha i
      cases hz : z i <;> simp [pick,hz,(h i).symm] at e ⊢
    · refine ⟨true,fun i _ => ?_⟩
      have e := congrFun hb i
      cases hz : z i <;> simp [pick,hz,h i] at e ⊢
  · rintro ⟨v,hv⟩
    cases v
    · exact Or.inl (funext fun i => by simp [pick,hv i (mem_univ _)])
    · exact Or.inr (funext fun i => by simp [pick,hv i (mem_univ _)])

theorem pair_failure_iff (x y : Point V) :
    failed univ (twoPoints a b) x y ↔
      ∀ i, (x i = a i ∧ y i = b i) ∨ (x i = b i ∧ y i = a i) := by
  classical
  have sub (hf : failed univ (twoPoints a b) x y) (i : I) :
      a i ∈ box x y i ∧ b i ∈ box x y i := by
    by_contra hn
    apply unique_point_passes _ _ _ _ hf
    intro u v hu hv
    have hu' := pick_mem x y u i
    have hv' := pick_mem x y v i
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hu.trans hv.symm
    · rw [hu] at hu'
      rw [hv] at hv'
      exact (hn ⟨hu',hv'⟩).elim
    · rw [hu] at hu'
      rw [hv] at hv'
      exact (hn ⟨hv',hu'⟩).elim
    · exact hu.trans hv.symm
  constructor
  · intro hf i
    have hi := sub hf i
    simp only [box,mem_insert,mem_singleton] at hi
    have hn := h i
    grind
  · intro he
    rw [failed_iff]
    intro ht
    have hsub (i : I) : box a b i ⊆ box x y i := by
      intro c hc
      rcases he i with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp only [box,hx,hy,mem_insert,mem_singleton] at hc ⊢ <;> tauto
    exact (box_ample_iff a b _).mp (ht _ (box_binary a b) hsub)
      (pair_obstruction a b h)

theorem pair_failure [∀ i, Fintype (V i)] (p : Law V) :
    failure p univ (twoPoints a b) = ∏ i, 2 * p.p i (a i) * p.p i (b i) := by
  classical
  let g := fun (i : I) (c d : V i) =>
    (if c = a i ∧ d = b i then p.p i c * p.p i d else 0) +
    (if c = b i ∧ d = a i then p.p i c * p.p i d else 0)
  have hg (i : I) : ∑ c, ∑ d, g i c d = 2 * p.p i (a i) * p.p i (b i) := by
    simp only [g,sum_add_distrib,ite_and]
    simp [sum_ite_irrel]
    ring
  have he (x y : Point V) : ∏ i, g i (x i) (y i) =
      Stab.wt p x * Stab.wt p y * (if failed univ (twoPoints a b) x y then 1 else 0) := by
    have hterm (i : I) : g i (x i) (y i) =
        if (x i = a i ∧ y i = b i) ∨ (x i = b i ∧ y i = a i)
          then p.p i (x i) * p.p i (y i) else 0 := by
      unfold g
      have hn := h i
      split_ifs <;> grind
    simp only [hterm,prod_ite_zero,mem_univ,forall_const,pair_failure_iff a b h,
      prod_mul_distrib,Stab.wt,mul_ite,mul_one,mul_zero]
  simp only [← hg,Fintype.prod_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => (he x y).symm

end Ferrers.Signed
