/- A cut inequality from any integer potential on mass in transit.
   See Sweep.md. -/
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.Price
open Finset

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {x : A → ℝ} {N : ℝ}

def Earlier (u v : A → V) (T : Finset A) :=
  ∀ a ∈ T, ∀ e, v e = u a → e ∈ T

def part {M : Type*} [Zero M] (f : A → M) (T : Finset A) (a : A) :=
  if a ∈ T then f a else 0

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem part_insert {M : Type*} [AddCommMonoid M] (f : A → M)
    (T B : Finset A) {e : A} (he : e ∉ T) :
    (∑ a ∈ B, part f (insert e T) a) = (∑ a ∈ B, part f T a) +
      if e ∈ B then f e else 0 := by
  have hp (a) : part f (insert e T) a = part f T a + if a = e then f e else 0 := by
    by_cases h : a = e
    · subst a; simp [part,he]
    simp [part,h]
  simp_rw [hp]
  simp [sum_add_distrib]

noncomputable def atCut (u v : A → V) (s : V) (N : ℝ) (x : A → ℝ)
    (S : Finset V) (T : Finset A) : ℝ :=
  (if s ∈ S then N else 0) - ∑ w ∈ S, div u v (part x T) w

theorem within (hn : 0 ≤ N) (hx : ∀ e, 0 ≤ x e)
    (h : ∀ w, div u v x w ≤ if s = w then N else 0)
    {T : Finset A} (prior : Earlier u v T) (S : Finset V) :
    0 ≤ atCut u v s N x S T ∧ atCut u v s N x S T ≤ N := by
  let y := part x T
  let g (w) := (if s = w then N else 0) - div u v y w
  have nn (w) : 0 ≤ g w := by
    apply sub_nonneg.mpr
    by_cases m : ∃ a ∈ T, u a = w
    · obtain ⟨a,ha,rfl⟩ := m
      refine le_trans ?_ (h (u a))
      apply sub_le_sub
      · exact sum_le_sum fun e _ => by simp [y,part]; split <;> simp [hx]
      exact le_of_eq (sum_congr rfl fun e he => by
        simp [y,part,prior a ha e (mem_filter.mp he).2])
    have z : (∑ e ∈ univ.filter (fun e => u e = w), y e) = 0 := by
      exact sum_eq_zero fun e he => if_neg (fun hh => m ⟨e,hh,(mem_filter.mp he).2⟩)
    rw [div,z]
    have hin : 0 ≤ ∑ e ∈ univ.filter (fun e => v e = w), y e :=
      sum_nonneg fun e _ => by unfold y part; split <;> simp [hx]
    split <;> linarith
  have tot : ∑ w, g w = N := by
    simp only [g,sum_sub_distrib]
    rw [crossing_identity]
    simp [outCut,inCut]
  have eq : atCut u v s N x S T = ∑ w ∈ S, g w := by
    simp [atCut,g,y,sum_sub_distrib]
  rw [eq]
  exact ⟨sum_nonneg (fun w _ => nn w),
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun w _ _ => nn w)).trans_eq tot⟩

omit [DecidableEq A] in
theorem max_entry (hn : 0 ≤ N) (hx : ∀ e, 0 ≤ x e)
    (h : ∀ w, div u v x w ≤ if s = w then N else 0)
    (dag : IsRankedDAG u v) (e : A) : x e ≤ N := by
  obtain ⟨r,hr⟩ := dag
  let S := univ.filter (fun w => r w ≤ r (u e))
  have hm : e ∈ outCut u v S := by simp [outCut,S,hr e]
  have hi : inCut u v S = ∅ := by
    ext a
    have := hr a
    simp [inCut,S]; omega
  have le := sum_le_sum (s:=S) (fun w _ => h w)
  rw [crossing_identity,hi,sum_empty,sub_zero] at le
  refine (single_le_sum (f:=x) (fun a _ => hx a) hm).trans (le.trans ?_)
  simp
  split <;> first | exact le_rfl | exact hn

noncomputable def paidCut (u v : A → V) (L U : A → ℤ) (S : Finset V) (T : Finset A) :=
  (∑ e ∈ outCut u v S, part U T e) - ∑ e ∈ inCut u v S, part L T e

/-- A potential bounded by the allowed increments gives all cut inequalities. -/
theorem sweep (hn : 0 ≤ N) (hx : ∀ e, 0 ≤ x e)
    (h : ∀ w, div u v x w ≤ if s = w then N else 0)
    (dag : IsRankedDAG u v)
    {L U : A → ℤ} {F : ℝ → ℤ}
    (inc : ∀ e z, 0 ≤ z → z + x e ≤ N →
      L e ≤ F (z + x e) - F z ∧ F (z + x e) - F z ≤ U e) (S : Finset V) :
    F (if s ∈ S then N else 0) - F ((if s ∈ S then N else 0) - ∑ w ∈ S, div u v x w) ≤
      (∑ e ∈ outCut u v S, U e) - ∑ e ∈ inCut u v S, L e := by
  obtain ⟨r,hr⟩ := dag
  have aux (T : Finset A) (prior : Earlier u v T) :
      F (if s ∈ S then N else 0) - F (atCut u v s N x S T) ≤ paidCut u v L U S T := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hh : T.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty.mp hh]
        simp [atCut,paidCut,div,part]
      obtain ⟨e,he,hm⟩ := exists_max_image T (fun a => r (u a)) hh
      have past : Earlier u v (T.erase e) := by
        intro a ha b hb
        have ha' := (mem_erase.mp ha).2
        refine mem_erase.mpr ⟨?_,prior a ha' b hb⟩
        intro eq
        subst b
        exact (hr e).not_ge (hb.symm ▸ hm a ha')
      have old := ih (T.erase e) (erase_ssubset he) past
      have h1 := within hn hx h prior S
      have h0 := within hn hx h past S
      have addReal :
          atCut u v s N x S T = atCut u v s N x S (T.erase e) -
            (if e ∈ outCut u v S then x e else 0) + (if e ∈ inCut u v S then x e else 0) := by
        conv_lhs => rw [← insert_erase he]
        simp only [atCut,crossing_identity,part_insert x _ _ (notMem_erase e T)]
        ring
      have addInt :
          paidCut u v L U S T = paidCut u v L U S (T.erase e) +
            (if e ∈ outCut u v S then U e else 0) - (if e ∈ inCut u v S then L e else 0) := by
        conv_lhs => rw [← insert_erase he]
        simp only [paidCut,part_insert U _ _ (notMem_erase e T),part_insert L _ _ (notMem_erase e T)]
        ring
      rw [addInt]
      by_cases hout : e ∈ outCut u v S
      · have hi : e ∉ inCut u v S := fun hin =>
          (mem_filter.mp hin).2.1 (mem_filter.mp hout).2.1
        rw [if_pos hout,if_neg hi,add_zero] at addReal
        rw [if_pos hout,if_neg hi,sub_zero]
        have eq := eq_sub_iff_add_eq.mp addReal
        have step := (inc e _ h1.1 (eq.trans_le h0.2)).2
        rw [eq] at step
        omega
      rw [if_neg hout,sub_zero] at addReal
      rw [if_neg hout,add_zero]
      by_cases hin : e ∈ inCut u v S
      · rw [if_pos hin] at addReal ⊢
        have step := (inc e _ h0.1 (addReal.symm.trans_le h1.2)).1
        rw [← addReal] at step
        omega
      rw [if_neg hin,add_zero] at addReal
      rwa [if_neg hin,sub_zero,addReal]
  have last := aux univ (fun _ _ _ _ => mem_univ _)
  have same : part x univ = x := by ext; simp [part]
  simpa [atCut,paidCut,same,part] using last

end Msverify.K3.Price
