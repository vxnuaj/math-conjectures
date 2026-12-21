/- Two exits. Three input units can all continue, but the lighter one cannot
   leave alone. The last arc carries all continuing paths. -/
import Msverify.EstablishedBounds.TollExclusion

namespace Msverify.Toll

open Finset

structure Circuit (V A : Type) where
  src : V
  early : V
  last : V
  tail : A → V
  head : A → V
  ref : A → ℤ
  final : A

namespace Circuit

variable {V A : Type} [Fintype A] [DecidableEq V] (C : Circuit V A)

def goal (i : Fin 3) := if i = 2 then C.early else C.last
def netAt (a b r : ℤ) (v : V) :=
  (if v = C.src then a else 0) - (if v = C.early then b else 0) -
    (if v = C.last then r else 0)

def live (n : ℕ) (p : Fin 3 → A → ℤ) : Prop :=
  bit p ∧ (∀ i v, div C.tail C.head (p i) v = endpointBalance C.src C.last 1 v) ∧
  ∀ e, |amount n p e - C.ref e| < 49 + (n:ℤ)

structure Works (n m : ℕ) : Prop where
  ranked : IsRankedDAG C.tail C.head
  sep : C.src ≠ C.early ∧ C.src ≠ C.last ∧ C.early ≠ C.last
  stop : ∀ a, C.tail a ≠ C.early
  endEq : ∀ y : A → ℤ, div C.tail C.head y C.last = -y C.final
  positive : ∀ e, 0 < C.ref e
  input : ∀ v, div C.tail C.head C.ref v = C.netAt (135+2*n+m) m (135+2*n) v
  realizes : ∃ p, C.live n p
  rejects : ∀ p, bit p →
    (∀ i v, div C.tail C.head (p i) v = endpointBalance C.src (C.goal i) 1 v) →
    within n C.ref p → False

variable {C} {n m : ℕ}
theorem Works.final (ok : C.Works n m) : C.ref C.final = 135+2*n := by
  have h := ok.input C.last
  rw [ok.endEq] at h
  simp [netAt,ok.sep.2.1.symm,ok.sep.2.2.symm] at h
  omega

theorem Works.early (ok : C.Works n m) (y : A → ℤ) (hy : ∀ a, 0 ≤ y a) :
    div C.tail C.head y C.early ≤ 0 := by
  unfold div
  have h : univ.filter (fun a => C.tail a = C.early) = ∅ := by ext; simp [ok.stop]
  rw [h,sum_empty,zero_sub]
  exact neg_nonpos.mpr (sum_nonneg (fun e _ => hy e))

theorem Works.total [Fintype V] (_ok : C.Works n m) {a b r : ℤ} {y : A → ℤ}
    (h : ∀ v, div C.tail C.head y v = C.netAt a b r v) : a = b+r := by
  have hs := sum_div_eq_zero C.tail C.head y
  simp_rw [h,netAt] at hs
  simp [sum_sub_distrib] at hs
  omega

def trivial (n : ℕ) : Circuit (Fin 3) Unit :=
  ⟨0,1,2,fun _ => 0,fun _ => 2,fun _ => 135+2*n,()⟩

theorem zero (n : ℕ) : (trivial n).Works n 0 := by
  refine ⟨⟨Fin.val,fun e => by change (0:ℕ)<2; decide⟩,by simp +decide [trivial],by simp +decide [trivial],?_,?_,?_,?_,?_⟩
  · intro y
    simp +decide [div,trivial]
  · intro e; simp [trivial]; omega
  · intro v
    fin_cases v <;> simp +decide [div,trivial,netAt]
  · refine ⟨fun _ _ => 1,fun _ _ => Or.inr rfl,?_,?_⟩
    · intro i v
      fin_cases v <;> simp +decide [div,trivial,endpointBalance]
    intro e
    simp +decide [amount,w,Fin.sum_univ_three,trivial,abs_lt]
    omega
  intro p hb hs hw
  specialize hs 2 1
  simp +decide [div,trivial,goal,endpointBalance] at hs

abbrev Bigger (A : Type) := Wire ⊕ A ⊕ Fin 3
abbrev localArc (e : Wire) : Bigger A := .inl e
abbrev rest (e : A) : Bigger A := .inr (.inl e)
abbrev link (i : Fin 3) : Bigger A := .inr (.inr i)

variable (C)
def next (k j : ℕ) : Circuit (Place ⊕ V) (Bigger A) where
  src := .inl 0
  early := .inr C.early
  last := .inr C.last
  tail
    | .inl e => .inl (u e)
    | .inr (.inl e) => .inr (C.tail e)
    | .inr (.inr i) => .inl (exits i)
  head
    | .inl e => .inl (v e)
    | .inr (.inl e) => .inr (C.head e)
    | .inr (.inr i) => .inr (if i = 0 then C.early else C.src)
  ref
    | .inl e => x k j e
    | .inr (.inl e) => C.ref e
    | .inr (.inr i) => ![1,36+(k:ℤ),99+2*k+2*j] i
  final := rest C.final

variable (k j : ℕ)
theorem rank (ok : C.Works n m) :
    IsRankedDAG (C.next k j).tail (C.next k j).head := by
  obtain ⟨r,h⟩ := ok.ranked
  refine ⟨Sum.elim Fin.val (fun w => 50+r w),?_⟩
  rintro (a|a|i)
  · exact (by decide +kernel : ∀ e, (u e).val < (v e).val) a
  · exact Nat.add_lt_add_left (h a) _
  change (exits i).val < 50 + _
  exact lt_of_lt_of_le (exits i).isLt (Nat.le_add_right _ _)

variable (y : Bigger A → ℤ)
theorem left (z : Place) :
    div (C.next k j).tail (C.next k j).head y (.inl z) =
      div u v (fun a => y (localArc a)) z +
      (if z = 47 then y (link 0) else 0) +
      (if z = 48 then y (link 1) else 0) +
      (if z = 49 then y (link 2) else 0) := by
  simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fin.sum_univ_three,next,
    localArc,link,exits,@eq_comm Place 47 z,@eq_comm Place 48 z,@eq_comm Place 49 z]
  abel

theorem right (z : V) :
    div (C.next k j).tail (C.next k j).head y (.inr z) =
      div C.tail C.head (fun a => y (rest a)) z -
      (if z = C.early then y (link 0) else 0) -
      (if z = C.src then y (link 1) + y (link 2) else 0) := by
  simp +decide [div,sum_filter,Fintype.sum_sum_type,Fin.sum_univ_three,next,
    rest,link,@eq_comm V C.early z,@eq_comm V C.src z]
  split_ifs <;> abel

end Circuit
end Msverify.Toll
