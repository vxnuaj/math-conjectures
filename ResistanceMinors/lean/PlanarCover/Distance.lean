module
public import PlanarCover.Minor
@[expose] public section
namespace Cover.Voltage
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)
variable (sym : ∀ u v, v ∈ G u ↔ u ∈ G v) (f : V → ℚ)

def inside (S : Finset V) :=
  ∑ u ∈ S, ∑ v ∈ G u ∩ S, (f u - f v)^2

omit [Fintype V] in
lemma inside_mono {S T : Finset V} (h : S ⊆ T) : inside G f S ≤ inside G f T := by
  unfold inside
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sum_nonneg fun _ _ =>
    sq_nonneg _)).trans ?_
  exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg
    (inter_subset_inter (Subset.refl _) h) (fun _ _ _ => sq_nonneg _)

omit [Fintype V] in
include sym in
lemma new_edge {S : Finset V} {u v : V} (hu : u ∉ S) (hv : v ∈ S) (he : u ∈ G v) :
    inside G f S + 2*(f u-f v)^2 ≤ inside G f (insert u S) := by
  unfold inside
  rw [sum_insert hu]
  have h1 : (f u-f v)^2 ≤ ∑ w ∈ G u ∩ insert u S, (f u-f w)^2 :=
    single_le_sum (f := fun w => (f u-f w)^2) (fun _ _ => sq_nonneg _)
      (mem_inter.mpr ⟨(sym v u).mp he,mem_insert_of_mem hv⟩)
  have h2 : ∑ x ∈ S, ((∑ y ∈ G x ∩ S, (f x-f y)^2) +
      if v=x then (f v-f u)^2 else 0) ≤
      ∑ x ∈ S, ∑ y ∈ G x ∩ insert u S, (f x-f y)^2 := by
    refine sum_le_sum fun x _ => ?_
    by_cases h : v=x
    · subst x
      have h' : G v ∩ insert u S = insert u (G v ∩ S) := by ext; simp; grind
      rw [if_pos rfl,h',sum_insert (by simp [hu]),add_comm]
    · rw [if_neg h,add_zero]
      exact sum_le_sum_of_subset_of_nonneg
        (inter_subset_inter (Subset.refl _) (subset_insert _ _)) (fun _ _ _ => sq_nonneg _)
  simp only [sum_add_distrib,sum_ite_eq,if_pos hv] at h2
  linarith

include sym in
lemma walk_ineq (a b : V) (d : ℕ) (hd : a ∈ ball G b d) (t : ℚ) :
    4*t*(f a-f b) ≤ 2*d*t^2 + inside G f (ball G b d) := by
  classical
  induction d generalizing a with
  | zero =>
    have h := mem_singleton.mp hd
    subst a
    simp only [sub_self,mul_zero,Nat.cast_zero,zero_mul,zero_add]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  | succ d ih =>
    have mono := inside_mono G f (larger G b d)
    rw [Nat.cast_succ]
    by_cases ha : a ∈ ball G b d
    · linarith [ih a ha,sq_nonneg t]
    rw [ball.eq_2] at hd
    obtain ⟨v,hv,he⟩ := (mem_filter.mp ((mem_union.mp hd).resolve_left ha)).2
    have hsub : insert a (ball G b d) ⊆ ball G b (d+1) :=
      insert_subset (absorb G d hv he) (larger G b d)
    have step := (new_edge G sym f ha hv he).trans (inside_mono G f hsub)
    linarith [ih v hv,sq_nonneg (t - (f a-f v))]

include sym in
theorem distance_upper (a b : V) (d : ℕ) (hd : a ∈ ball G b d) :
    2*(f a-f b)^2 ≤ d*E G f := by
  by_cases hz : d = 0
  · subst d
    have e := mem_singleton.mp hd
    simp [e]
  have hp : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h := walk_ineq G sym f a b d hd ((f a-f b)/d)
  have h' : inside G f (ball G b d) ≤ E G f := by
    refine (inside_mono G f (subset_univ _)).trans_eq ?_
    simp [inside,E]
  field_simp at h
  linarith [mul_le_mul_of_nonneg_left h' hp.le]
end Cover.Voltage
