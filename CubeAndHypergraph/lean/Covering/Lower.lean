import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
open Finset
open scoped BigOperators
namespace Covers
noncomputable section
open Classical
namespace Lower
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]

def count {X : Type} [Fintype X] (P : X → Prop) := ∑ x, if P x then 1 else (0:ℕ)

lemma resample (i : W) (f : (W → V) → ℕ) :
    ∑ g : W → V, ∑ x : V, f (Function.update g i x) =
    Fintype.card V * ∑ g, f g := by
  let flip : ((W → V) × V) → ((W → V) × V) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive flip := by
    rintro ⟨g,c⟩
    simp [flip]
  have eq := Fintype.sum_bijective flip inv.bijective
    (fun p => f (flip p).1) (fun p => f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simpa [flip,mul_sum] using eq

lemma tangent (a b : ℕ) : 2*(a*b) ≤ a*a + b*b := by
  rcases le_total a b with h|h
  · have x := Nat.mul_le_mul_right (b-a) h
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm b a] at x
    have := Nat.mul_le_mul_left a h
    have := Nat.mul_le_mul_right b h
    omega
  · have x := Nat.mul_le_mul_right (a-b) h
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm b a] at x
    have := Nat.mul_le_mul_left b h
    have := Nat.mul_le_mul_right a h
    rw [mul_comm b a] at *
    omega

lemma clone (P Q : (W → V) → Prop) (i j : W) 
    (h : ∀ g x y, P (Function.update g i x) → P (Function.update g i y) →
      Q (Function.update (Function.update g i x) j y))
    (k : ℕ) (dense : Fintype.card (W → V) ≤ k * count P)
    (hv : 0 < Fintype.card V) :
    Fintype.card (W → V) ≤ k*k * count Q := by
  let m := Fintype.card V
  let N := Fintype.card (W → V)
  let p := fun g => if P g then 1 else (0:ℕ)
  let q := fun g => if Q g then 1 else (0:ℕ)
  let a := fun g => ∑ x, p (Function.update g i x)
  have s : ∑ g, a g = m * count P := resample i p
  have sq : (∑ g, a g * a g) ≤ m*m*count Q := by
    have key (g : W → V) : a g * a g ≤
        ∑ x, ∑ y, q (Function.update (Function.update g i x) j y) := by
      unfold a
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      unfold p q
      split
      next hx =>
        split
        next hy => simp [h g x y hx hy]
        next => simp
      next => simp
    apply (sum_le_sum (s := univ) fun g _ => key g).trans
    have e := resample i (fun g => ∑ y, q (Function.update g j y))
    rw [resample j q] at e
    rw [e,mul_assoc]
    exact le_rfl
  have bound := sum_le_sum (s := univ) fun g _ => tangent m (k*a g)
  have e (g) : k*a g * (k*a g) = k*k*(a g*a g) := by ac_rfl
  simp_rw [e] at bound
  rw [← mul_sum,← mul_sum,← mul_sum,s,sum_add_distrib,← mul_sum _ _ (k*k),
    sum_const_nat (m := m*m) (by intros; rfl),card_univ] at bound
  have lhs : m*m*N ≤ m*(k*(m*count P)) :=
    (Nat.mul_le_mul_left (m*m) dense).trans (le_of_eq (by ac_rfl))
  have rhs := Nat.mul_le_mul_left (k*k) sq
  rw [show k*k*(m*m*count Q) = m*m*(k*k*count Q) by ac_rfl] at rhs
  rw [mul_comm (Fintype.card (W → V))] at bound
  change _ ≤ m*m*N + _ at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hv hv)
  change m*m*N ≤ m*m*(k*k*count Q)
  omega

lemma inject (P : (W → V) → Prop) (k : ℕ)
    (dense : Fintype.card (W → V) ≤ k * count P)
    (big : k * (Fintype.card W * Fintype.card W) < Fintype.card V) :
    ∃ g, P g ∧ Function.Injective g := by
  let N := Fintype.card (W → V)
  let m := Fintype.card V
  let bad := fun i j : W => fun g : W → V => if i ≠ j ∧ g i = g j then 1 else (0:ℕ)
  have one (i j : W) : m * ∑ g, bad i j g ≤ N := by
    unfold m
    rw [← resample i]
    apply le_trans _ (show (∑ _ : W → V, 1) ≤ N by simp [N])
    apply sum_le_sum
    intro g _
    by_cases h : j = i
    · simp [bad,h]
    · simp [bad,Ne.symm h,Function.update_of_ne h]
  by_contra no
  have b : count P ≤ ∑ g, ∑ i, ∑ j, bad i j g := by
    refine sum_le_sum fun g _ => ?_
    split
    next h =>
      have n : ¬ Function.Injective g := fun e => no ⟨g,h,e⟩
      unfold Function.Injective at n
      push Not at n
      obtain ⟨i,j,e,hij⟩ := n
      apply le_trans _ (single_le_sum (f := fun i => ∑ j, bad i j g)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
      apply le_trans _ (single_le_sum (f := fun j => bad i j g)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
      simp [bad,hij,e]
    next => exact Nat.zero_le _
  have ub : m * count P ≤ (Fintype.card W * Fintype.card W) * N := by
    apply (Nat.mul_le_mul_left m b).trans
    rw [sum_comm,mul_sum,mul_assoc,← card_univ (α := W)]
    have sm : ∀ u v : ℕ, u • v = u*v := by intros; rfl
    rw [← sm, ← sum_const]
    apply sum_le_sum
    intro i _
    rw [sum_comm,mul_sum]
    exact (sum_le_sum (fun j _ => one i j)).trans (by simp)
  have p : 0 < m := Nat.zero_lt_of_lt big
  have pN : 0 < N := by simpa [N,Fintype.card_fun] using Nat.pow_pos (n := Fintype.card W) p
  have e : m*N ≤ k*(Fintype.card W*Fintype.card W)*N := by
    apply (Nat.mul_le_mul_left m dense).trans
    rw [mul_left_comm,mul_assoc k]
    exact Nat.mul_le_mul_left _ ub
  exact (Nat.mul_lt_mul_of_pos_right big pN).not_ge e

variable [DecidableEq V]

def avoids (A : Finset (Finset W)) (S : Finset (Multiset V)) (g : W → V) :=
  ∀ a ∈ A, a.val.map g ∉ S

omit [Fintype W] [Fintype V] [DecidableEq V] in
lemma splitVertex (A : Finset (Finset W)) (S : Finset (Multiset V))
    (f : W → W) (x j : W) (fresh : ∀ y, f y ≠ j)
    (proper : ∀ a ∈ A, (a.val.map f).Nodup) :
    (∀ a ∈ A, (a.val.map (Function.update f x j)).Nodup) ∧
    ∀ (g : W → V) u v,
      avoids A S (Function.update g (f x) u ∘ f) →
      avoids A S (Function.update g (f x) v ∘ f) →
      avoids A S (Function.update (Function.update g (f x) u) j v ∘ Function.update f x j) := by
  constructor
  · intro a ha
    rw [Multiset.nodup_map_iff_inj_on a.nodup]
    intro y hy z hz h
    by_cases ey : y = x
    · subst y
      by_cases ez : z = x
      · exact ez.symm
      · rw [Function.update_self,Function.update_of_ne ez] at h
        exact (fresh z h.symm).elim
    by_cases ez : z = x
    · subst z
      rw [Function.update_of_ne ey,Function.update_self] at h
      exact (fresh y h).elim
    rw [Function.update_of_ne ey,Function.update_of_ne ez] at h
    exact (Multiset.nodup_map_iff_inj_on a.nodup).mp (proper a ha) y hy z hz h
  · intro g u v hu hv a ha
    by_cases h : x ∈ a
    · apply fun z => hv a ha ?_
      refine (Multiset.map_congr rfl ?_).symm ▸ z
      intro y hy
      by_cases e : y = x
      · subst y; simp
      have ne : f y ≠ f x := fun he => e
        ((Multiset.nodup_map_iff_inj_on a.nodup).mp (proper a ha) y hy x h he)
      simp [Function.update_of_ne e,Function.update_of_ne (fresh y),Function.update_of_ne ne]
    · apply fun z => hu a ha ?_
      refine (Multiset.map_congr rfl ?_).symm ▸ z
      intro y hy
      have ne : y ≠ x := fun e => h (e ▸ hy)
      simp [Function.update_of_ne ne,Function.update_of_ne (fresh y)]

omit [DecidableEq V] in
theorem blowup (A : Finset (Finset W)) (S : Finset (Multiset V))
    (r k : ℕ) (f : W → W)
    (rank : Fintype.card W ≤ (univ.image f).card + r)
    (proper : ∀ a ∈ A, (a.val.map f).Nodup)
    (dense : Fintype.card (W → V) ≤ k * count (fun g : W → V => avoids A S (g ∘ f)))
    (big : k^(2^r) * (Fintype.card W * Fintype.card W) < Fintype.card V) :
    ∃ g : W ↪ V, avoids A S g := by
  induction r generalizing f k
  all_goals
    by_cases h : Function.Injective f
    · obtain ⟨g,hg,hi⟩ := inject _ _ dense (lt_of_le_of_lt (Nat.mul_le_mul_right _
        (Nat.le_self_pow (Nat.pow_pos (by decide : 0 < 2)).ne' k)) big)
      exact ⟨⟨g ∘ f, hi.comp h⟩,hg⟩
    all_goals
      have ns : ¬Function.Surjective f := mt Finite.injective_iff_surjective.mpr h
      unfold Function.Surjective at ns
      push Not at ns
      obtain ⟨j,fresh⟩ := ns
      have hj : j ∉ univ.image f := by simp [fresh]
  · have := (card_lt_iff_ne_univ _).mpr (show univ.image f ≠ univ from
      fun e => hj (e.symm ▸ mem_univ j))
    omega
  · rename_i r ih
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,he,hne⟩ := h
    have sub : insert j (univ.image f) ⊆ univ.image (Function.update f x j) := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_image.mpr ⟨x,mem_univ _,Function.update_self _ _ _⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      by_cases ez : z = x
      · subst z
        exact mem_image.mpr ⟨y,mem_univ _,by rw [Function.update_of_ne hne.symm,he]⟩
      · exact mem_image.mpr ⟨z,mem_univ _,Function.update_of_ne ez _ _⟩
    have inc := card_le_card sub
    rw [card_insert_of_notMem hj] at inc
    obtain ⟨hp,hc⟩ := splitVertex A S f x j fresh proper
    refine ih (k*k) (Function.update f x j) (by omega) hp
      (clone _ _ (f x) j hc k dense (Nat.zero_lt_of_lt big)) ?_
    rw [pow_succ' 2, pow_mul,pow_two] at big
    exact big
