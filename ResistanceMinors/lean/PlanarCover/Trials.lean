module
public import PlanarCover.Access
/-! Exact counting of colourings by changing one label. No product estimate is used. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X : Finset V} {f : V → ℚ} {u v : V}
variable {c d : V → Fin 3} {a : Fin 3} {k : ℕ}

def tick (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

lemma tick_yes {P : Prop} (h : P) : tick P = 1 := if_pos h
lemma tick_no {P : Prop} (h : ¬P) : tick P = 0 := if_neg h
lemma tick_nn (P : Prop) : 0 ≤ tick P := by unfold tick; split <;> norm_num

def relabel (u : V) (a b : Fin 3) (c : V → Fin 3) (x : V) :=
  if x = u then Equiv.swap a b (c x) else c x

lemma undo (u : V) (a b : Fin 3) : Function.Involutive (relabel u a b) := by
  intro c
  ext x
  by_cases e : x = u <;> simp [relabel,e]

variable [Fintype V]

lemma fair (u : V) (P : (V → Fin 3) → Prop)
    (s : ∀ c d : V → Fin 3, (∀ z, z ≠ u → c z = d z) → (P c ↔ P d)) (a : Fin 3) :
    ∑ c, tick (P c) = 3 * ∑ c, tick (P c ∧ c u = a) := by
  let h := fun b c => tick (P c ∧ c u = b)
  have eq (b : Fin 3) : ∑ c, h b c = ∑ c, h a c := by
    let e := (undo u a b).toPerm
    rw [← Equiv.sum_comp e (h b)]
    refine sum_congr rfl fun c _ => ?_
    have i : P (e c) ↔ P c := s _ _ (fun x n => if_neg n)
    have j : e c u = b ↔ c u = a := by
      change relabel u a b c u = b ↔ _
      rw [relabel,if_pos rfl]
      exact (Equiv.swap a b).apply_eq_iff_eq_symm_apply.trans (by simp)
    simp only [h,i,j]
  have t (c : V → Fin 3) : ∑ b, h b c = tick (P c) := by
    rw [sum_eq_single (c u) (fun b _ n => tick_no (fun e => n e.2.symm)) (by simp)]
    simp
  calc
    _ = ∑ c, ∑ b, h b c := sum_congr rfl fun c _ => (t c).symm
    _ = ∑ _b : Fin 3, ∑ c, h a c := by rw [sum_comm]; exact sum_congr rfl fun b _ => eq b
    _ = _ := by simp [h]

lemma fair_miss (u : V) (P : (V → Fin 3) → Prop)
    (s : ∀ c d : V → Fin 3, (∀ z, z ≠ u → c z = d z) → (P c ↔ P d)) (a : Fin 3) :
    ∑ c, tick (P c ∧ c u ≠ a) = 2 * ∑ c, tick (P c ∧ c u = a) := by
  have e : ∑ c, tick (P c) =
      (∑ c, tick (P c ∧ c u ≠ a)) + ∑ c, tick (P c ∧ c u = a) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold tick
    split_ifs <;> first | norm_num1; done | tauto
  linarith only [fair u P s a,e]

omit [Fintype V] [DecidableEq V] in
lemma count_ticks (S : Finset V) (P : V → Prop) [DecidablePred P] :
    ∑ x ∈ S, tick (P x) = ((S.filter P).card:ℚ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : P x
  · rw [tick_yes e,if_pos e]
  rw [tick_no e,if_neg e]

lemma expected_meeting (h : Solved G X A B f) (th : Thin G k) :
    ∑ c, ((meeting G X A B f c).card:ℚ) ≤ ∑ _c : V → Fin 3, (3*k:ℚ) := by
  have eq (c : V → Fin 3) : ((meeting G X A B f c).card:ℚ) =
      ∑ x, tick (x ∈ meeting G X A B f c) := by simp [count_ticks]
  have w (c : V → Fin 3) :
      ∑ x, tick (x ∈ meeting G X A B f c ∧ c x = 2) ≤ (k:ℚ) := by
    rw [count_ticks,← filter_filter]
    simpa using (show (((meeting G X A B f c).filter (fun x => c x = 2)).card:ℚ) ≤ k by
      exact_mod_cast white_count h th c)
  have id (x : V) := fair x (fun c => x ∈ meeting G X A B f c) (fun _ _ s => meeting_iff s) 2
  simp only [eq]
  rw [sum_comm,sum_congr rfl (fun x _ => id x),← mul_sum,sum_comm,mul_sum]
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (w c) (by norm_num)

lemma successes (G : V → Finset V) (A : Finset V) (f : V → ℚ)
    (a : Fin 3) (c : V → Fin 3) (v : V) :
    ∑ u, tick (eligible G A f a c u v ∧ c u = a) ≤ 1 := by
  by_cases s : ∃ u, eligible G A f a c u v ∧ c u = a
  · obtain ⟨u,i⟩ := s
    rw [sum_eq_single_of_mem u (mem_univ _) (fun _ _ n => tick_no (fun j => n (unique_success i j))),
      tick_yes i]
  push Not at s
  rw [sum_eq_zero (fun u _ => tick_no (fun j => s u j.1 j.2))]
  norm_num

lemma attempts (G : V → Finset V) (A : Finset V) (f : V → ℚ) (a : Fin 3) (v : V) :
    ∑ c, ∑ u, tick (eligible G A f a c u v ∧ c u ≠ a) ≤ ∑ _c : V → Fin 3, (2:ℚ) := by
  have id (u : V) := fair_miss u (fun c => eligible G A f a c u v)
      (fun _ _ s => eligible_iff s) a
  rw [sum_comm,sum_congr rfl (fun u _ => id u),← mul_sum,sum_comm,mul_sum]
  refine sum_le_sum fun c _ => ?_
  simpa using mul_le_mul_of_nonneg_left (successes G A f a c v) (show (0:ℚ) ≤ 2 by norm_num)

end Cover.Voltage.Slabs
end

