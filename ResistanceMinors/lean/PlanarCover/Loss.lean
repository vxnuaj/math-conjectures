module
public import PlanarCover.Trials
/-! A simultaneous bound for the two current losses and the number of two-sided accesses. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X : Finset V} {f : V → ℚ} {u v : V} {r : V → ℕ}
variable {c : V → Fin 3} {a : Fin 3} {k : ℕ}

def leak (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (a : Fin 3)
    (c : V → Fin 3) (u v : V) :=
  tick (v ∈ interior X A B ∧ Access G A f a c u ∧ ¬Access G A f a c v) * flow G f u v

lemma leak_nn : 0 ≤ leak G X A B f a c u v := mul_nonneg (tick_nn _) (flow_nn ..)

lemma leak_eq (i : v ∈ interior X A B) (p : Access G A f a c u) (n : ¬Access G A f a c v) :
    leak G X A B f a c u v = flow G f u v := by
  rw [leak,tick_yes ⟨i,p,n⟩,one_mul]

variable [Fintype V]

lemma leak_charge : leak G X A B f a c u v ≤
    tick (eligible G A f a c u v ∧ c u ≠ a) * incoming G f v := by
  have z := mul_nonneg (tick_nn (eligible G A f a c u v ∧ c u ≠ a)) (incoming_nn G f v)
  rcases (flow_nn G f u v).eq_or_lt with e|e
  · rw [leak,← e,mul_zero]
    exact z
  by_cases h : v ∈ interior X A B ∧ Access G A f a c u ∧ ¬Access G A f a c v
  · rw [leak,tick_yes h,tick_yes (failed e h.2.1 h.2.2),one_mul,one_mul]
    exact incoming_ge ..
  rw [leak,tick_no h,zero_mul]
  exact z

def loss (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (a : Fin 3) (c : V → Fin 3) :=
  ∑ v, ∑ u, leak G X A B f a c u v

lemma loss_nn : 0 ≤ loss G X A B f a c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => leak_nn

lemma loss_eq (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (a : Fin 3) (c : V → Fin 3) :
    loss G X A B f a c = ∑ v ∈ interior X A B, ∑ u, leak G X A B f a c u v := by
  symm
  refine sum_subset (subset_univ _) fun v _ n => sum_eq_zero fun u _ => ?_
  rw [leak,tick_no (fun j => n j.1),zero_mul]

lemma leak_bound (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (a : Fin 3) (v : V) :
    ∑ c, ∑ u, leak G X A B f a c u v ≤ ∑ _c : V → Fin 3, 2 * incoming G f v := by
  refine le_trans (sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => leak_charge))) ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (attempts G A f a v) (incoming_nn ..)

lemma expected_loss (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) (a : Fin 3) :
    ∑ c, loss G X A B f a c ≤ ∑ _c : V → Fin 3, (36*k:ℚ) := by
  simp only [loss_eq]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun v _ => leak_bound G X A B f a v) ?_
  rw [sum_comm]
  refine sum_le_sum fun _ _ => ?_
  rw [← mul_sum]
  linarith only [maximal_current h o cl th]

theorem two_sides (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) :
    ∃ c : V → Fin 3, (meeting G X A B f c).card ≤ 15*k/2 ∧
      loss G X A B f 0 c + loss G X B A (flipV f) 1 c ≤ 120*k := by
  have w := mul_le_mul_of_nonneg_left (expected_meeting h th) (show (0:ℚ) ≤ 16 by norm_num)
  rw [mul_sum,mul_sum] at w
  have e := add_le_add w
    (add_le_add (expected_loss h o cl th 0) (expected_loss h.dual o.flip cl th 1))
  simp only [← sum_add_distrib] at e
  obtain ⟨c,_,i⟩ := exists_le_of_sum_le univ_nonempty e
  have p : 0 ≤ loss G X A B f 0 c := loss_nn
  have q : 0 ≤ loss G X B A (flipV f) 1 c := loss_nn
  have a : ((meeting G X A B f c).card:ℚ)*2 ≤ 15*k := by linarith only [i,p,q]
  have b : (0:ℚ) ≤ (meeting G X A B f c).card := by positivity
  exact ⟨c,(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by exact_mod_cast a),by linarith only [i,b]⟩

end Cover.Voltage.Slabs
end

