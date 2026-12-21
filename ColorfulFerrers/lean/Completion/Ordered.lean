import Completion.Comparison

/-! The reconstruction list is fixed before the first sample. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist Leave
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i)) {m : ℕ}

inductive Process (S : Rel V) (hm : 0 < m) (c : ℝ) :
    List I → (∀ i, Dist (V i)) → Rel V → Rel V → Prop
  | done (v : ∀ i, Dist (V i)) (P : Rel V) : Process S hm c [] v P P
  | step {i : I} {l : List I} {v : ∀ i, Dist (V i)} {P T : Rel V}
      (u : Fin m → V i) (F : V i → (V i → Prop) → Prop)
      (use : Compression.uses i (univ.image u) F)
      (selection : risk (update v i (empirical hm u)) S ≤ 2 * risk v S)
      (edit : distEdit w P (extend i F P) ≤ c)
      (later : Process S hm c l (update v i (empirical hm u)) (extend i F P) T) :
      Process S hm c (i :: l) v P T

variable {w} {hm : 0 < m} {v : ∀ i, Dist (V i)} {D : Finset I} {S P T : Rel V} {c : ℝ}
  {l : List I} {h : ℕ}

theorem Process.sum_cost (a : Process w S hm c l v P T) :
    distEdit w P T ≤ (l.length:ℝ) * c := by
  induction a with
  | done => simp [distEdit,Dist.mass]
  | @step i l v P T u F _ _ he _ ih =>
    refine (triangle w P _ T).trans ((add_le_add he ih).trans_eq ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
theorem process_order (hw : ∀ i a, 0 < (w i).p a) (hd : 2 ≤ D.card)
    (k : ℕ) (hk : 0 < k) (hg : grain w D k) (hr : ready w D S k m)
    (t : ℝ) (ht : 0 < t) (htm : 1 ≤ m*t)
    (nodup : l.Nodup) (sub : l.toFinset ⊆ D)
    (b : History w D S hm h l.toFinset v P) :
    ∃ T, Process w S hm (3*((D.card:ℝ)-1)*t + 6*k/(m*t^(D.card-2))) l v P T ∧
      Ample univ T := by
  induction l generalizing v P h with
  | nil =>
    rw [List.toFinset_nil] at b
    obtain ⟨_,g,r⟩ := b.parameters hg hr
    have z := grid_zero v g S (by simpa only [ready,card_empty,pow_zero,one_mul] using r)
    have hp := b.invariant.2.1
    rw [z,mul_zero] at hp
    exact ⟨P,.done v P,ample_zero w hw P hp⟩
  | cons i l ih =>
    rw [List.toFinset_cons] at b sub
    rw [List.nodup_cons] at nodup
    have hi : i ∉ l.toFinset := by simpa using nodup.1
    obtain ⟨_,g,r⟩ := b.parameters hg hr
    have hh := selected_half v S i hm
    rw [b.untouched i (mem_insert_self _ _)] at hh
    have hc : control w (insert i l.toFinset) v P S (k*(m:ℝ)^h) := by
      intro a z f
      refine (b.scale.2 a z f).trans (mul_le_mul_of_nonneg_right ?_ (mass_nn _ _))
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast hk))
    have sel := incoherent_step w _ v P S _ i hi b.untouched hc g m hm r t htm
    obtain ⟨a,F,ha,hF,cost⟩ := fit_event w hw P D hd i (sub (mem_insert_self _ _))
      k hk hg m hm t ht _ hh (fun u hu j _ => sel _ (empirical_min hm u) hu j)
    obtain ⟨T,his,good⟩ := ih nodup.2 (fun _ hj => sub (mem_insert_of_mem hj))
      (b.next hi a F hF ha)
    exact ⟨T,.step a F hF ha cost his,good⟩

theorem fixed_order (hw : ∀ i a, 0 < (w i).p a) (hd : 2 ≤ D.card)
    (k : ℕ) (hk : 0 < k) (hg : grain w D k) (K : ℕ) (hK : 0 < K)
    (hr : 2^D.card * (K:ℝ)^degree D.card * scaledRisk D.card k (risk w S) < 1)
    (nodup : l.Nodup) (axes : l.toFinset = D) :
    ∃ T, Process w S (Nat.mul_pos hk (pow_pos hK (D.card-1)))
      (3*((D.card:ℝ)+1)/K) l w S T ∧ Ample univ T ∧
      distEdit w S T ≤ budgetCost D.card / K := by
  let m := k*K^(D.card-1)
  have pos : 0 < m := Nat.mul_pos hk (pow_pos hK _)
  have small : ready w D S k m := by
    refine lt_of_eq_of_lt ?_ hr
    simp only [m,degree,scaledRisk,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_mul,pow_succ (a := (k:ℝ)^2)]
    ring
  have mt : 1 ≤ (m:ℝ)*(1/(K:ℝ)) := by
    unfold m
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (samples hd hK).1
  have init : History w D S pos 0 l.toFinset w S := by rw [axes]; exact .start
  obtain ⟨T,p,a⟩ := process_order hw hd k hk hg small _ (by positivity) mt nodup axes.le init
  have eq : 3*((D.card:ℝ)-1)*(1/(K:ℝ)) + 6*k/(m*(1/(K:ℝ))^(D.card-2)) =
      3*((D.card:ℝ)+1)/K := by
    rw [mul_add 3 (D.card:ℝ) 1,mul_one,← (samples hd hK).2,Nat.cast_sub hd]
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  rw [eq] at p
  refine ⟨T,p,a,p.sum_cost.trans_eq ?_⟩
  rw [← List.toFinset_card_of_nodup nodup,axes,budgetCost]
  ring

end Ferrers.Stab
