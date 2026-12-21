import Completion.Power
import Completion.Hamming

/-! Theorem 1.5 with ordinary graph paths and a literal edit minimum. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
open Stab Signed Stab.Pivot
variable {V : Fin 3 → Type} [∀ i, DecidableEq (V i)]

theorem hamming_three (p q : Point V) :
    hammingDist p q = hamming (Pivot.coords V p) (Pivot.coords V q) := by
  rw [hammingDist,card_filter,Fin.sum_univ_three]
  simp only [hamming,mismatch,Pivot.coords,Equiv.coe_fn_mk]
  split_ifs <;> grind

theorem to_grid_path {S : Rel V} {x y : Point V} (p : (gridGraph V).Walk x y)
    (hp : ∀ z ∈ p.support, S z) : GridPath (array S) (Pivot.coords V x) (Pivot.coords V y) p.length := by
  induction p with
  | nil =>
    apply GridPath.stop
    simpa only [array,Equiv.symm_apply_apply] using hp _ (List.mem_singleton_self _)
  | @cons x z y h p ih =>
    rw [SimpleGraph.Walk.support_cons,List.forall_mem_cons] at hp
    exact GridPath.step (by simpa only [array,Equiv.symm_apply_apply] using hp.1)
      ((hamming_three x z).symm.trans h) (ih hp.2)

theorem of_grid_path {S : Rel V} {x y : Cell (V 0) (V 1) (V 2)} {n : ℕ}
    (p : GridPath (array S) x y n) :
    ∃ q : (gridGraph V).Walk ((Pivot.coords V).symm x) ((Pivot.coords V).symm y),
       q.length = n ∧ ∀ z ∈ q.support, S z := by
  induction p with
  | stop h => exact ⟨.nil,rfl,by simpa using (show S _ from h)⟩
  | @step a b c n h move _ ih =>
    obtain ⟨q,hq,s⟩ := ih
    have adj : (gridGraph V).Adj ((Pivot.coords V).symm a) ((Pivot.coords V).symm b) := by
      change hammingDist _ _ = 1
      rw [hamming_three,Equiv.apply_symm_apply,Equiv.apply_symm_apply,move]
    exact ⟨q.cons adj,by simp [hq],by rw [SimpleGraph.Walk.support_cons,List.forall_mem_cons];exact ⟨h,s⟩⟩

theorem isometric_iff (S : Rel V) : Isometric S ↔ IsometricSet (array S) := by
  constructor
  · intro g a b ha hb
    obtain ⟨q,_,h,s⟩ := g _ _ ha hb
    have p := to_grid_path q s
    rw [h,graph_distance,hamming_three,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at p
    exact p
  intro g x y hx hy
  have p := g (Pivot.coords V x) (Pivot.coords V y)
    (by simpa only [array,Equiv.symm_apply_apply] using hx)
    (by simpa only [array,Equiv.symm_apply_apply] using hy)
  have q := of_grid_path p
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,← hamming_three,← graph_distance] at q
  obtain ⟨w,hw,s⟩ := q
  exact ⟨w,w.isPath_of_length_eq_dist hw,hw,s⟩

variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)

theorem enlargement (A : Rel V) (g : Isometric A) :
    let p := normal w hw
    ∃ U, BoxTest U ∧ (∀ x, A x → U x) ∧
      (∑ x ∈ univ.filter (fun x => U x ∧ ¬A x), Stab.wt p x)^4 ≤ 64^4 * beta p A := by
  obtain ⟨U,a,h,c⟩ := enlarge (asDist _ (normal_full w hw)) (normal w hw).pos A
    ((isometric_iff A).mp g)
  rw [edit_eq,risk_eq] at c
  refine ⟨U,(box_test_iff U).mpr a,h,?_⟩
  rw [beta_eq,show (∑ x ∈ univ.filter (fun x => U x ∧ ¬A x), Stab.wt (normal w hw) x) =
      Stab.edits (normal w hw) A U from ?_]
  · exact c
  rw [sum_filter,Stab.edits]
  refine sum_congr rfl fun x _ => ?_
  have := h x
  split_ifs <;> tauto

theorem isometry (e : Fin 3 ≃ Fin (Fintype.card (Fin 3))) (S : Rel V)
    (g : Isometric S ∨ Isometric (fun x => ¬S x)) :
    let p := normal w hw
    let r := R e w hw S
    rho p S ^ 4 ≤ 64^4 * beta p S ∧
    (0 < H p S → rho p S ^ 4 ≤ 11 * 64^4 * (1-r) ∧
      (0 < r → rho p S ^ 4 ≤ 10 * 64^4 * (-Real.log r))) := by
  have h : eitherSide S := g.imp (isometric_iff _).mp (isometric_iff _).mp
  obtain ⟨T,a,b⟩ := isometric_removal w hw S h
  dsimp only
  rw [beta_eq]
  refine ⟨(pow_le_pow_left₀ (rho_nn _ _) (rho_le _ _ _ a) 4).trans b,?_⟩
  let o := Classical.arbitrary (Point V)
  rw [H_eq _ o,R_eq o]
  intro pos
  obtain ⟨U,f,d,l⟩ := isometric_stability w hw o S h pos
  have cost := pow_le_pow_left₀ (rho_nn (normal w hw) S) (rho_le _ _ _ f) 4
  exact ⟨cost.trans d,fun hr => cost.trans (l hr)⟩

/-- A single strict example defeats all three bounds with the specified
smaller power. Isometry is imposed on the allowed family. -/
theorem sharp_isometry (a c : ℝ) (ha : 0 < a) (hu : a < 4) (hc : 0 < c) :
    ∃ n : ℕ, ∃ _hn : NeZero n, ∃ S : Rel (Layer.V (Fin 3) n),
      let p := Layer.law (Fin 3) n
      let r := R (canonical _) (Layer.units _ _) (fun _ _ => one_pos) S
      Isometric (fun z => ¬ S z) ∧ 0 < H p S ∧ 0 < r ∧ r < 1 ∧
      -Real.log r < c * rho p S ^ a ∧
      1 - r < c * rho p S ^ a ∧ beta p S < c * rho p S ^ a := by
  obtain ⟨t,ht,g,hp,hr,hs,h⟩ := optimal_four_iso a (c/10) ha hu (by positivity)
  let k := Layer.stairs 2 t
  let o : Point (Layer.V (Fin 3) (Layer.size 2 t)) := fun _ => (0,0)
  let S := Layer.family k
  let p := Layer.law (Fin 3) (Layer.size 2 t)
  have ph : 0 < H p S := by
    rw [H_eq _ o]
    simpa only [p,o,S,k,Layer.law,Hbox_eq] using! hp
  have pr : 0 < uniformRatio k (canonical _) := by rw [quotient_eq k _ o];exact hr
  have sr : uniformRatio k (canonical _) < 1 := by rw [quotient_eq k _ o];exact hs
  obtain ⟨T,ht',e⟩ := nearest p S
  have z : -Real.log (uniformRatio k (canonical _)) < c/10 * rho p S ^ a := by
    rw [e,quotient_eq k _ o]
    linarith only [(Real.lt_log_iff_exp_lt hr).mpr (h T ht')]
  have f : beta p S ≤ 10 * (-Real.log (uniformRatio k (canonical _))) := by
    have t := (probabilities (Layer.units _ _) (fun _ _ => one_pos) S (canonical _) ph).2 pr
    norm_num at t
    rw [mul_neg]
    exact t
  have l := Real.log_neg pr sr
  refine ⟨Layer.size 2 t,inferInstance,S,(isometric_iff _).mpr g,ph,pr,sr,?_,?_,?_⟩
  · linarith only [z,l]
  · linarith only [z,l,Real.log_le_sub_one_of_pos pr]
  · linarith only [z,f]

end Ferrers.Article
