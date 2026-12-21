import Repair.Control
import Repair.Forecast
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

theorem incoherent_step (s : Finset I) (v : ∀ i, Dist (V i)) (P S : Rel V)
    (L : ℝ) (i : I) (hi : i ∉ s) (h : ∀ j ∈ insert i s, v j = w j)
    (hc : control w (insert i s) v P S L)
    (hg : grain v (insert i s) L) (m : ℕ) (hm : 0 < m)
    (hr : ready v (insert i s) S L m) (t : ℝ) (ht : 1 ≤ m*t)
    (q : Dist (V i)) (hq : ∀ a, 0 < q.p a → 1 ≤ (m:ℝ) * q.p a)
    (ha : risk (update v i q) S ≤ 2 * risk v S) (j : I) :
    incoherent w (profile i q P) j ≤ t^2 := by
  have hb := ready_step v s S L m i hi q hr ha
  have g := tiny _ (grain_step v i hi q m hq hg) hb ht hm
  have u : coupled w s v w v := ⟨fun j hj => (h _ (mem_insert_of_mem hj)).symm,
    fun _ _ => ⟨rfl,rfl⟩⟩
  refine (cross_risk w P i q m hq j).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (hc _ _ (coupled_update w s v w v u i q))
    (sq_nonneg (m:ℝ)))
  rw [mul_pow,mul_comm (L^2),mul_assoc] at g
  exact g

/-- One reconstruction on a new coordinate with a uniform bound on its edit cost. -/
def canFit (D : Finset I) (m : ℕ) (cost : ℝ) :=
  ∀ (s : Finset I) (v : ∀ i, Dist (V i)) (P S : Rel V)
    (L : ℝ) (i : I), i ∈ D → i ∉ s → (∀ j ∈ insert i s, v j = w j) →
    control w (insert i s) v P S L → grain v (insert i s) L → ready v (insert i s) S L m →
    ∃ (q : Dist (V i)) (F : V i → (V i → Prop) → Prop),
      (∀ a, 0 < q.p a → 1 ≤ (m:ℝ) * q.p a) ∧ risk (update v i q) S ≤ 2 * risk v S ∧
      (∀ a, Monotone (F a)) ∧
      (∀ a (u v : V i → Prop), (∀ b, 0 < q.p b → (u b ↔ v b)) → (F a u ↔ F a v)) ∧
      distEdit w P (extend i F P) ≤ cost

theorem iterate_fit (hw : ∀ i a, 0 < (w i).p a) {m : ℕ} {cost : ℝ}
    {D : Finset I} (fit : canFit w D m cost) (s : Finset I) (sub : s ⊆ D) (v : ∀ i, Dist (V i))
    (P S : Rel V) (L : ℝ) (h : ∀ j ∈ s, v j = w j)
    (hc : control w s v P S L) (hg : grain v s L) (hr : ready v s S L m) :
    ∃ T : Rel V, Ample univ T ∧ distEdit w P T ≤ s.card * cost := by
  induction s using Finset.induction_on generalizing P v L with
  | empty =>
    have h0 := grid_zero v hg S (by simpa only [ready,card_empty,pow_zero,one_mul] using hr)
    have g := hc w v ⟨by simp,fun _ _ => ⟨rfl,rfl⟩⟩
    rw [h0,mul_zero] at g
    exact ⟨P,ample_zero w hw P g,by simp [distEdit,Dist.mass]⟩
  | @insert i s hi ih =>
    obtain ⟨q,F,hq,ha,hF,hs,e⟩ := fit s v P S L i (sub (mem_insert_self _ _)) hi h hc hg hr
    have he : ∀ j ∈ s, update v i q j = w j := by
      intro j hj
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      exact (update_of_ne ne _ _).trans (h _ (mem_insert_of_mem hj))
    obtain ⟨T,hT,d⟩ := ih (fun _ h => sub (mem_insert_of_mem h)) _ _ _ he (control_step w s v P S L i hi q m hq F hF hs hc)
      (grain_step v i hi q m hq hg) (ready_step v s S L m i hi q hr ha)
    refine ⟨T,hT,(triangle w _ _ _).trans ((add_le_add e d).trans_eq ?_)⟩
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem repair_by_fit (hw : ∀ i a, 0 < (w i).p a) {m : ℕ} {cost : ℝ}
    (D : Finset I) (Z : ℝ) (hZ : 1 ≤ Z) (hg : grain w D Z)
    (fit : canFit w D m cost) (S : Rel V) (h : ready w D S Z m) :
    ∃ T : Rel V, Ample univ T ∧ distEdit w S T ≤ D.card * cost := by
  have hc : control w D w S S Z := by
    intro u v c
    have e : u = v := by
      funext j
      by_cases hj : j ∈ D
      · exact c.1 j hj
      exact (c.2 j hj).1.trans (c.2 j hj).2.symm
    rw [e]
    exact le_mul_of_one_le_left (mass_nn _ _) (one_le_pow₀ hZ)
  exact iterate_fit w hw fit D (Subset.refl D) w S S Z (fun _ _ => rfl) hc hg h

end Ferrers.Stab
