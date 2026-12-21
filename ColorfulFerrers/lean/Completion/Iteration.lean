import Completion.History

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Leave Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i))

/-- The empirical law does not increase the expected test probability. -/
theorem empirical_risk (S : Rel V) (i : I) {m : ℕ} (hm : 0 < m) :
    (draws (w i) m).avg (fun u => risk (update w i (empirical hm u)) S) ≤ risk w S := by
  let f := fun a b => ((tensor w).times (tensor w)).mass
    (fun z => failed univ S (update z.1 i a) (update z.2 i b))
  have hd : ∀ a b, f a a ≤ f a b :=
    fun a b => Dist.mass_mono _ fun z => bad_duplicate S i a b z.1 z.2
  let h : Fin (m+1) := 0
  have aux := hold_pair (w i) hm h f hd
  have e := remaining_avg (w i) h (fun u _ => pair (empirical hm u) f)
  simp only [Dist.const,empirical_remaining] at e
  rw [e] at aux
  have eq := split_risk w S i (w i)
  rw [update_eq_self] at eq
  conv_rhs => rw [eq]
  simp_rw [split_risk]
  exact aux

theorem selected_half (S : Rel V) (i : I) {m : ℕ} (hm : 0 < m) :
    1 / 2 ≤ (draws (w i) m).mass
      (fun u => risk (update w i (empirical hm u)) S ≤ 2 * risk w S) :=
  half_good _ _ (fun _ => mass_nn _ _) _ (mass_nn _ _) (empirical_risk w S i hm)

/-- The stronger invariant is available along an entire successful repair.
At every stage the remaining coordinates can be processed in any order. -/
theorem finish_history (hw : ∀ i a, 0 < (w i).p a) (D : Finset I)
    (hd : 2 ≤ D.card) (k : ℕ) (hk : 0 < k) {m : ℕ} {hm : 0 < m} (t : ℝ)
    (ht : 0 < t) (htm : 1 ≤ m*t) (hD : grain w D k) (S : Rel V)
    (s : Finset I) (sub : s ⊆ D) (h : ℕ) (v : ∀ i, Dist (V i)) (P : Rel V)
    (b : History w D S hm h s v P) (hg : grain v s (k*(m:ℝ)^h))
    (hr : ready v s S (k*(m:ℝ)^h) m) :
    ∃ (u : ∀ i, Dist (V i)) (T : Rel V),
      History w D S hm (h+s.card) ∅ u T ∧ Ample univ T ∧
      distEdit w P T ≤ s.card * (3 * ((D.card:ℝ) - 1) * t + 6*k / (m*t^(D.card-2))) := by
  induction s using Finset.induction_on generalizing v P h with
  | empty =>
    have z := grid_zero v hg S (by simpa only [ready,card_empty,pow_zero,one_mul] using hr)
    have hp := b.invariant.2.1
    rw [z,mul_zero] at hp
    exact ⟨v,P,by simpa using b,ample_zero w hw P hp,by simp [distEdit,Dist.mass]⟩
  | @insert i s hi ih =>
    have he := b.untouched i (mem_insert_self _ _)
    have hh := selected_half v S i hm
    rw [he] at hh
    let L := (k:ℝ)*(m:ℝ)^h
    have hc : control w (insert i s) v P S L := by
      intro u z c
      refine (b.scale.2 u z c).trans (mul_le_mul_of_nonneg_right ?_ (mass_nn _ _))
      rw [show L = (k:ℝ)*(m:ℝ)^h from rfl,mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast hk))
    have sel := incoherent_step w s v P S L i hi b.untouched hc hg m hm hr t htm
    obtain ⟨a,F,ha,hF,cost⟩ := fit_event w hw P D hd i (sub (mem_insert_self _ _))
      k hk hD m hm t ht _ hh (fun u hu j _ => sel _ (empirical_min hm u) hu j)
    have nx := b.next hi a F hF ha
    have grain' := grain_step v i hi _ m (empirical_min hm a) hg
    have ready' := ready_step v s S L m i hi _ hr ha
    have eq : (k:ℝ)*m^(h+1) = L*m := by simp only [L,pow_succ,mul_assoc]
    obtain ⟨u,T,history,ample,c⟩ := ih (fun _ hj => sub (mem_insert_of_mem hj))
      _ _ _ nx (by rw [eq]; exact grain') (by rw [eq]; exact ready')
    refine ⟨u,T,?_,ample,(triangle w _ _ _).trans ((add_le_add cost c).trans_eq ?_)⟩
    · rwa [card_insert_of_notMem hi,show h+(s.card+1)=h+1+s.card by omega]
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]


theorem history_repair (hw : ∀ i a, 0 < (w i).p a) (D : Finset I)
    (hd : 2 ≤ D.card) (k : ℕ) (hk : 0 < k) (g : grain w D k) (K : ℕ) (hK : 0 < K)
    (S : Rel V)
    (h : 2^D.card * (K:ℝ)^degree D.card * scaledRisk D.card k (risk w S) < 1) :
    ∃ (v : ∀ i, Dist (V i)) (T : Rel V),
      History w D S (Nat.mul_pos hk (pow_pos hK (D.card-1))) D.card ∅ v T ∧
      Ample univ T ∧ distEdit w S T ≤ budgetCost D.card / K := by
  let m := k*K^(D.card-1)
  have hm : 0 < m := Nat.mul_pos hk (pow_pos hK _)
  have hr : ready w D S k m := by
    refine lt_of_eq_of_lt ?_ h
    simp only [m,degree,scaledRisk,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_mul,pow_succ (a := (k:ℝ)^2)]
    ring
  have htm : 1 ≤ (m:ℝ)*(1/(K:ℝ)) := by
    unfold m
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (samples hd hK).1
  obtain ⟨v,T,his,amp,c⟩ := finish_history w hw D hd k hk (hm:=hm) _
    (by positivity) htm g S D (Subset.refl D) 0 w S .start (by simpa using g) (by simpa using hr)
  refine ⟨v,T,by simpa using his,amp,c.trans_eq ?_⟩
  conv_rhs => rw [budgetCost,mul_div_assoc,← (samples hd hK).2,Nat.cast_sub hd]
  simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

end Ferrers.Stab
