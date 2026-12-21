import Completion.Sampling

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist Leave
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i))

theorem incoherent_self (P : Rel V) (i : I) (q : Dist (V i)) :
    incoherent w (profile i q P) i = 0 := by
  rw [incoherent_pair]
  have h (x y : Point V) : profile i q P x (update x i (y i)) := by
    intro c _ hc
    simpa only [update_idem] using hc
  simp only [Dist.mass,h,not_true,false_and,if_false,Dist.const]

/-- Lemma 8.3. The event selects ordered samples. The choice of sample
and the monotone output functions are simultaneous. -/
theorem fit_event (hw : ∀ i a, 0 < (w i).p a) (P : Rel V)
    (D : Finset I) (hd : 2 ≤ D.card) (i : I) (hi : i ∈ D)
    (k : ℕ) (hk : 0 < k) (hg : grain w D k) (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : 0 < t) (event : (Fin m → V i) → Prop)
    (half : 1 / 2 ≤ (draws (w i) m).mass event)
    (ok : ∀ u, event u → ∀ j, j ≠ i →
      incoherent w (profile i (empirical hm u) P) j ≤ t^2) :
    ∃ (u : Fin m → V i) (F : V i → (V i → Prop) → Prop), event u ∧
      Compression.uses i (univ.image u) F ∧
      distEdit w P (extend i F P) ≤ 3 * ((D.card : ℝ) - 1) * t +
        6 * k / (m * t^(D.card - 2)) := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (D.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  have sel : ∃ u, event u ∧ heavyPairs w i j (empirical hm u) P t ≤ 6 / (m:ℝ) := by
    apply select_event (w i) hm event half (holdCost w P i j t)
    intro x
    by_cases ex : ∃ l, event (remaining l x)
    · obtain ⟨l,hl⟩ := ex
      have z := ok _ hl j ne
      rw [empirical_remaining] at z
      have g (a b : Fin (m+1)) (h : a ≠ b) : 0 < (training hm a x).p (x b) :=
        lt_of_lt_of_le (by positivity) (atom hm a x b h)
      refine le_trans ?_ (holdCost_sum w P i j t ht x _ g l z)
      exact sum_le_sum fun _ _ => by split <;> [exact le_rfl;exact holdCost_nn ..]
    push Not at ex
    simp [ex]
  obtain ⟨u,hu,hcost⟩ := sel
  let q := empirical hm u
  have hb (l : I) : incoherent w (profile i q P) l ≤ t^2 := by
    by_cases e : l = i
    · rw [e,incoherent_self]; exact sq_nonneg _
    exact ok u hu l e
  refine ⟨u,forecast w D k i j q P t,hu,⟨forecast_mono w D k i j q P t,?_⟩,?_⟩
  · intro a f g h
    exact forecast_support w D k i j q P t a f g fun b hq =>
      h b (by simpa using (empirical_support hm u b).mp hq)
  have nz : 0 < (k:ℝ) := by positivity
  refine (forecast_error w D k nz (fix_axes w D _ (by exact_mod_cast hk) hg hw)
    i j hi mem ne q P ht hb).trans ?_
  refine add_le_add ?_ ((div_le_div_of_nonneg_right hcost
    (div_pos (pow_pos ht (D.card-2)) nz).le).trans_eq ?_)
  · rw [Nat.cast_sub hd]; norm_num; linarith
  field_simp

end Ferrers.Stab
