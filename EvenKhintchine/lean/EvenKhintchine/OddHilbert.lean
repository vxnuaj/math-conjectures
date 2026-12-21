import EvenKhintchine.HLoss

noncomputable section
namespace EK.Hilbert
open Filter Finset Cube Transition
universe u
variable {m : ℕ} {p q c : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def VectorWinner (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (q p c : ℝ) :=
  ∀ v : Fin (m+1) → H, unit v →
    momentH v p + (p-2)*(c*winPenalty q p v) ≤ Best m p

theorem winner_restrict [Nontrivial H] (h : VectorWinner H m q p c) : WinnerBound m q p c := by
  intro a ha
  obtain ⟨v,hv,_,he,_,ho,hl⟩ := embed H (a:=a) ha
  have ht (b : Fin (m+1) → ℝ) : Transition.cost (lengths v) b = Transition.cost a b := by
    simp only [Transition.cost,← hl,sq_abs,abs_abs]
  have hw := h v hv
  simpa only [he,winPenalty,(rank_zero hv).mpr ho,zero_add,winnerCost,padCost,ht] using hw

theorem odd_split :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ∀ p : ℝ, 2 < p → p < 3 → ∀ v : Fin (lengthO k) → H, unit v →
      momentH v p ≤ max (moment (flat (lengthO k)) p - (p-2)*(c * fullPenalty v))
        (moment (flat (lengthE k)) p - (p-2)*(c * padPenalty v)) := by
  obtain ⟨c,hc,hs⟩ := split_gap
  refine ⟨reduced c,reduced_pos hc,?_⟩
  filter_upwards [hs,lengthE_top.eventually (eventually_ge_atTop 2)] with k hk hm H _ _ p hp hu v hv
  exact split_lift hm hp (by linarith) hc (hk p hp hu) hv

theorem odd_winner :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ᶠ k in atTop,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H],
      ∀ q, Crossing (lengthE k) q → ∀ p ∈ Set.Ioo (2:ℝ) 3,
        VectorWinner H (lengthE k) q p (d * min 1 (phaseDistance k q p)) ∧
        ∀ c, VectorWinner H (lengthE k) q p c → c ≤ B * min 1 (phaseDistance k q p) := by
  obtain ⟨d,B,hd,hB,hs⟩ := sharp_winner
  refine ⟨reduced d,B,reduced_pos hd,hB,?_⟩
  filter_upwards [hs,lengthE_top.eventually (eventually_ge_atTop 2)] with k hk hm H _ _ _ q hq p hp
  obtain ⟨h1,h2⟩ := hk q hq p hp
  exact ⟨fun _ hv => winner_lift hm hp.1 (by linarith [hp.2]) hd
    (le_min zero_le_one (phaseDistance_nn ..)) (min_le_left ..) h1 hv,
    fun c hc => h2 c (winner_restrict hc)⟩

theorem odd_log :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k in atTop,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ∀ v : Fin (lengthO k) → H, unit v →
        entropyH v + d*padPenalty v ≤ entropy (flat (lengthE k)) ∧
        (entropyH v = entropy (flat (lengthE k)) ↔ OnLine v ∧ IsPad (lengths v)) := by
  obtain ⟨d,hd,hs⟩ := entropy_pad
  obtain ⟨K,c,q,hc,_,hk⟩ := uniform_odd
  refine ⟨reduced d,reduced_pos hd,?_⟩
  filter_upwards [hs,lengthE_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop K]
    with k h hm hk' H _ _ v hv
  refine ⟨pad_log_lift hm hd h hv,?_⟩
  have h1 : LogClaim (lengthE k) c := (hk k hk').2.1
  have h2 (a : Fin (lengthE k+1) → ℝ) (ha : energy a = 1) : entropy a ≤ entropy (flat (lengthE k)) ∧
      (entropy a = entropy (flat (lengthE k)) ↔ IsPad a) :=
    ⟨(le_add_of_nonneg_right (mul_nonneg hc.le (Transition.dist_nonneg a))).trans (h1 a ha).1,
      (h1 a ha).2⟩
  exact (lift_log (by omega) h2 (fun _ => support_pad (by omega)) hv).2

theorem odd_classification :
    ∀ᶠ k in atTop, ∀ q, Crossing (lengthE k) q →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ∀ p : ℝ, 2 < p → p < 3 → ∀ v : Fin (lengthO k) → H, unit v →
        momentH v p ≤ Best (lengthE k) p ∧
        (momentH v p = Best (lengthE k) p ↔ OnLine v ∧
          ((q ≤ p ∧ IsFlat (lengths v)) ∨ (p ≤ q ∧ IsPad (lengths v)))) := by
  obtain ⟨c,hc,hs⟩ := split_gap
  filter_upwards [hs] with k hk q hq H _ _ p hp hu v hv
  exact odd_of_classification (by unfold lengthE;omega) hp
    (classify hq hc hp hu ((hk p hp hu).gap hp hc.le)) hv
end EK.Hilbert
