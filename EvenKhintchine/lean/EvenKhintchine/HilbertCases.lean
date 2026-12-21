import EvenKhintchine.PosJensen

noncomputable section
namespace EK.Hilbert
open Real Finset Cube Transition
variable {n m : ℕ} {p q L : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {P : (Fin n → ℝ) → Prop}

theorem lift_max (hn : 0 < n) (hp : 2 < p)
    (hb : ∀ a, energy a = 1 → moment a p ≤ L ∧ (moment a p = L ↔ P a))
    (he : ∀ a, P a → EqualSupport a) (hv : unit v) :
    momentH v p ≤ L ∧ (momentH v p = L ↔ OnLine v ∧ P (lengths v)) := by
  obtain ⟨m,M,h⟩ := represent hn v hv
  obtain ⟨d,hd,h1⟩ := M.positive hp
  rw [h.mass_eq] at h1
  obtain ⟨hl,hs⟩ := h.strict hv hd (f:=fun a => moment a p) h1
    (fun a ha => (hb a ha).1) (fun a ha he' => he a ((hb a ha).2.mp he'))
  refine ⟨hl,fun ht => ⟨hs ht,(hb (lengths v) hv).2.mp ?_⟩,?_⟩
  · rw [← (hs ht).mass_eq,ht]
  · rintro ⟨h2,h3⟩
    rw [h2.mass_eq]
    exact (hb (lengths v) hv).2.mpr h3

theorem lift_log (hn : 0 < n)
    (hb : ∀ a, energy a = 1 → entropy a ≤ L ∧ (entropy a = L ↔ P a))
    (he : ∀ a, P a → EqualSupport a) (hv : unit v) :
    entropyH v ≤ L ∧ (entropyH v = L ↔ OnLine v ∧ P (lengths v)) := by
  obtain ⟨m,M,h⟩ := represent hn v hv
  have h1 : entropyH v + (1/20)*M.variance ≤ M.mean (fun j => entropy (M.a j)) := by
    linarith only [h.log_jensen]
  obtain ⟨hl,hs⟩ := h.strict hv (by norm_num : (0:ℝ) < 1/20) (f:=entropy) h1
    (fun a ha => (hb a ha).1) (fun a ha he' => he a ((hb a ha).2.mp he'))
  refine ⟨hl,fun ht => ⟨hs ht,(hb (lengths v) hv).2.mp ?_⟩,?_⟩
  · rw [← (hs ht).entropy_eq,ht]
  · rintro ⟨h2,h3⟩
    rw [h2.entropy_eq]
    exact (hb (lengths v) hv).2.mpr h3

private theorem even_ge (hn : 0 < n) (he : Even n) : 2 ≤ n := by
  obtain ⟨j,hj⟩ := he;omega

theorem even (hn : 0 < n) (he : Even n) (hp : 2 < p) (hu : p < 3) (hv : unit v) :
    momentH v p ≤ moment (flat n) p ∧
    (momentH v p = moment (flat n) p ↔ OnLine v ∧ IsFlat (lengths v)) :=
  lift_max hn hp (P:=IsFlat) (EK.even n hn he p hp hu)
    (fun _ => support_flat (even_ge hn he)) hv

def LogEven (a : Fin n → ℝ) := IsFlat a ∨ (n = 4 ∧ IsPair a)

theorem scalar_log_even (hn : 0 < n) (he : Even n) (a : Fin n → ℝ) (ha : energy a = 1) :
    entropy a ≤ entropy (flat n) ∧ (entropy a = entropy (flat n) ↔ LogEven a) := by
  refine ⟨EK.log_of_sharp hn (EK.even n hn he) a ha,?_⟩
  have h : n=2 ∨ n=4 ∨ 6≤n := by obtain ⟨j,hj⟩ := he;omega
  unfold LogEven
  rcases h with rfl|rfl|h
  · simpa using logarithmic_two_eq a ha
  · simpa using logarithmic_four_eq a ha
  · simpa [show n ≠ 4 by omega] using logarithmic_eq h he a ha

theorem log_even (hn : 0 < n) (he : Even n) (hv : unit v) :
    entropyH v ≤ entropy (flat n) ∧
    (entropyH v = entropy (flat n) ↔ OnLine v ∧ LogEven (lengths v)) := by
  refine lift_log hn (scalar_log_even hn he) ?_ hv
  rintro a (h|⟨_,h⟩)
  · exact support_flat (even_ge hn he) h
  · exact support_pair h

theorem log_three {v : Fin 3 → H} (hv : unit v) :
    entropyH v ≤ log 2/2 ∧ (entropyH v = log 2/2 ↔ OnLine v ∧ IsPair (lengths v)) :=
  lift_log (by decide) (P:=IsPair) logarithmic_three (fun _ => support_pair) hv

theorem odd_of_classification (hm : 2 ≤ m) (hp : 2 < p)
    (hc : Classification m q p) {v : Fin (m+1) → H} (hv : unit v) :
    momentH v p ≤ Best m p ∧ (momentH v p = Best m p ↔ OnLine v ∧
      ((q ≤ p ∧ IsFlat (lengths v)) ∨ (p ≤ q ∧ IsPad (lengths v)))) := by
  refine lift_max (by omega) hp
    (P:=fun a => (q ≤ p ∧ IsFlat a) ∨ (p ≤ q ∧ IsPad a)) hc ?_ hv
  rintro a (⟨_,h⟩|⟨_,h⟩)
  · exact support_flat (by omega) h
  · exact support_pad hm h

end EK.Hilbert
