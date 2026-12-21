/- A path reserve with a fixed reduction at one terminal.
Adapted from Msverify.K3.Lead.strict and Lead.margin. -/
import Msverify.K3.Independent.StrictLead

namespace Msverify.K3.Price

open Finset

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {d : Fin 3 → ℝ}
    {i k : Fin 3} {δ : ℝ}

/-- The weak oracle uses the same graph, priced index, and reduction δ
throughout. The unique largest demand may be at the priced head. -/
theorem unique
    (solve : ∀ g : Fin 3 → ℝ, ∀ z : A → ℝ, (∀ j, 0 < g j) → 2*δ < g i →
      FractionalMultiflow u v s t (Lead.lower g i δ) z →
      ∃ p : Routing u v s t, (∀ j, Omit.Supported z (p j)) ∧
        ∀ a, |routingLoad u v g p a - z a| ≤ C1.largest g)
    (nt : ∀ j, t j ≠ s) (hd : ∀ j, 0 < d j) (hδ : 0 ≤ δ) (half : 2*δ < d i)
    (hx : FractionalMultiflow u v s t (Lead.lower d i δ) x)
    (uniq : ∀ j, j ≠ k → d j < d k) :
    ∃ p : Routing u v s t, (∀ j, Omit.Supported x (p j)) ∧
      ∀ a, |routingLoad u v d p a - x a| < C1.largest d := by
  have pos (j) : 0 < Lead.lower d i δ j := by
    by_cases h : j = i
    · subst j
      simp [Lead.lower]
      linarith
    simpa [Lead.lower,h] using hd j
  obtain ⟨P,hP⟩ := RealDecomposition.supported_path u v hx
    (fun j => (pos j).le) k (pos k) (nt k)
  obtain ⟨q,hq,cover⟩ := Lead.cover (t := t) (i := k) P (x := x)
    (fun a ha => hP a ((P.flow_eq_one_iff_mem a).mp ha))
  let f : Option (Fin 3 ⊕ A) → ℝ
    | none => d i - 2*δ
    | some (.inl j) => if j = k then d k else d k - d j
    | some (.inr a) => if 0 < x a then x a else d k
  have good (j) : 0 < f j := by
    rcases j with _|j
    · exact sub_pos.mpr half
    rcases j with j|a
    · by_cases h : j = k
      · simpa [f,h] using hd k
      simpa [f,h] using sub_pos.mpr (uniq _ h)
    simp only [f]
    split <;> first | assumption | exact hd k
  obtain ⟨j,_,hj⟩ := exists_min_image univ f univ_nonempty
  let N := (Fintype.card (Option A) : ℝ)
  have big : 0 < N := by simp [N]; positivity
  let ε := (f j / 2) / N
  have ep : 0 < ε := div_pos (half_pos (good j)) big
  let w := N * ε
  have small (l) : w < f l := by
    unfold w ε
    rw [mul_div_cancel₀ _ big.ne']
    exact (half_lt_self (good j)).trans_le (hj l (mem_univ _))
  have cap : w < d k := by simpa [f] using small (some (.inl k))
  have remain : 2*δ < Lead.lower d k w i := by
    by_cases h : i = k
    · have room : w < d i - 2*δ := small none
      simp [Lead.lower,h] at room ⊢
      linarith
    simpa [Lead.lower,h] using half
  have valid (l) : 0 < Lead.lower d k w l := by
    by_cases h : l = k
    · simpa [Lead.lower,h] using sub_pos.mpr cap
    simpa [Lead.lower,h] using hd l
  have top : C1.largest (Lead.lower d k w) ≤ d k - w := by
    apply sup'_le
    intro l _
    by_cases h : l = k
    · simp [Lead.lower,h]
    have gap := small (some (.inl l))
    simp [f,h] at gap
    simp [Lead.lower,h]
    linarith
  have room (a) (ha : 0 < x a) : w ≤ x a := by
    simpa [f,ha] using (small (some (.inr a))).le
  have reduced := Lead.remove ep hx hq room
  have commute : Lead.lower (Lead.lower d i δ) k w =
      Lead.lower (Lead.lower d k w) i δ := by
    funext l
    unfold Lead.lower
    exact sub_right_comm _ _ _
  change FractionalMultiflow u v s t (Lead.lower (Lead.lower d i δ) k w) _ at reduced
  rw [commute] at reduced
  obtain ⟨r,supp,hr⟩ := solve _ _ valid remain reduced
  have keep (l) : Omit.Supported x (r l) := fun a ha =>
    (Lead.bounds ep hq a).1.trans_lt (sub_pos.mp (supp l a ha))
  refine ⟨r,keep,fun a => ?_⟩
  have e₁ := (hr a).trans top
  have e₂ := Lead.error (d := d) ep r a (cover _ (keep k) a)
  change |routingLoad u v (Lead.lower d k w) r a - (x a - Lead.portion q ε a)| ≤ d k - w at e₁
  change |routingLoad u v d r a - routingLoad u v (Lead.lower d k w) r a -
    Lead.portion q ε a| ≤ w - ε at e₂
  have high : d k ≤ C1.largest d := le_sup' d (mem_univ k)
  rw [abs_le] at e₁ e₂
  rw [abs_lt]
  constructor <;> linarith

end Msverify.K3.Price
