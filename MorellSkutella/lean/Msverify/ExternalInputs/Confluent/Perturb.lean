/- E11. Take the first event in the direction selected by the one-sided bound. -/
import Msverify.ExternalInputs.Confluent.State

namespace Msverify.Confluent
open DGG

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {g : A → ℤ} {δ : ℝ}

omit [Fintype V] [DecidableEq A] in
private theorem orient (hg : Legal v f U g) (hb : ∀ w, div u v g w = 0)
    (hne : ∃ a, g a ≠ 0) (upper : Bool) :
    ∃ h, Legal v f (fun _ => True) h ∧ (∀ w, div u v h w = 0) ∧
      (∃ a, h a ≠ 0) ∧ (upper = true → Legal v f U h) ∧
      (upper = false → Legal v f U (-h)) := by
  cases upper
  · refine ⟨-g, fun a => ?_, fun w => ?_, ?_, by simp, by simpa using hg⟩
    · rcases hg a with h|⟨h,hp⟩|⟨h,hp,_⟩ <;> simp [h] <;> assumption
    · have := hb w
      simp only [div,Pi.neg_apply,Finset.sum_neg_distrib] at this ⊢
      omega
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,by simpa using ha⟩
  refine ⟨g, fun a => ?_, hb, hne, fun _ => hg, by simp⟩
  rcases hg a with h|⟨h,hp⟩|⟨h,hp,_⟩ <;> simp [h] <;> assumption

/- A slide with every vertex protected has equality, so works for the actual U. -/
omit [Fintype V] [Fintype A] [Fintype I] [DecidableEq V] [DecidableEq A] in
private theorem exact_slide {i : I} {a : A} (hs : Slide v t d f (fun _ => True) i a) :
    Slide v t d f U i a :=
  ⟨hs.1,hs.2.1,fun _ => hs.2.2 trivial⟩

omit [Fintype V] [DecidableEq A] in
private theorem edit_state (H : State u v t d D f U) (no : Stuck v t d f U)
    (hg : Legal v f (fun _ => True) g) (hb : ∀ w, div u v g w = 0)
    (hs : Step v t d f g δ) : State u v t d D (edit f g δ) U := by
  have stuck : Stuck v t d f (fun _ => True) := fun i a h => no i a (exact_slide h)
  have hn (a) : 0 ≤ edit f g δ a := by
    rcases hg a with he|⟨he,_⟩|⟨he,_⟩
    · simpa [edit,he] using H.nonneg a
    · simp [edit,he,hs.2.1 _ he]
    simp [edit,he]
    linarith [H.nonneg a,hs.1]
  refine ⟨H.pos,H.limit,hn,fun w => ?_,fun a hp => H.down a (positive_edit hg a hp),
    fun w hw a b ha hb hp hq =>
      H.unary w hw a b ha hb (positive_edit hg a hp) (positive_edit hg b hq),?_,?_⟩
  · rw [supply,edit_balance hb]
    exact H.available w
  · intro i hu he a ha
    have hz := H.sink i hu (no_new hg stuck hs i he) a ha
    exact le_antisymm (le_of_not_gt fun hp => (positive_edit hg a hp).ne' hz) (hn a)
  intro w hw i j hi hj he he'
  apply H.unique w hw i j hi hj
  · subst w
    exact no_new hg stuck hs i he
  rw [← hj] at he' ⊢
  exact no_new hg stuck hs j he'

omit [Fintype V] [DecidableEq A] in
private theorem undo_edit (hg : Legal v f (fun _ => True) g)
    (hb : ∀ w, div u v g w = 0) (hs : Step v t d f g δ)
    (hu : upper = true → Legal v f U g) (hl : upper = false → Legal v f U (-g))
    (low : ∀ a, 0 < f a → U (v a) → f a < D)
    (r : Result u v t d D (edit f g δ) U upper) : Result u v t d D f U upper := by
  obtain ⟨G,h⟩ := r
  refine ⟨G,h.nonneg,h.confluent,h.localSupply,
    fun w => (h.div_eq w).trans (edit_balance hb _ _ w),?_,?_,h.cap,?_⟩
  · intro i a ha
    apply h.zero
    have hz := hg a
    simp [ha] at hz
    simp [edit,hz,ha]
  · intro eq a
    have hlt := h.above eq a
    rcases hu eq a with he|⟨he,_⟩|⟨_,hp,hm⟩
    · simpa [edit,he] using hlt
    · simp [edit,he] at hlt
      linarith [hs.1]
    exact (h.cap eq a hm).trans_lt (lt_add_of_pos_left D hp)
  intro eq a
  have hlt := h.below eq a
  rcases hl eq a with he|⟨he,_⟩|⟨_,hp,hm⟩
  · simp at he
    simpa [edit,he] using hlt
  · have hn : g a = -1 := by simp only [Pi.neg_apply] at he; omega
    simp [edit,hn] at hlt
    linarith [hs.1]
  exact (sub_neg.mpr (low a hp hm)).trans_le (Finset.sum_nonneg fun i _ => h.nonneg i a)

theorem perturb (hr : ∀ e, ρ (u e) < ρ (v e)) (H : State u v t d D f U)
    (no : Stuck v t d f U) (low : ∀ a, 0 < f a → U (v a) → f a < D)
    (ex : ∃ a, 0 < f a)
    (next : ∀ a r z k, Turn u v f U a r z k → ∃ b w l, b ≠ a ∧ Turn u v f U b z w l)
    (ih : Smaller u v I D ρ upper (size ρ t f))
    (slide : ∀ (t' : I → V) d' f' U', size ρ t' f' ≤ size ρ t f → State u v t' d' D f' U' →
      ∀ i a, Slide v t' d' f' U' i a → Result u v t' d' D f' U' upper) :
    Result u v t d D f U upper := by
  obtain ⟨g,hg,hb,hne⟩ := alternating ex next
  obtain ⟨h,hh,hd,hn,hu,hl⟩ := orient hg hb hne upper
  obtain ⟨δ,hs⟩ := step_exists hh (has_forward hr hh hd hn) t d
  have H' := edit_state H no hh hd hs
  apply undo_edit hh hd hs hu hl low
  rcases progress hh hs ρ with lt|⟨le,i,a,move⟩
  · exact ih _ _ _ _ lt H'
  exact slide _ _ _ _ le H' i a (exact_slide move)

end Msverify.Confluent
