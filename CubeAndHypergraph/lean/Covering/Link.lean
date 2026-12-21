import Covering.Model
/-! A nonlinear inequality for projection to a visible factor. -/
open Finset Filter Topology
noncomputable section
namespace Covers.Lower
open Classical Law
variable {D W V : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    (R : Finset (Finset D)) (A : Finset (Finset W)) (B : Finset (Finset V))
    (φ : D → W ⊕ V) {t u r s : ℕ}

/-- A local implication on the template. The right-hand side counts
distinct visible edges. -/
def projects (t u : ℕ) :=
  ∀ P : Multiset (W ⊕ V) → Prop, accepted R t φ P →
    u ≤ (B.filter fun b => ∃ a : ↥A, P (combine a.val.val b.val)).card

def checkLink {l n : ℕ} (P : Multiset (Fin l ⊕ Fin n) → Prop) (g : W → Fin l)
    (b : Multiset (Fin n)) := ∃ a : ↥A, P (combine (a.val.val.map g) b)

variable (hφ : ∀ x ∈ R, (x.val.map φ).Nodup) (proj : projects R A B φ t u)
    (hR : ∀ x ∈ R, x.card = r) (ht : t ≤ R.card) (hB : ∀ b ∈ B, b.card = s)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a.card = a'.card) (ha : A.Nonempty)

include proj hB
omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
lemma cover_link {l n : ℕ} (P : Multiset (Fin l ⊕ Fin n) → Prop) (g : W ↪ Fin l)
    (hit : ∀ f : V ↪ Fin n, accepted R t ((Sum.map g f) ∘ φ) P) :
    covers B u ((complete (Fin n) s).filter (checkLink A P g)) := by
  intro f
  let Q (m : Multiset (W ⊕ V)) := P (m.map (Sum.map g f))
  have hh : accepted R t φ Q := by simpa only [accepted,Q,Multiset.map_map] using hit f
  apply (proj Q hh).trans
  apply card_le_card
  intro b hb
  obtain ⟨hb,a,he⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hb,mem_filter.mpr ⟨in_complete.mpr ⟨Multiset.Nodup.map
    f.injective b.nodup,by rw [Multiset.card_map]; exact hB b hb⟩,a,?_⟩⟩
  rwa [show combine (a.val.val.map g) (b.val.map f) =
    (combine a.val.val b.val).map (Sum.map g f) from (combine_map _ _ _ _).symm]

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
lemma link_mean {l n : ℕ} [Nonempty ↥(complete (Fin n) s)]
    (P : Multiset (Fin l ⊕ Fin n) → Prop) (g : W ↪ Fin l)
    (hit : ∀ f : V ↪ Fin n, accepted R t ((Sum.map g f) ∘ φ) P) :
    ratio B s u n ≤ (flat ↥(complete (Fin n) s)).avg
      fun b => flag (checkLink A P g b.val) := by
  rw [avg_filter _ (checkLink A P g),complete_card,Fintype.card_fin,ratio]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (min_opt B s u _ (filter_subset _ _)
    (cover_link R A B φ proj hB P g hit))

include hφ hR ht hA ha
omit [DecidableEq D] [DecidableEq V] in
lemma finite_link {l n k : ℕ} (hk : 0 < k)
    (hd : Fintype.card D ≤ l) (hw : Fintype.card W ≤ l)
    (collision : k*(Fintype.card W * Fintype.card W) < l)
    (hn : Fintype.card V ≤ n) (hs : s ≤ n) :
    ratio B s u n ≤ unionCost A.card (density R r t) + 1/(k:ℝ) := by
  haveI : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (Nat.zero_lt_of_lt collision)
  haveI := Function.Embedding.nonempty_of_card_le (α := W) (β := Fin l) (by simpa)
  haveI := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin n) (by simpa)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := Fin l) (by simpa)
  let T := complete (Fin n) s
  haveI : Nonempty ↥T := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,complete_card,Fintype.card_fin]; exact Nat.choose_pos hs)
  obtain ⟨a,ha'⟩ := ha
  let F (y : (W ↪ Fin l) × (V ↪ Fin n)) := Sum.map y.1 y.2 ∘ φ
  let e (z : ↥T × (W → Fin l)) := combine (a.val.map z.2) z.1.val
  have proper (y) (x) (hx : x ∈ R) : (x.val.map (F y)).Nodup := by
    unfold F
    rw [← Multiset.map_map]
    exact Multiset.Nodup.map (y.1.sumMap y.2).injective (hφ x hx)
  obtain ⟨P,hit,pay⟩ := model R F e (i.trans Function.Embedding.inl) proper hR ht
  let G (g : W → Fin l) := (flat ↥T).avg fun b => flag (checkLink A P g b.val)
  have hi := average_rule (fun g : W → Fin l => Function.Injective g) k
    (almost_injective k (by simpa only [Fintype.card_fin])) G
    (fun g => Law.nn _ fun _ => flag_nn _) (ratio_one B s u n)
    (fun g hg => link_mean R A B φ proj hB P ⟨g,hg⟩ (fun f => hit (⟨g,hg⟩,f)))
  apply (hi.resolve_right hk.ne').trans
  apply add_le_add _ le_rfl
  have hb : (flat _).avg G ≤ 1 := Law.le _ fun _ => Law.le _ fun _ => flag_one _
  apply union_compare (card_pos.mpr ⟨a,ha'⟩) pay (density_one ..) hb
  have h := union_image (C := Fin l) A a ha' (fun b hb => hA b hb a ha')
    (fun (b : ↥T) m => P (combine m b.val))
  rw [flat_pair,exchange] at h
  exact h

omit [DecidableEq D] [DecidableEq V] in
/-- The demand on R forces at least u distinct visible edges. Each hidden
edge set has the same size. Projection pays a quadratic overlap correction. -/
theorem nonlinear (hu : u ≤ B.card) :
    density B s u ≤ unionCost A.card (density R r t) := by
  apply ciSup_le
  intro n
  let p := unionCost A.card (density R r t)
  by_contra! bad
  have h : 0 < ratio B s u n - p := sub_pos.mpr bad
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (ratio B s u n - p))
  have kp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp ((one_div_pos.mpr h).trans hk)
  let n' := n + Fintype.card V + s
  let l := Fintype.card D + Fintype.card W + k * (Fintype.card W * Fintype.card W) + 1
  have b := finite_link R A B φ hφ proj hR ht hB hA ha (n := n') (l := l) kp
    (by unfold l; omega) (by unfold l; omega) (by unfold l; omega)
    (by unfold n'; omega) (by unfold n'; omega)
  have le := (ratio_mono B s u hB hu (show n ≤ n' by unfold n'; omega)).trans b
  have small : 1/(k:ℝ) < ratio B s u n - p := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ h).mp hk
  exact small.not_ge (sub_le_iff_le_add.mpr (by linarith [show ratio B s u n ≤ p + 1/(k:ℝ) from le]))

omit proj hB hφ hR ht hA ha in
omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
lemma through_one
    (map : ∀ w ∈ R, ∃ a ∈ A, ∃ b ∈ B, w.val.map φ = combine a.val b.val) :
    projects R A B φ 1 1 := by
  intro P hp
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨a,ha,b,hb,e⟩ := map x hx
  exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,⟨a,ha⟩,e ▸ h⟩⟩

omit proj hφ ht in
omit [DecidableEq D] [DecidableEq V] in
theorem nonlinear_one
    (h₀ : R.Nonempty) (h₁ : B.Nonempty)
    (map : ∀ w ∈ R, ∃ a ∈ A, ∃ b ∈ B, w.val.map φ = combine a.val b.val) :
    density B s 1 ≤ unionCost A.card (density R r 1) := by
  apply nonlinear R A B φ _ (through_one R A B φ map) hR (card_pos.mpr h₀) hB hA ha
    (card_pos.mpr h₁)
  intro x hx
  obtain ⟨a,_,b,_,e⟩ := map x hx
  rw [e]
  exact combine_nodup a b
end Covers.Lower
