import SmallCaps.BoundaryWalk

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem tied_nn (o : Bool) (hx : 0 ≤ x) (y : ℝ) : 0 ≤ tiedCost o x y := by
  have he := stepSq_nn y
  cases o <;> simp only [tiedCost,if_true,Bool.false_eq_true,if_false] <;> positivity

theorem tied_pos (o : Bool) (hx : 0 < x) (hy : y ≠ 0) : 0 < tiedCost o x y := by
  have he : 0 < stepSq y := by
    rcases lt_or_gt_of_ne hy with h|h
    · exact lt_max_of_lt_right (by linarith)
    exact lt_max_of_lt_left (by linarith)
  cases o <;> simp only [tiedCost,if_true,Bool.false_eq_true,if_false] <;> positivity

theorem Prescribed.offers [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F)
    (hb : ∀ᶠ i in F, 0 ≤ Bₙ i) (ht : Tendsto tₙ F (𝓝 1))
    (hh : ∀ᶠ i in F, total o (bq i) (aₙ i) (W i) (xₙ i) ≤ tₙ i*Bₙ i)
    (hc : 0 < c) :
    ∀ᶠ i in F, Offers o (xₙ i) ((1+c)*Bₙ i) := by
  have hm := (ht.const_mul (1+c/2)).eventually_le_const (show (1+c/2)*1<1+c by linarith)
  filter_upwards [hp.relative (half_pos hc),hb,hh,hm,hp.fixed,hp.form] with i hi h1 h2 h3 he hf
  refine ⟨_,⟨_,D i,⟨hf.normA,he⟩,rfl⟩,?_⟩
  linarith only [(abs_le.mp hi).2,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+c/2 by positivity),
    mul_le_mul_of_nonneg_right h3 h1]

theorem AtWalk.project (h : AtWalk o xₙ kₙ F) (hu : Tendsto uₙ F (𝓝 1))
    (he : ∀ᶠ i in F, tieEq (xₙ i) (kₙ i) (uₙ i)) :
    let p := fun i => pair (kₙ i) (xₙ i-kₙ i)
    let w := fun i => duo (kₙ i) (xₙ i-kₙ i)
    let a := fun i => √(stepSq (xₙ i-kₙ i)*uₙ i)
    Prescribed o (fun i => unitRow (p i) (a i) (w i)) p a w xₙ F := by
  have ht := (h.step.mul hu).sqrt
  rw [zero_mul,sqrt_zero] at ht
  have hk := h.grow.eventually (eventually_ge_atTop 2)
  have hx := h.top.eventually (eventually_gt_atTop 0)
  refine {
    grow := h.grow.congr' (hk.mono fun _ hi => (pair_size hi _).symm)
    load := Eventually.of_forall fun _ => by simp [theta,pair_excess]
    unit := Eventually.of_forall fun _ => (duo_unit _ _).le
    ortho := Eventually.of_forall fun _ => duo_perp _ _
    parity := (hk.and h.parity).mono fun _ hi => pair_parity hi.1 hi.2 _
    light := by simp [theta,pair_excess]; exact tendsto_const_nhds
    small := ht
    nn := Eventually.of_forall fun _ => sqrt_nonneg _
    length := Eventually.of_forall fun _ => Or.inr (duo_unit _ _)
    eq := (ht.eventually_le_const zero_lt_one).mono fun _ hi => duo_abs _ _ (sqrt_nonneg _) hi
    xpos := hx
    fixed := ?_ }
  filter_upwards [hx,hk,he,hu.eventually_const_le zero_lt_one] with i hi hj hm hp
  exact tied_four hi hj hm (sq_sqrt (mul_nonneg (stepSq_nn _) hp))

theorem AtWalk.tied_offer [F.IsCountablyGenerated] (h : AtWalk o xₙ kₙ F)
    (hc : 0 < c) :
    ∀ᶠ i in F, Offers o (xₙ i) ((1+c)*tiedCost o (xₙ i) (xₙ i-kₙ i)) := by
  obtain ⟨U,hU,he⟩ := h.root
  have hp := h.project hU he
  have hb : ∀ᶠ i in F, 0 ≤ tiedCost o (xₙ i) (xₙ i-kₙ i) :=
    (h.top.eventually (eventually_ge_atTop 0)).mono fun _ hx => tied_nn _ hx _
  have hu : Tendsto (fun i => if o then U i else √(U i)) F (𝓝 1) := by
    cases o
    · simpa using hU.sqrt
    exact hU
  apply hp.offers hb hu _ hc
  filter_upwards [hU.eventually_const_le zero_lt_one] with i hi
  have hg := stepSq_nn (xₙ i-kₙ i)
  apply le_of_eq
  cases o
  · simp only [total,tiedCost,Bool.false_eq_true,if_false,pair_excess,duo_moment,sqrt_mul hg]
    ring
  simp only [total,tiedCost,if_true,pair_excess,sq_sqrt (mul_nonneg hg hi)]
  ring

end SmallCaps.Grid

