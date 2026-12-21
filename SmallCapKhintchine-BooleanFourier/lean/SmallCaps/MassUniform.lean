import SmallCaps.BoundaryFarUpper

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

def Estimate (o : Bool) (x r c : ℝ) : Prop :=
  (∀ z ∈ costsAt o x, (1-c)*r ≤ z) ∧ Offers o x ((1+c)*r)

theorem Estimate.value (he : Estimate o x r c) :
    (1-c)*r ≤ optimum o x ∧ optimum o x ≤ (1+c)*r := by
  obtain ⟨z,hz,hu⟩ := he.2
  exact ⟨le_csInf ⟨z,hz⟩ he.1,(csInf_le ⟨_,he.1⟩ hz).trans hu⟩

structure Matches (F : Filter ι) (aₙ rₙ : ι → ℝ) : Prop where
  lower : ∀ᶠ i in F, aₙ i ≤ rₙ i
  upper : ∀ c : ℝ, 0 < c → ∀ᶠ i in F, rₙ i ≤ (1+c)*aₙ i

theorem Matches.meet (ha : Matches F aₙ rₙ) (hb : Matches F tₙ yₙ) :
    Matches F (fun i => min (aₙ i) (tₙ i)) (fun i => min (rₙ i) (yₙ i)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [ha.lower,hb.lower] with i hi hh
    exact min_le_min hi hh
  intro c hc
  filter_upwards [ha.upper c hc,hb.upper c hc] with i hi hh
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min hi hh

theorem Envelope.matched (he : Envelope o xₙ aₙ F) (hm : Matches F aₙ rₙ)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, Estimate o (xₙ i) (rₙ i) c := by
  have hd : 0 < c/2 := by positivity
  filter_upwards [he.pos,he.lower (c/2) hd (by linarith),he.upper c hc,hm.lower,
    hm.upper (c/2) hd] with i hp hl hh hf hg
  constructor
  · intro z hz
    apply le_trans _ (hl z hz)
    apply (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hu)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg c]) hp.le
  obtain ⟨z,hz,he⟩ := hh
  exact ⟨z,hz,he.trans (mul_le_mul_of_nonneg_left hf (by positivity))⟩

/-- No convergence assumption on the position within a cell is needed. -/
theorem split_scale [F.IsCountablyGenerated] (yₙ : ι → ℝ) {p : ι → Prop}
    (hb : ∀ (G : Filter ι) [G.IsCountablyGenerated], G ≤ F →
      ∀ B : ℝ, (∀ᶠ i in G, yₙ i ≤ B) → ∀ᶠ i in G, p i)
    (ht : ∀ (G : Filter ι) [G.IsCountablyGenerated], G ≤ F →
      Tendsto yₙ G atTop → ∀ᶠ i in G, p i) : ∀ᶠ i in F, p i := by
  by_contra hn
  let G := F ⊓ 𝓟 {i | ¬p i}
  haveI : G.NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  have hl : ∀ᶠ i in G, ¬p i :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)
  have hs : Tendsto yₙ G atTop := by
    rw [tendsto_atTop]
    intro b
    by_contra hc
    let T := G ⊓ 𝓟 {i | ¬b ≤ yₙ i}
    haveI : T.NeBot := frequently_iff_neBot.mp (not_eventually.mp hc)
    have hh : ∀ᶠ i in T, yₙ i ≤ b := eventually_inf_principal.mpr
      (Eventually.of_forall fun _ hi => le_of_not_ge hi)
    have he := hb T (inf_le_left.trans inf_le_left) b hh
    obtain ⟨_,hp,hq⟩ := (he.and (hl.filter_mono inf_le_left)).exists
    exact hq hp
  obtain ⟨_,hp,hq⟩ := (hl.and (ht G inf_le_left hs)).exists
  exact hp hq

end SmallCaps.Grid

