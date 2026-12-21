import SmallCaps.MassFront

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
variable {jₙ lₙ mₙ : ι → ℕ} {δₙ νₙ : ι → ℝ}

/-- Sharp relative asymptotics, stated without requiring attainment of
any of the infima. The upper inequality supplies a finite witness. -/
structure Envelope (o : Bool) (xₙ Bₙ : ι → ℝ) (F : Filter ι) : Prop where
  pos : ∀ᶠ i in F, 0 < Bₙ i
  lower : ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∀ᶠ i in F, ∀ z ∈ costsAt o (xₙ i), (1-c)*Bₙ i ≤ z
  upper : ∀ c : ℝ, 0 < c → ∀ᶠ i in F, Offers o (xₙ i) ((1+c)*Bₙ i)

theorem Envelope.limit (he : Envelope o xₙ Bₙ F) :
    Tendsto (fun i => optimum o (xₙ i)/Bₙ i) F (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let c := min 1 ((1-a)/2)
    have hc : 0 < c := lt_min zero_lt_one (by linarith)
    have hg : a < 1-c := by linarith only [ha,show c ≤ (1-a)/2 from min_le_right _ _]
    filter_upwards [he.pos,he.lower c hc (min_le_left _ _),he.upper c hc] with i hp hl hu
    obtain ⟨z,hz,_⟩ := hu
    rw [lt_div_iff₀ hp]
    exact (mul_lt_mul_of_pos_right hg hp).trans_le (le_csInf ⟨z,hz⟩ hl)
  intro a ha
  let c := (a-1)/2
  have hc : 0 < c := by unfold c; linarith
  have hg : 1+c < a := by unfold c; linarith
  filter_upwards [he.pos,he.lower 1 zero_lt_one le_rfl,he.upper c hc] with i hp hl hu
  obtain ⟨z,hz,hu'⟩ := hu
  rw [div_lt_iff₀ hp]
  exact ((csInf_le (show BddBelow (costsAt o (xₙ i)) from ⟨_,hl⟩) hz).trans hu').trans_lt
    (mul_lt_mul_of_pos_right hg hp)

theorem Anchor.odd_profile [F.IsCountablyGenerated] (ha : Anchor true xₙ yₙ sₙ kₙ F)
    (hu : ∀ᶠ i in F, yₙ i ≤ 1) :
    Envelope true xₙ (fun i => oddCost*sₙ i^4) F := by
  refine ⟨?_,fun _ hc _ => odd_floor ha.toOffset (ha.parity.and (ha.error.and hu)) hc,
    fun _ hc => odd_offer ha hc⟩
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0)] with i hi
  exact mul_pos oddCost_pos (by positivity)

theorem even_profile [F.IsCountablyGenerated] (hd : Offset false xₙ yₙ sₙ F)
    (hb : Offset false xₙ uₙ vₙ F)
    (hk : ∀ᶠ i in F, QI.parity false (kₙ i) ∧ xₙ i-kₙ i=yₙ i ∧ uₙ i=2-yₙ i) :
    Envelope false xₙ (fun i => evenTarget (sₙ i) (vₙ i)) F := by
  refine ⟨?_,fun _ hc hc' => even_floor hd hb hk hc hc',?_⟩
  · filter_upwards [hd.grow.eventually (eventually_gt_atTop 0),
      hb.grow.eventually (eventually_gt_atTop 0)] with i hi hi'
    exact lt_min (by positivity) (mul_pos evenCost_pos (by positivity))
  intro c hc
  have hf : Anchor false xₙ yₙ sₙ kₙ F := by
    refine ⟨hd,hk.mono fun _ h => h.1,?_⟩
    filter_upwards [hk,hd.width] with i hi hw
    rw [hi.2.1,abs_of_pos hw.1]
  have hu : ∀ᶠ i in F, xₙ i-((kₙ i+2:ℕ):ℝ)= -uₙ i := by
    filter_upwards [hk] with i hi
    push_cast
    linarith only [hi.2.1,hi.2.2]
  have ht : Anchor false xₙ uₙ vₙ (fun i => kₙ i+2) F := by
    refine ⟨hb,hk.mono (fun _ hi => Even.add hi.1 (by decide : Even (2:ℕ))),?_⟩
    filter_upwards [hu,hb.width] with i hi hw
    rw [hi,abs_neg,abs_of_pos hw.1]
  filter_upwards [front_offer hf (hk.mono fun _ h => h.2.1) hc,back_offer ht hu hc] with i ha hb'
  rw [evenTarget]
  exact (min_choice _ _).elim (fun he => he.symm ▸ ha) (fun he => he.symm ▸ hb')

end SmallCaps.Grid

