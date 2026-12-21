import SmallCaps.Saturation

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

def slack (B z : ℝ) := max (B^2) (1-normalizedError z/B^2)

theorem slack_tendsto (ht : Tendsto Bₙ F (𝓝 0))
    (he : Tendsto (fun i => normalizedError (zₙ i)/Bₙ i^2) F (𝓝 1)) :
    Tendsto (fun i => slack (Bₙ i) (zₙ i)) F (𝓝 0) := by
  simpa only [slack,zero_pow (by decide : 2≠0),sub_self,max_self] using
    (ht.pow 2).max (he.const_sub 1)

theorem slack_price (hB : 0 < B) (z : ℝ) :
    (1-slack B z)*B^2 ≤ normalizedError z := by
  rw [← le_div_iff₀ (by positivity : 0 < B^2)]
  linarith only [show 1-normalizedError z/B^2 ≤ slack B z from le_max_right _ _]

structure CapLimit (A : (i : ι) → Vec (N i)) (Bₙ : ι → ℝ) (F : Filter ι) : Prop where
  localize : ∀ᶠ i in F,
    let s := capBlock (A i) (Bₙ i)
    Odd s.card ∧ (∀ j, j ∈ s ↔ Bₙ i/2 < |A i j|) ∧
      0 < capMean (A i) (Bₙ i) ∧ mass s (A i)=s.card*capMean (A i) (Bₙ i)
  size : Tendsto (fun i => (capBlock (A i) (Bₙ i)).card*Bₙ i^2) F (𝓝 1)
  height : Tendsto (fun i => capMean (A i) (Bₙ i)/Bₙ i) F (𝓝 1)
  error : Tendsto (fun i => normSq (remainder (A i) (capBlock (A i) (Bₙ i))
    (capMean (A i) (Bₙ i)))/Bₙ i^2) F (𝓝 0)

theorem Saturated.limit (ht : Tendsto δₙ F (𝓝 0))
    (hs : ∀ᶠ i in F, Saturated (A i) (Bₙ i) (δₙ i)) :
    CapLimit A Bₙ F := by
  constructor
  · filter_upwards [hs] with i hp
    exact ⟨hp.close.1.odd,hp.strict,hp.close.1.pos,hp.close.1.mean⟩
  · have hl := ht.const_sub 1
    have hh := (ht.const_mul 3).const_add 1
    rw [sub_zero] at hl
    rw [mul_zero,add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
      (hs.mono fun _ h => h.width.1) (hs.mono fun _ h => h.width.2)
  · have hl := (ht.const_mul 4).const_sub 1
    rw [mul_zero,sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · exact hs.mono fun _ h => (le_div_iff₀ h.pos).mpr h.average.1
    exact hs.mono fun _ h => (div_le_one h.pos).mpr h.average.2
  have hz := ht.const_mul 68
  rw [mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold normSq; positivity) _ hz
  filter_upwards [hs] with i hp
  have hb := hp.pos
  have hd := (sq_nonneg _).trans hp.sq
  rw [div_le_iff₀ (by positivity : 0 < Bₙ i^2)]
  exact hp.close.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.close.1.pos.le hp.average.2 2) (by positivity))

/-- Sequential odd block conclusion, allowing varying dimension and signs.
The block is the sharp cutoff and the mean is computed after reflection. -/
theorem cap_localization (ht : Tendsto Bₙ F (𝓝 0))
    (hu : ∀ᶠ i in F, unitCap (A i) (Bₙ i))
    (he : Tendsto (fun i => (moment (A i)/c₀-1)/Bₙ i^2) F (𝓝 (1/4))) :
    CapLimit A Bₙ F := by
  have hb := he.const_mul 4
  simp only [← mul_div_assoc,show (4:ℝ)*(1/4)=1 by norm_num] at hb
  have hs := slack_tendsto (zₙ:=fun i => moment (A i)) ht hb
  apply Saturated.limit hs
  filter_upwards [hu,hs.eventually_le_const (by norm_num : (0:ℝ)<1/14000)] with i hi hh
  exact ⟨hi.1,hi.2,le_max_left _ _,hh,slack_price (cap_positive hi.1 hi.2) _⟩

theorem linear_test_limit (ht : Tendsto Bₙ F (𝓝 0))
    (hu : ∀ᶠ i in F, unitCap (A i) (Bₙ i) ∧ bounded (fₙ i))
    (he : Tendsto (fun i => normalizedError (E fun x => fₙ i x*lin (A i) x)/Bₙ i^2)
      F (𝓝 1)) :
    CapLimit A Bₙ F ∧
    Tendsto (fun i => E (fun x => |fₙ i x-capVote (A i) (Bₙ i) x|)/Bₙ i) F (𝓝 0) := by
  let Z := fun i => E fun x => fₙ i x*lin (A i) x
  have hs := slack_tendsto (zₙ:=Z) ht he
  have hm := hu.and (hs.eventually_le_const (by norm_num : (0:ℝ)<1/14000))
  constructor
  · apply Saturated.limit hs
    filter_upwards [hm] with i hi
    obtain ⟨⟨⟨ha,hc⟩,hf⟩,hl⟩ := hi
    refine ⟨ha,hc,le_max_left _ _,hl,(slack_price (cap_positive ha hc) _).trans
      (normalized_mono ?_)⟩
    unfold Z
    rw [support_identity]
    exact support_le _ hf
  have hh := hs.const_mul 4
  rw [mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [hu] with i hi
    have hp := cap_positive hi.1.1 hi.1.2
    unfold E
    positivity
  filter_upwards [hm] with i hi
  obtain ⟨⟨⟨ha,hc⟩,hf⟩,hl⟩ := hi
  have hp := cap_positive ha hc
  exact (div_le_iff₀ hp).mpr (cap_test_disagreement ha hc hf (le_max_left _ _)
    hl (slack_price hp _))

end SmallCaps

