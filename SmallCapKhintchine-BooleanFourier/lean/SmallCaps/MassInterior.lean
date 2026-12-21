import SmallCaps.MassEnvelope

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

def upperLaw (x d : ℝ) := oddCost*(x*d^2)^((2:ℝ)/5)
def lowerLaw (x t : ℝ) :=
  min (4/3*√(x*t)) (evenCost*(x*(2-t))^((5:ℝ)/8))

theorem odd_offset (ht : Tendsto xₙ F atTop)
    (hp : Tendsto (fun i => xₙ i*yₙ i^2) F atTop)
    (hd : ∀ᶠ i in F, 0 ≤ yₙ i ∧ yₙ i ≤ 1) :
    Offset true xₙ yₙ (fun i => (xₙ i*yₙ i^2)^((10:ℝ)⁻¹)) F := by
  refine ⟨ht,(tendsto_rpow_atTop (by norm_num)).comp hp,?_,?_⟩
  · filter_upwards [hd,hp.eventually (eventually_gt_atTop 0)] with i hi he
    refine ⟨lt_of_le_of_ne hi.1 ?_,hi.2.trans (by norm_num)⟩
    rintro h
    simp [← h] at he
  filter_upwards [hp.eventually (eventually_ge_atTop 0)] with i hi
  simpa using (rpow_inv_natCast_pow hi (show (10:ℕ)≠0 by decide)).symm

theorem even_offset (ht : Tendsto xₙ F atTop)
    (hp : Tendsto (fun i => xₙ i*yₙ i) F atTop)
    (hd : ∀ᶠ i in F, 0 ≤ yₙ i ∧ yₙ i ≤ 2) :
    Offset false xₙ yₙ (fun i => (xₙ i*yₙ i)^((8:ℝ)⁻¹)) F := by
  refine ⟨ht,(tendsto_rpow_atTop (by norm_num)).comp hp,?_,?_⟩
  · filter_upwards [hd,hp.eventually (eventually_gt_atTop 0)] with i hi he
    refine ⟨lt_of_le_of_ne hi.1 ?_,hi.2⟩
    rintro h
    simp [← h] at he
  filter_upwards [hp.eventually (eventually_ge_atTop 0)] with i hi
  simpa using (rpow_inv_natCast_pow hi (show (8:ℕ)≠0 by decide)).symm

theorem Envelope.transfer (he : Envelope o xₙ Bₙ F)
    (ht : ∀ᶠ i in F, Bₙ i=tₙ i) : Envelope o xₙ tₙ F := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [he.pos,ht] with i hi hh
    rwa [← hh]
  · intro c hc hc'
    filter_upwards [he.lower c hc hc',ht] with i hi hh
    rwa [← hh]
  intro c hc
  filter_upwards [he.upper c hc,ht] with i hi hh
  rwa [← hh]

/-- Sharp upper first-moment envelope at prescribed fourth mass 1/x.
Take the nearest odd integer, with either choice in a tie. -/
theorem fixed_odd [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Odd (kₙ i) ∧ |xₙ i-kₙ i| ≤ 1)
    (hd : Tendsto (fun i => xₙ i*(xₙ i-kₙ i)^2) F atTop) :
    Envelope true xₙ (fun i => upperLaw (xₙ i) (xₙ i-kₙ i)) F := by
  have he : Tendsto (fun i => xₙ i*|xₙ i-kₙ i|^2) F atTop := by simpa only [sq_abs] using hd
  have ha : Anchor true xₙ (fun i => |xₙ i-kₙ i|)
      (fun i => (xₙ i*|xₙ i-kₙ i|^2)^((10:ℝ)⁻¹)) kₙ F :=
    ⟨odd_offset ht he (hk.mono fun _ h => ⟨abs_nonneg _,h.2⟩),hk.mono fun _ h => h.1,
      Eventually.of_forall fun _ => rfl⟩
  apply (ha.odd_profile (hk.mono fun _ h => h.2)).transfer
  filter_upwards [hd.eventually (eventually_ge_atTop 0)] with i hi
  rw [upperLaw,sq_abs,← rpow_mul_natCast hi]
  norm_num

/-- Sharp lower first-moment envelope at prescribed fourth mass 1/x,
including the moving transition inside the open even interval. -/
theorem fixed_even [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, Even (kₙ i) ∧ 0 ≤ xₙ i-kₙ i ∧ xₙ i-kₙ i ≤ 2)
    (hd : Tendsto (fun i => xₙ i*(xₙ i-kₙ i)) F atTop)
    (hu : Tendsto (fun i => xₙ i*(2-(xₙ i-kₙ i))) F atTop) :
    Envelope false xₙ (fun i => lowerLaw (xₙ i) (xₙ i-kₙ i)) F := by
  have hf := even_offset ht hd (hk.mono fun _ h => h.2)
  have hb := even_offset ht hu (hk.mono fun _ h => ⟨sub_nonneg.mpr h.2.2,sub_le_self _ h.2.1⟩)
  apply (even_profile hf hb (kₙ:=kₙ) (hk.mono fun _ h => ⟨h.1,rfl,rfl⟩)).transfer
  filter_upwards [hd.eventually (eventually_ge_atTop 0),hu.eventually (eventually_ge_atTop 0)]
    with i hi hh
  rw [lowerLaw,evenTarget,← rpow_mul_natCast hi,← rpow_mul_natCast hh,sqrt_eq_rpow]
  norm_num

end SmallCaps.Grid

