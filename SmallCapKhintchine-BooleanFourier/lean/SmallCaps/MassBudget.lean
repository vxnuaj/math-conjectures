import SmallCaps.MassTotal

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

/-- A finite row at the prescribed reciprocal fourth mass. -/
def Row (x : ℝ) (A : Vec n) := normSq A=1 ∧ x*fourth A=1

def costsAt (o : Bool) (x : ℝ) : Set ℝ :=
  {z | ∃ n : ℕ, ∃ A : Vec n, Row x A ∧ x*loss o A=z}

def optimum (o : Bool) (x : ℝ) : ℝ := sInf (costsAt o x)

theorem Row.pos (hr : Row x A) : 0 < x := by
  rw [eq_inv_of_mul_eq_one_left hr.2]
  exact inv_pos.mpr (fourth_pos hr.1)

theorem Row.four (hr : Row x A) : fourth A=x⁻¹ := eq_inv_of_mul_eq_one_right hr.2

theorem costs_nonneg (o : Bool) (ht : Tendsto xₙ F atTop) :
    ∀ᶠ i in F, ∀ z ∈ costsAt o (xₙ i), 0 ≤ z := by
  obtain ⟨C,t,hc,ht',he⟩ := two_sided o
  filter_upwards [ht.inv_tendsto_atTop.eventually_le_const ht'] with i hu
  rintro _ ⟨n,A,h,rfl⟩
  change (xₙ i)⁻¹ ≤ t at hu
  rw [← h.four] at hu
  exact mul_nonneg h.pos.le ((he A h.1 hu).nn (zero_lt_one.trans_le hc))

theorem optimum_le (o : Bool) (ht : Tendsto xₙ F atTop) :
    ∀ᶠ i in F, ∀ {n : ℕ} (A : Vec n), Row (xₙ i) A →
      optimum o (xₙ i) ≤ xₙ i*loss o A := by
  filter_upwards [costs_nonneg o ht] with i hi
  intro n A ha
  exact csInf_le ⟨0,fun _ h => hi _ h⟩ (show _ ∈ costsAt o (xₙ i) from ⟨n,A,ha,rfl⟩)

theorem seek (ht : Tendsto xₙ F atTop)
    (hb : Tendsto (fun i => Bₙ i/xₙ i) F (𝓝 0))
    (hr : ∀ᶠ i in F, Row (xₙ i) (D i))
    (hc : ∀ᶠ i in F, xₙ i*loss o (D i) ≤ 10*Bₙ i) :
    ∃ bq : (i : ι) → Fin (N i) → ℕ, ∃ aₙ : ι → ℝ, ∃ W : (i : ι) → Vec (N i),
       Prescribed o D bq aₙ W xₙ F := by
  have hq : Tendsto (fun i => fourth (D i)) F (𝓝 0) :=
    ht.inv_tendsto_atTop.congr' (hr.mono fun _ h => h.four.symm)
  have hl : Tendsto (fun i => loss o (D i)) F (𝓝 0) := by
    have hu := hb.const_mul 10
    rw [mul_zero] at hu
    apply squeeze_zero' _ _ hu
    · filter_upwards [hr,costs_nonneg o ht] with i hi hn
      exact nonneg_of_mul_nonneg_right (hn _ ⟨_,_,hi,rfl⟩) hi.pos
    filter_upwards [hr,hc] with i hi he
    rw [← mul_div_assoc,le_div_iff₀ hi.pos,mul_comm]
    exact he
  have ha := hl.sub (adjust_lim o hq (hr.mono fun _ h => (fourth_pos h.1).le))
  rw [sub_zero] at ha
  obtain ⟨p,a,d,hd⟩ := extract o (hr.mono fun _ h => h.1) hq (ha.congr' (by
    filter_upwards [hr] with i hi
    rw [adjust_eq hi.1,add_sub_cancel_right]))
  exact ⟨p,a,d,hd,hr.mono fun _ h => h.pos,hr.mono fun _ h => h.2⟩

theorem Prescribed.budget [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F)
    (hc : ∀ᶠ i in F, xₙ i*loss o (D i) ≤ 10*Bₙ i) :
    ∀ᶠ i in F, H (bq i) ≤ 40*Bₙ i ∧ xₙ i*QI.power o (aₙ i) ≤ 40*Bₙ i := by
  filter_upwards [hc,hp.xpos,hp.form,hp.relative (by norm_num : 0 < (1:ℝ)/2)]
    with i hi hx hf ht
  have he := (abs_le.mp ht).1
  have hu := hf.total_le hx o
  exact ⟨by linarith only [hu,hi,he,mul_nonneg hx.le (QI.power_nn o hf.nn)],
    by linarith only [hu,hi,he,H_nn (bq i)]⟩

theorem Prescribed.pay [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F)
    (hc : ∀ᶠ i in F, xₙ i*loss o (D i) ≤ 10*Bₙ i) (ht : 0 < t) :
    ∀ᶠ i in F, total o (bq i) (aₙ i) (W i) (xₙ i) ≤ xₙ i*loss o (D i)+t*Bₙ i := by
  filter_upwards [hc,hp.relative (by norm_num : 0 < (1:ℝ)/2),
    hp.relative (show 0 < t/20 by positivity)] with i hi ha hb
  have hu : total o (bq i) (aₙ i) (W i) (xₙ i) ≤ 20*Bₙ i :=
    by linarith only [hi,(abs_le.mp ha).1]
  linarith only [mul_le_mul_of_nonneg_left hu ht.le,(abs_le.mp hb).1]

end SmallCaps.Grid

