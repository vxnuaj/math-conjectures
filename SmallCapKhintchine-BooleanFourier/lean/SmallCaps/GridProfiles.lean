import SmallCaps.GridEquality

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

theorem Chart.loss_lim [F.IsCountablyGenerated] (Hc : Chart o D bq aₙ W F) :
    Tendsto (fun i => loss o (D i)) F (𝓝 0) := by
  have hl := Hc.best_lim.const_mul (lower o-1)
  have hu := Hc.best_lim.const_mul (upper o+1)
  rw [mul_zero] at hl hu
  have hh := Hc.comparison zero_lt_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2)

theorem Chart.endpoint [F.IsCountablyGenerated] (Hc : Chart o D bq aₙ W F) :
    Tendsto (fun i => endpointGap o (D i)) F (𝓝 0) := by
  have hh := adjust_lim o Hc.fourth (Hc.form.mono fun _ h => (fourth_pos h.normA).le)
  have ht := Hc.loss_lim.sub hh
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [Hc.form] with i hi
  rw [adjust_eq hi.normA,add_sub_cancel_right]

theorem Chart.best_pos (Hc : Chart o D bq aₙ W F)
    (hs : ∀ᶠ i in F, 0 < scale o (bq i) (aₙ i)) : ∀ᶠ i in F, 0 < best o (D i) := by
  filter_upwards [hs,Hc.best_low] with i hi hl
  linarith only [hi,hl]

theorem Chart.realize [F.IsCountablyGenerated] (Hc : Chart o D bq aₙ W F)
    (hs : ∀ᶠ i in F, 0 < scale o (bq i) (aₙ i))
    (hb : Tendsto (fun i => rebate o (bq i)/scale o (bq i) (aₙ i)) F (𝓝 0))
    (he : ∀ᶠ i in F, lead o (bq i) (aₙ i) (W i)=c*scale o (bq i) (aₙ i)) :
    Tendsto (fun i => loss o (D i)/best o (D i)) F (𝓝 c) := by
  let s := fun i => scale o (bq i) (aₙ i)
  have hn : Tendsto (fun i => loss o (D i)/s i) F (𝓝 c) := by
    have h := Hc.expansion.tendsto_div_nhds_zero.add_const c
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hs,he] with i hi hh
    unfold s
    rw [hh,sub_div,mul_div_cancel_right₀ _ hi.ne',sub_add_cancel]
  have hd : Tendsto (fun i => best o (D i)/s i) F (𝓝 1) := by
    have h := (Hc.price_lim.tendsto_div_nhds_zero.sub hb).add_const 1
    rw [sub_zero,zero_add] at h
    apply h.congr'
    filter_upwards [hs] with i hi
    unfold s
    rw [price,sub_div,sub_div,div_self hi.ne']
    ring
  have h := hn.div hd one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hs] with i hi
  rw [Pi.div_apply,div_div_div_cancel_right₀ hi.ne']

def Attained (o : Bool) (c : ℝ) : Prop :=
  ∃ N : ℕ → ℕ, ∃ D : (i : ℕ) → Vec (N i),
    (∀ᶠ i in atTop, normSq (D i)=1 ∧ 0 < best o (D i)) ∧
    Tendsto (fun i => fourth (D i)) atTop (𝓝 0) ∧
    Tendsto (fun i => endpointGap o (D i)) atTop (𝓝 0) ∧
    Tendsto (fun i => loss o (D i)/best o (D i)) atTop (𝓝 c)

theorem attained {N : ℕ → ℕ} {D : (i : ℕ) → Vec (N i)}
    {bq : (i : ℕ) → Fin (N i) → ℕ} {aₙ : ℕ → ℝ} {W : (i : ℕ) → Vec (N i)}
    (Hc : Chart o D bq aₙ W atTop)
    (hs : ∀ᶠ i in atTop, 0 < scale o (bq i) (aₙ i))
    (hb : Tendsto (fun i => rebate o (bq i)/scale o (bq i) (aₙ i)) atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, lead o (bq i) (aₙ i) (W i)=c*scale o (bq i) (aₙ i)) :
    Attained o c :=
  ⟨N,D,(Hc.form.mono fun _ h => h.normA).and (Hc.best_pos hs),Hc.fourth,
    Hc.endpoint,Hc.realize hs hb he⟩

end SmallCaps.Grid

