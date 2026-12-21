import SmallCaps.GaugeRate

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Slice

theorem row_upper (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k → ∀ {n : ℕ} (d : Vec n) (s : Finset (Fin n)) (h : ℝ),
    s.card=k → normSq d=1 → Near d s h → M (k+2) < moment d →
    M k*flatDistanceSq d s ≤ rowRate k ε*(M k-moment d) := by
  filter_upwards [rate_margin he,spill_uniform (by positivity : 0 < ε/64),
    eventually_ge_atTop 16] with k hm hs hk ho n d s h heq hd hn hp
  subst k
  by_cases hz : flatDistanceSq d s=0
  · rw [hz,mul_zero]
    have := rate_pos s.card
    exact mul_nonneg (by unfold rowRate; positivity) (sub_nonneg.mpr (hn.moment_le hd))
  obtain ⟨c,v,t,w,hw,hdist,hG⟩ := extract hn hd hp hz
  have ht : 1 ≤ t := le_of_sq_le_sq (by
    linarith only [hG.coarse,show (16:ℝ) ≤ s.card by exact_mod_cast hk]) hG.pos.le
  rw [hdist]
  exact hG.rate_upper ht he (spike_rough ho hw ht) (hs ho s rfl w hw t hG.pos hG.coarse) hm

theorem sharp_width_K_exact (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Odd m → ∀ {b : ℝ}, Kinterval m b →
    ∀ {n : ℕ} (d : Vec n), unitCap d b → max (M (m+4)) (G m b) < moment d →
      ∃ s : Finset (Fin n), s.card = m+2 ∧
        M (m+2)*flatDistanceSq d s ≤ rowRate (m+2) ε*(M (m+2)-moment d) := by
  have hl : Tendsto (fun m : ℕ => m+2) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m+2 by omega) tendsto_id
  filter_upwards [hl.eventually (row_upper he),eventually_ge_atTop 56000]
    with m H hm ho b hb n d hc hp
  have D : WidthData m (m+4) (1/14000) (263/60) :=
    explicit_band (r:=1) ho (by norm_num; exact hm)
  obtain ⟨s,h,hs,hn⟩ := D.whole_K hb hc hp
  exact ⟨s,hs,H (odd_shift ho 1) d s h hs hc.1 hn (max_lt_iff.mp hp).1⟩

end SmallCaps.RowSharp

