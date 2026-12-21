import SmallCaps.MassLower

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

/-- The distance y is unsigned. The same even normalization is used at
both ends of an interval, with different powers in the cost. -/
structure Offset (o : Bool) (xₙ yₙ sₙ : ι → ℝ) (F : Filter ι) : Prop where
  top : Tendsto xₙ F atTop
  grow : Tendsto sₙ F atTop
  width : ∀ᶠ i in F, 0 < yₙ i ∧ yₙ i ≤ 2
  equation : ∀ᶠ i in F, if o then xₙ i*yₙ i^2=sₙ i^10 else xₙ i*yₙ i=sₙ i^8

theorem Offset.mono {G : Filter ι} (hd : Offset o xₙ yₙ sₙ F) (h : G ≤ F) :
    Offset o xₙ yₙ sₙ G :=
  ⟨hd.top.mono_left h,hd.grow.mono_left h,hd.width.filter_mono h,hd.equation.filter_mono h⟩

theorem Offset.small (hd : Offset o xₙ yₙ sₙ F) (hk : k < 8) :
    Tendsto (fun i => sₙ i^k/xₙ i) F (𝓝 0) := by
  apply squeeze_zero' _ _ (hd.grow.const_div_atTop 4)
  · filter_upwards [hd.top.eventually (eventually_ge_atTop 0),
      hd.grow.eventually (eventually_ge_atTop 0)] with i hx hs
    positivity
  filter_upwards [hd.top.eventually (eventually_gt_atTop 0),
    hd.grow.eventually (eventually_ge_atTop 1),hd.width,hd.equation] with i hx hs hy he
  have ht := zero_lt_one.trans_le hs
  rw [div_le_div_iff₀ hx ht,← pow_succ]
  apply (pow_le_pow_right₀ hs (show k+1 ≤ 8 by omega)).trans
  cases o
  · change xₙ i*yₙ i=sₙ i^8 at he
    rw [← he]
    linarith only [hx,mul_le_mul_of_nonneg_left hy.2 hx.le]
  change xₙ i*yₙ i^2=sₙ i^10 at he
  apply (pow_le_pow_right₀ hs (show 8 ≤ 10 by decide)).trans
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2 2) hx.le]

theorem Offset.zones [F.IsCountablyGenerated] (hd : Offset o xₙ yₙ sₙ F)
    (hp : Prescribed o D bq aₙ W xₙ F)
    (hc : ∀ᶠ i in F, xₙ i*loss o (D i) ≤ 10*(if o then sₙ i^4 else sₙ i^5)) :
    ∀ᶠ i in F, Zone (D i) (bq i) (aₙ i) (W i) (xₙ i) (yₙ i) (sₙ i) := by
  filter_upwards [hd.top.eventually (eventually_ge_atTop 1),
    hd.grow.eventually (eventually_ge_atTop 1),hd.width,hd.equation,hp.form,hp.fixed,
    hp.ratio.eventually_le_const (by norm_num : (1:ℝ)<2),hp.small.eventually_le_const zero_lt_one,
    hp.budget (Bₙ:=fun i => if o then sₙ i^4 else sₙ i^5) hc]
    with i hx hs hy he hf hq hu ha hb
  refine ⟨hf,hx,hq,hu,hy.1,hy.2,hs,ha,?_,?_⟩
  · apply hb.1.trans
    cases o
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 4 ≤ 5)) (by norm_num)
  cases o
  · exact zone_even hs hy.1 he hb.2
  exact zone_odd hs hy.1 he hf.nn hb.2

theorem Offset.allowance (hd : Offset o xₙ yₙ sₙ F)
    (hp : Prescribed o D bq aₙ W xₙ F) (hz : z < 1) :
    ∀ᶠ i in F, z ≤ ((size (bq i):ℝ)+H (bq i))/xₙ i-300000/sₙ i := by
  have hh := hp.shift_factor.sub (hd.grow.const_div_atTop 300000)
  rw [sub_zero] at hh
  exact hh.eventually_const_le hz

theorem odd_grid (hp : QI.parity true (size β)) (hk : QI.parity true k)
    (he : |x-k|=y) (hy : y ≤ 1) : y ≤ |x-((size β:ℝ)-H β)| := by
  obtain ⟨j,hj⟩ := shift_grid hp hk
  have hu := abs_le.mp (he.le.trans hy)
  rcases lt_trichotomy j 0 with h|h|h
  · have hm : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact (show y ≤ x-((size β:ℝ)-H β) by linarith only [hm,hj,hu.1,hy]).trans (le_abs_self _)
  · subst j
    rw [show (size β:ℝ)-H β=k by push_cast at hj; linarith only [hj],he]
  have hm : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  exact (show y ≤ -(x-((size β:ℝ)-H β)) by linarith only [hm,hj,hu.2,hy]).trans (neg_le_abs _)

theorem even_grid (hp : QI.parity false (size β)) (hk : QI.parity false k)
    (he : x-k=y) (hu : u=2-y) :
    y ≤ x-((size β:ℝ)-H β) ∨ x-((size β:ℝ)-H β) ≤ -u := by
  obtain ⟨j,hj⟩ := shift_grid hp hk
  rcases le_or_gt j 0 with h|h
  · have hm : (j:ℝ) ≤ 0 := by exact_mod_cast h
    exact Or.inl (by linarith only [hm,hj,he])
  have hm : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  exact Or.inr (by linarith only [hm,hj,he,hu])

end SmallCaps.Grid

