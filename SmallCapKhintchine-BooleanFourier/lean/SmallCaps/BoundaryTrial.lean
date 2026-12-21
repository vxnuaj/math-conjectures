import SmallCaps.BoundaryPolynomial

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
variable {L M : ℝ}

def perturbed (o : Bool) (β : Fin n → ℕ) (w : Vec n) (x u : ℝ) :=
  unitRow β (u/gain o x) w

variable (hw : Close o xₙ kₙ h F)
    (he : Extension o kₙ bq W B L M F)
include hw he

theorem Extension.prescribed (hu : Tendsto uₙ F (𝓝 u))
    (hr : ∀ᶠ i in F, polynomial o (bq i) (W i) (xₙ i) (uₙ i)=0) :
    Prescribed o (fun i => perturbed o (bq i) (W i) (xₙ i) (uₙ i))
      bq (fun i => |uₙ i/gain o (xₙ i)|)
      (fun i => turned (bq i) (W i) (uₙ i/gain o (xₙ i))) xₙ F := by
  have hx := hw.top.eventually (eventually_gt_atTop 0)
  have ht := hu.div_atTop (gain_top o hw.top)
  have ha := ht.abs
  rw [abs_zero] at ha
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (he.grow hw)
  have hl : Tendsto (fun i => theta (bq i)) F (𝓝 0) := by
    apply (hh.const_div_atTop B).congr'
    filter_upwards [he.toll] with i hi
    rw [theta,hi]; rfl
  have hi := (he.grow hw).eventually (eventually_gt_atTop 0)
  have hf := (he.unit.and (he.orth.and (hi.and (ha.eventually_le_const zero_lt_one)))).mono
    (fun _ h => turned_form h.2.2.1 h.1 h.2.1 h.2.2.2)
  refine {
    grow := he.grow hw
    load := hl.eventually_le_const zero_lt_one
    unit := hf.mono fun _ h => h.unit
    ortho := hf.mono fun _ h => h.perp
    parity := he.parity
    light := hl
    small := ha
    nn := Eventually.of_forall fun _ => abs_nonneg _
    length := hf.mono fun _ h => h.length
    eq := hf.mono fun _ h => h.eq
    xpos := hx
    fixed := ?_ }
  filter_upwards [hx,hi,hr] with i hi' hj hm
  exact polynomial_zero hi' hj hm

theorem Extension.value (hu : Tendsto uₙ F (𝓝 u)) :
    Tendsto (fun i => total o (bq i) |uₙ i/gain o (xₙ i)|
      (turned (bq i) (W i) (uₙ i/gain o (xₙ i))) (xₙ i)) F
      (𝓝 (if o then 2/3*B+2*u^2 else 4/3*B+4*|u| *M)) := by
  cases o
  · apply (((hu.abs.const_mul 4).mul he.first).const_add (4/3*B)).congr'
    filter_upwards [he.toll,hw.top.eventually (eventually_gt_atTop 0)] with i hi hx
    simp only [total,Bool.false_eq_true,if_false,turned_moment,hi,gain,abs_div,abs_of_pos hx]
    field_simp
  apply (((hu.pow 2).const_mul 2).const_add (2/3*B)).congr'
  filter_upwards [he.toll,hw.top.eventually (eventually_gt_atTop 0)] with i hi hx
  simp only [total,if_true,sq_abs,div_pow,hi,gain,sq_sqrt hx.le]
  field_simp

omit hw he in
theorem loss_value [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F)
    (ht : Tendsto (fun i => total o (bq i) (aₙ i) (W i) (xₙ i)) F (𝓝 b)) :
    Tendsto (fun i => xₙ i*loss o (D i)) F (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/2/(|b|+1)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(|b|+1)=ε/2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hp.relative hd,ht.eventually_le_const (show b < |b|+1 by
    linarith only [le_abs_self b]),Metric.tendsto_nhds.mp ht _ (half_pos hε)]
    with i hi hh hl
  rw [Real.dist_eq] at hl ⊢
  apply (abs_sub_le _ (total o (bq i) (aₙ i) (W i) (xₙ i)) _).trans_lt
  linarith only [hi,hl,he,mul_le_mul_of_nonneg_left hh hd.le]

omit hw he in
theorem Pattern.limit [F.IsCountablyGenerated] (hp : Pattern β w) (hc : Close o xₙ kₙ h F) :
    ∃ zₙ : ι → ℝ, Tendsto zₙ F (𝓝 (tariff o β w h)) ∧
      ∀ᶠ i in F, zₙ i ∈ costsAt o (xₙ i) := by
  obtain ⟨N,p,V,hv⟩ := hp.extend hc.toAtWalk
  obtain ⟨U,hu,hr⟩ := hv.root hc hp.nonzero
  have hf := hv.prescribed hc hu hr
  have ht := loss_value hf (hv.value hc hu)
  have he : (if o then 2/3*H β+2*(-(h-baseLag o (H β))/(4*linearTerm β w))^2
      else 4/3*H β+4*|-(h-baseLag o (H β))/(4*linearTerm β w)| *moment w)
      =tariff o β w h := by
    cases o
    · simp only [baseLag,tariff,Bool.false_eq_true,if_false,neg_sub,abs_div,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<4)]
      ring
    simp only [baseLag,tariff,if_true]
    ring
  rw [he] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [hf.form,hf.fixed] with i hi hu'
  exact ⟨_,_,⟨hi.normA,hu'⟩,rfl⟩

end SmallCaps.Grid

