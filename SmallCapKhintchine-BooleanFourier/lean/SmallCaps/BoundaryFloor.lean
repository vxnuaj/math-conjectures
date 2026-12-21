import SmallCaps.BoundaryPocket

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

def nearLaw (o : Bool) (x : ℝ) (k : ℕ) :=
  min (tiedCost o x (x-k)) (boundary o (gain o x*(x-k)))

theorem boundary_lower [F.IsCountablyGenerated] (hw : Close o xₙ kₙ h F)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, ∀ z ∈ costsAt o (xₙ i), (1-c)*nearLaw o (xₙ i) (kₙ i) ≤ z := by
  apply all_floors
  intro G _ _ hg N D hr hl
  have hw' := hw.restrict hg
  let B := boundary o h+1
  have ht := boundary_cont o hw'.drift
  have hh := boundary_floor o h
  have hn : 0 ≤ B := by unfold B; linarith only [hh]
  have hu' : ∀ᶠ i in G, xₙ i*loss o (D i) ≤ 10*B := by
    filter_upwards [hl,ht.eventually_le_const (show boundary o h < B by unfold B; linarith)]
      with i hi he
    apply hi.le.trans
    apply (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans he) (sub_nonneg.mpr hu)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) hn
  obtain ⟨p,a,w,hp⟩ := seek hw'.top (hw'.top.const_div_atTop B) hr hu'
  have hb := hp.budget (Bₙ:=fun _ => B) hu'
  have hf : Pocket o D p a w xₙ (40*B) G :=
    ⟨hp,hw'.top,hb.mono fun _ h => h.1,hb.mono fun _ h => h.2⟩
  have ha := boundary_cont o (hf.arrive hw')
  have hv := ((ha.const_mul (1-c/2)).sub (ht.const_mul (1-c))).eventually_const_le
    (show 0 < (1-c/2)*boundary o h-(1-c)*boundary o h by
      linarith only [mul_pos hc (show 0 < boundary o h by linarith only [hh])])
  suffices ht' : ∀ᶠ _ in G, False from ht'.exists.choose_spec
  filter_upwards [hl,hf.align hw'.toAtWalk,hp.pure_lower hc hu,hv,hp.form,hp.xpos,
    hp.relative (half_pos hc)] with i hi he h0 h1 h2 h3 h4
  rcases (H_nn (p i)).eq_or_lt with hz|hz
  · have hm := h0 hz.symm
    rw [hz.symm,sub_zero] at he
    rw [he] at hm
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_left (min_le_left _ _)
      (sub_nonneg.mpr hu)).trans hm) hi
  have hm := mul_le_mul_of_nonneg_left (h2.charge_le hz h3 o) (by linarith : 0 ≤ 1-c/2)
  have he' : (1-c)*nearLaw o (xₙ i) (kₙ i) ≤
      (1-c)*boundary o (gain o (xₙ i)*(xₙ i-kₙ i)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hu)
  linarith only [he',hm,h1,hi,(abs_le.mp h4).1]

end SmallCaps.Grid

