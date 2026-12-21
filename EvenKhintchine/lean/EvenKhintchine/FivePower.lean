import EvenKhintchine.FiveLowCost
import EvenKhintchine.BranchCost
import EvenKhintchine.OddHilbert

noncomputable section
namespace EK.Five
open Real Finset Transition
variable {a w : Vec} {u p q : ℝ}

theorem Frame.two_costs (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 2 < p) (hv : p < 3) :
    moment (vec u w) p ≤
      max (moment (flat 5) p-(p-2)/64000000*Transition.cost (vec u w) (flat 5))
        (moment (flat 4) p-(p-2)/64000000*padCost (vec u w)) := by
  have h1 := vec_comparison h hu hp hv
  have h2 := (Lattice.oneSmall_bounds (by decide : Even 4) (by decide)
    (show 1-u ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩)).1 p hp hv
  push_cast at h2
  rw [sub_sub_cancel] at h2
  have hr := sub_pos.mpr hp
  have h0 := hu.1
  have he := h.loss_nn
  have h3 : 0 ≤ (p-2)*u^3*loss w := by positivity
  rcases le_max_iff.mp h2 with h4|h4
  · apply le_max_of_le_right
    linarith only [h1,h3,h4,mul_le_mul_of_nonneg_left (h.pad_dist hu) hr.le,
      mul_nonneg hr.le (sq_nonneg (1-u))]
  · apply le_max_of_le_left
    linarith only [h1,h3,h4,mul_le_mul_of_nonneg_left (h.flat_dist hu) hr.le,
      mul_nonneg hr.le (sq_nonneg u)]

theorem high_cost (ha : ∑ i,a i^2=1) (hl : 2 ≤ ∑ i, |a i|) (hp : 2 < p) (hu : p < 3) :
    moment a p ≤
      max (moment (flat 5) p-(p-2)/64000000*Transition.cost a (flat 5))
        (moment (flat 4) p-(p-2)/64000000*padCost a) := by
  let b := fun i => |a i|
  have hb : ∑ i, b i^2=1 := by simpa [b] using ha
  obtain ⟨u,h0,w,hw,he⟩ := frame_exists hb hl
  have hh := hw.two_costs h0 hp hu
  rw [← he] at hh
  have hc (v : Vec) : Transition.cost (fun i => |a i|) v = Transition.cost a v := by
    simp [Transition.cost]
  rw [moment_moduli (b:=b) (fun i => rfl)]
  simpa only [b,padCost,hc] using hh

/-- The two branch costs in dimension five have different orders at two. -/
theorem two_costs (ha : ∑ i,a i^2=1) (hp : 2 < p) (hu : p < 3) :
    moment a p ≤
      max (moment (flat 5) p-(p-2)/64000000*Transition.cost a (flat 5))
        (moment (flat 4) p-(p-2)^2/64000000*padCost a) := by
  rcases le_total (∑ i,|a i|) 2 with hl|hl
  · exact le_max_of_le_right (le_sub_iff_add_le.mpr (low_cost ha hl hp hu))
  exact (high_cost ha hl hp hu).trans (max_le_max le_rfl
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (by nlinarith) (padCost_nn a)) _))

theorem split (hp : 2 < p) (hu : p < 3) : SplitGap 4 ((p-2)/64000000) p := by
  intro a ha
  refine (two_costs ha hp hu).trans (max_le_max (sub_le_sub_left ?_ _) (le_of_eq (by ring)))
  have hh := mul_le_mul_of_nonneg_right (show (p-2)^2 ≤ p-2 by nlinarith)
    (cost_nonneg a (flat 5))
  linarith only [hh]

theorem classification (hq : Crossing 4 q) (hp : 2 < p) (hu : p < 3) :
    Classification 4 q p := by
  have h0 := sub_pos.mpr hp
  exact classify hq (by positivity : 0 < (p-2)/64000000) hp hu
    ((split hp hu).gap hp (by positivity))

end EK.Five

namespace EK.Transition
open Real

theorem five_signs :
    ∃ q, Crossing 4 q ∧ ∀ p, 2 < p → p < 3 →
      Gap 4 ((p-2)/64000000) p ∧ Classification 4 q p := by
  obtain ⟨q,hq,-⟩ := Lattice.all_crossing (m:=4) (by decide) (by decide)
  refine ⟨q,hq,fun p hp hu => ⟨?_,Five.classification hq hp hu⟩⟩
  exact (Five.split hp hu).gap hp (by linarith)

end EK.Transition

namespace EK.Hilbert
open Transition
variable {p q : ℝ}

theorem five_signs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Fin 5 → H} (hq : Crossing 4 q) (hp : 2 < p) (hu : p < 3) (hv : unit v) :
    momentH v p ≤ Best 4 p ∧ (momentH v p = Best 4 p ↔ OnLine v ∧
      ((q ≤ p ∧ IsFlat (lengths v)) ∨ (p ≤ q ∧ IsPad (lengths v)))) :=
  odd_of_classification (by decide) hp (Five.classification hq hp hu) hv

end EK.Hilbert
