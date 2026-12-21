/- The contribution of any cut to the light coefficient of its
   transshipment test is bounded by the arc count plus one. -/
import Msverify.K3.Independent.Tracks

namespace Msverify.K3.Compress

open Finset
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
  {u v : A → V} {D b : ℝ} {s q p : ℤ}

theorem Cap.mono {x : ℝ} {z w : ℤ} (h : Cap D b s q p x z) (le : w ≤ z) :
    Cap D b s q p x w := by
  intro i j l r
  obtain ⟨a,c⟩ := h i j l r
  exact ⟨fun e => le.trans (a e),fun e => (add_le_add_left le s).trans (c e)⟩

omit [Fintype V] in
theorem cut_size (u v : A → V) (S : Finset V) :
    (outCut u v S).card + (inCut u v S).card ≤ Fintype.card A := by
  classical
  have h : Disjoint (outCut u v S) (inCut u v S) := by
    apply disjoint_left.mpr
    exact fun _ a b => (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
  rw [← card_union_of_disjoint h]
  exact card_le_univ _

/-- More generally one can use any zero-sum integral main balance
    H, and a second integral balance L of total positive part ≤ 1. -/
theorem round (hD : 0 < D) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (g : Gauge D b (Fintype.card A + 1) s q p)
    (H L : V → ℤ) (hH : ∑ w, H w = 0) (hL : ∑ w, L w = 0)
    (size : ∀ S : Finset V, -1 ≤ ∑ w ∈ S, L w ∧ ∑ w ∈ S, L w ≤ 1)
    (x : A → ℝ) (hx : ∀ w, div u v x w = H w * D + L w * b) :
    ∃ z : A → ℤ, (∀ a, Box D b s q p (x a) (z a)) ∧
      ∀ w, div u v z w = H w*q + L w*p := by
  have hq := g.pos.trans_le g.le
  choose U hu cu using fun a => best hD hs hs' hq b (x a) p
  choose W hw cw using fun a => best hD hs hs' hq b (-x a) p
  let B w := H w*q + L w*p
  have nonempty (a) : -W a ≤ U a := by
    have m : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
    have h := ((hu a).add (hw a)).sign g hs (by omega) (by simp)
    omega
  have zero : ∑ w, B w = 0 := by simp [B,sum_add_distrib,← sum_mul,hH,hL]
  have tests (S : Finset V) :
      ∑ w ∈ S, B w ≤ ∑ a ∈ outCut u v S, U a - ∑ a ∈ inCut u v S, -W a := by
    have bal : Track D b s q p 1 (-(∑ w ∈ S, div u v x w)) (-(∑ w ∈ S, B w)) := by
      obtain ⟨l,r⟩ := size S
      refine ⟨-(∑ w ∈ S, H w),-(∑ w ∈ S, L w),by omega,by omega,?_⟩
      simp only [hx,B,sum_add_distrib,← sum_mul,Int.cast_neg,Int.cast_sum]
      constructor
      · linarith
      exact ⟨by linarith,fun _ => by linarith⟩
    have o := Track.sum (outCut u v S) hu
    have i := Track.sum (inCut u v S) hw
    have count := cut_size u v S
    have hz := ((o.add i).add bal).sign g hs (by omega) (by
      rw [sum_neg_distrib,crossing_identity]
      linarith)
    rw [sum_neg_distrib]
    linarith
  obtain ⟨z,hz,divz⟩ := boundedTransshipment_of_cut u v nonempty zero tests
  exact ⟨z,fun a => ⟨(cu a).mono (hz a).2,(cw a).mono (by have := (hz a).1; omega)⟩,divz⟩

end Msverify.K3.Compress
