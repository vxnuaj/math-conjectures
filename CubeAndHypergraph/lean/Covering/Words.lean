import Covering.Rigid

/-! Arbitrary optimizer words and prescribed interior tilts in rank three. -/
open Real Filter Finset Topology
noncomputable section
namespace Covers.Product.Column
open Classical Tilt
variable {C : Type} [Fintype C] [DecidableEq C] [Nontrivial C]
    {P : C → Polynomial ℤ} {N : ℕ}

theorem Code.rigid (D : Code P N) (hN : 0 < N) {c : C} {a : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hm : ∀ d, d ≠ c → ∀ z ∈ Set.Icc (0:ℝ) 1, 0 < margin P N c d a z) :
    Rigid D.system (D.tiltRate c a) a (D.paint c) := by
  letI : Nonempty D.I := ⟨D.pad c ⟨0,hN⟩⟩
  refine ⟨proper_color D.e D.L c,ha,fun g hg z hz hn => ?_⟩
  obtain ⟨d,hd⟩ := complete D.e D.L g hg
  by_cases h : d ≠ c ∨ z ≠ a
  · exact (D.dominates hN ha.2.le hm d z hz h).trans_le
      (sub_le_sub (log_le_log (Z_pos ..) (coarse_Z D.system hd hz.2)) le_rfl)
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  exact (sub_lt_sub_iff_right _).mpr (log_lt_log (Z_pos ..)
    (coarse_strict D.system hd ha.2 (hn.resolve_left (not_not.mpr rfl))))

structure TripleSystem (C : Type) where
  W : Type
  J : Type
  [finW : Fintype W]
  [decW : DecidableEq W]
  [finJ : Fintype J]
  [edge : Nonempty J]
  G : J → Finset W
  injective : Function.Injective G
  uniform : ∀ j, (G j).card = 3
  f : C → W → W
  valid : ∀ c, proper G (f c)
  covers : ∀ g, proper G g → ∃ c, refines g (f c)

attribute [instance] TripleSystem.finW TripleSystem.decW TripleSystem.finJ TripleSystem.edge

def Code.instanceOf (D : Code P N) (hN : 0 < N) : TripleSystem C where
  W := V D.e C
  J := Edge D.e C
  G := D.system
  injective := simple D.e D.L
  uniform := rank D.e D.L
  f := D.paint
  valid := proper_color D.e D.L
  covers := by
    letI : Nonempty D.I := ⟨D.pad (Classical.arbitrary C) ⟨0,hN⟩⟩
    exact complete D.e D.L

variable {S : Type} [LinearOrder S] [Fintype S] (z : S → ℝ) (w : S → C)

def Realizes (M : TripleSystem C) (τ : S → ℝ) :=
  StrictMono τ ∧ ∀ i, τ i ∈ Set.Ioo 0 (log (Fintype.card M.J)) ∧
    Rigid M.G (τ i) (z i) (M.f (w i)) ∧
    (∀ᶠ t in 𝓝 (τ i), wins M.G t (M.f (w i))) ∧
    ∀ d, d ≠ w i → Z (logMultiplicity M.G (M.f (w i))) (z i) <
                         Z (logMultiplicity M.G (M.f d)) (z i)

theorem poly_words (hz : StrictMono z) (hi : ∀ i, z i ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ i d, d ≠ w i → value (P d) (X (z i)) < value (P (w i)) (X (z i))) :
    ∃ (M : TripleSystem C) (τ : S → ℝ), Realizes z w M τ ∧
    ∀ c d a, Z (logMultiplicity M.G (M.f c)) a - Z (logMultiplicity M.G (M.f d)) a =
      (2-X a) * (value (P d) (X a) - value (P c) (X a)) := by
  obtain ⟨n,hn,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_all.mpr fun i => margins (hi i).2 (hw i))).exists
  let D := encode P n
  have h (i : S) := D.rigid hn (hi i) (hm i)
  refine ⟨D.instanceOf hn,fun i => D.tiltRate (w i) (z i),
    ⟨fun i j hij => (h i).ordered (h j) (hz hij),fun i =>
      ⟨D.interior hn _ _,h i,(h i).stable,fun d hd => ?_⟩⟩,D.realization⟩
  apply sub_pos.mp
  exact (D.realization d (w i) (z i)).symm ▸
    mul_pos (sub_pos.mpr (X_lt (hi i).2)) (sub_pos.mpr (hw i d hd))

theorem arbitrary_word (hz : StrictMono z) (hi : ∀ i, z i ∈ Set.Ioo (0:ℝ) 1) :
    ∃ (M : TripleSystem C) (τ : S → ℝ), Realizes z w M τ := by
  obtain ⟨P,hP⟩ := prescribe (fun i => X (z i)) (X_strict.comp hz).injective w
  obtain ⟨M,τ,h,_⟩ := poly_words z w hz hi hP
  exact ⟨M,τ,h⟩

end Covers.Product.Column
