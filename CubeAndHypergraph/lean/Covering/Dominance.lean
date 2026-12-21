import Covering.Support
import Covering.Isolate

/-! Amplifying the supporting gap until the winning tilt also gives
the global minimum over competing colorings and tilts. -/
open Real Filter Finset
noncomputable section
namespace Covers.Product.Column
open Classical Tilt

lemma amplify (a : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (ha : 0 < f a) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc (0:ℝ) 1, 0 < n * (curve z - curve a)^2 + 4*f z := by
  let K := Set.Icc (0:ℝ) 1 ∩ {z | f z ≤ 0}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hp (z) (hz : z ∈ K) : 0 < (curve z - curve a)^2 := by
    apply sq_pos_of_ne_zero
    intro h
    exact (ha.not_ge ((curve_strict.injective (sub_eq_zero.mp h)) ▸ hz.2))
  have hh : ContinuousOn (fun z => (-4*f z)/(curve z - curve a)^2) K :=
    ((continuous_const.mul hf).continuousOn.div
      ((curve_cont.sub continuous_const).pow 2).continuousOn (fun z hz => (hp z hz).ne'))
  obtain ⟨B,hB⟩ := hc.bddAbove_image hh
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop B)]
    with n hn z hz
  by_cases h : f z ≤ 0
  · have hk : z ∈ K := ⟨hz,h⟩
    have h' : (-4*f z)/(curve z - curve a)^2 ≤ B := hB ⟨z,hk,rfl⟩
    linarith [(div_lt_iff₀ (hp z hk)).mp (h'.trans_lt hn)]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) (lt_of_not_ge h))

variable {C : Type} [Fintype C] [DecidableEq C] {P : C → Polynomial ℤ}

def margin (P : C → Polynomial ℤ) (N : ℕ) (c d : C) (a z : ℝ) :=
  N * (curve z - curve a)^2 + 4 * ((2-X z) * (value (P c) (X z) - value (P d) (X z)))

lemma margins {c : C} {a : ℝ} (ha : a < 1)
    (hw : ∀ d, d ≠ c → value (P d) (X a) < value (P c) (X a)) :
    ∀ᶠ N : ℕ in atTop, ∀ d, d ≠ c → ∀ z ∈ Set.Icc (0:ℝ) 1, 0 < margin P N c d a z := by
  apply eventually_all.mpr
  intro d
  by_cases h : d = c
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  filter_upwards [amplify a (fun z => (2-X z) * (value (P c) (X z) - value (P d) (X z)))
    ((continuous_const.sub X_cont).mul (((continuous_value _).comp X_cont).sub
      ((continuous_value _).comp X_cont))) (mul_pos (sub_pos.mpr (X_lt ha)) (sub_pos.mpr (hw d h)))]
    with n he _
  exact he

namespace Code
variable [Nontrivial C] {N : ℕ} (D : Code P N)

def Y (c : C) := logMultiplicity D.system (D.paint c)
def tiltRate (c : C) (a : ℝ) := slope (D.Y c) a

theorem gap (c : C) {a : ℝ} (ha : a ≤ 1) (z : ℝ) :
    N * (curve z - curve a)^2 ≤
      4 * (Z (D.Y c) z - exp (D.tiltRate c a*(z-a)) * Z (D.Y c) a) := by
  obtain ⟨d,hd⟩ := exists_ne c
  exact support_gap (D.Y c) _ _ (D.witness_inj d) (D.witness_inj c)
    (fun i => (D.witness_log c d i).trans (if_neg hd))
    (fun i => (D.witness_log c c i).trans (if_pos rfl)) ha z

theorem interior (hN : 0 < N) (c : C) (a : ℝ) :
    D.tiltRate c a ∈ Set.Ioo 0 (log (Fintype.card (Edge D.e C))) := by
  obtain ⟨d,hd⟩ := exists_ne c
  let i : Fin N := ⟨0,hN⟩
  apply slope_mem (D.Y c) _ (D.witness d i) (D.witness c i)
    ((D.witness_log c d i).trans (if_neg hd)) ((D.witness_log c c i).trans (if_pos rfl)) a
  intro j
  change log (counts D.system (D.paint c) j) ∈ _
  have h1 : (1:ℝ) ≤ counts D.system (D.paint c) j := by
    exact_mod_cast (show 1 ≤ _ from counts_pos D.system (D.paint c) j)
  refine ⟨log_nonneg h1,log_le_log (zero_lt_one.trans_le h1) (Nat.cast_le.mpr ?_)⟩
  exact card_le_univ _

theorem dominates (hN : 0 < N) {c : C} {a : ℝ} (ha : a ≤ 1)
    (hm : ∀ d, d ≠ c → ∀ z ∈ Set.Icc (0:ℝ) 1, 0 < margin P N c d a z)
    (d : C) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (hne : d ≠ c ∨ z ≠ a) :
    objective D.system (D.tiltRate c a) (D.paint c) a <
      objective D.system (D.tiltRate c a) (D.paint d) z := by
  have h : exp (D.tiltRate c a*(z-a)) * Z (D.Y c) a < Z (D.Y d) z := by
    have hg := D.gap c ha z
    by_cases hdc : d = c
    · subst d
      have h' : 0 < (N:ℝ) * (curve z - curve a)^2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr
          (curve_strict.injective.ne (hne.resolve_left (not_not.mpr rfl)))))
      linarith
    have hp := hm d hdc z hz
    have hr : Z (D.Y d) z - Z (D.Y c) z =
        (2-X z) * (value (P c) (X z) - value (P d) (X z)) := D.realization d c z
    unfold margin at hp
    linarith
  have hl := log_lt_log (mul_pos (exp_pos _) (Z_pos _ _)) h
  rw [log_mul (exp_pos _).ne' (Z_pos ..).ne',log_exp] at hl
  change log (Z (D.Y c) a) - a * _ < log (Z (D.Y d) z) - z * _
  linarith

end Code
end Covers.Product.Column
