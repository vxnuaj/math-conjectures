import SmallCaps.TailLower

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

/-! Supremum over all finite unit rows, with independent switches for
the strict event and restriction to flat rows. -/

def tailProb (strict : Bool) (a : Vec n) (t : ℝ) : ℝ :=
  if strict then strictTail a t else upperTail a t

def tailValues (strict flat : Bool) (t : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (a : Vec n), normSq a = 1 ∧ (flat = true → a = equalRow n) ∧
    r = tailProb strict a t}

def maxTail (strict flat : Bool) (t : ℝ) := sSup (tailValues strict flat t)

theorem tail_sandwich (strict : Bool) (a : Vec n) (t : ℝ) :
    strictTail a t ≤ tailProb strict a t ∧ tailProb strict a t ≤ upperTail a t := by
  cases strict
  · exact ⟨strict_upper a t,le_rfl⟩
  exact ⟨le_rfl,strict_upper a t⟩

theorem max_bound (ht : initial t) (strict flat : Bool) :
    |maxTail strict flat t / gaussTail t - optimum t⁻¹| ≤ tailConst*t⁻¹^5 := by
  have hp := tail_pos t
  have hu : ∀ r ∈ tailValues strict flat t, r ≤ (optimum t⁻¹ + tailConst*t⁻¹^5)*gaussTail t := by
    rintro r ⟨n,a,ha,_,rfl⟩
    exact (tail_sandwich strict a t).2.trans ((div_le_iff₀ hp).mp (tail_upper ha ht))
  obtain ⟨n,hn,_,hl⟩ := tail_lower ht.1
  have he : tailProb strict (equalRow n) t ∈ tailValues strict flat t :=
    ⟨n,equalRow n,equalRow_unit hn,fun _ => rfl,rfl⟩
  have hm := le_csSup (show BddAbove (tailValues strict flat t) from ⟨_,hu⟩) he
  have hh : maxTail strict flat t ≤ (optimum t⁻¹ + tailConst*t⁻¹^5)*gaussTail t := csSup_le ⟨_,he⟩ hu
  have hi : optimum t⁻¹ - tailConst*t⁻¹^5 ≤ maxTail strict flat t / gaussTail t := by
    apply hl.trans
    exact div_le_div_of_nonneg_right ((tail_sandwich strict _ t).1.trans hm) hp.le
  exact abs_le.mpr ⟨by linarith only [hi],by linarith only [(div_le_iff₀ hp).mpr hh]⟩

theorem maximum_tail :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t ≥ T, ∀ strict flat : Bool,
      |maxTail strict flat t / gaussTail t - (1+3/t^2+21/(2*t^4))| ≤ C/t^5 := by
  refine ⟨tailConst,max 1000 budget,tailConst_pos,lt_max_of_lt_left (by norm_num),?_⟩
  intro t ht strict flat
  rw [show 1+3/t^2+21/(2*t^4) = optimum t⁻¹ by unfold optimum; ring,
    show tailConst/t^5 = tailConst*t⁻¹^5 by ring]
  exact max_bound (max_le_iff.mp ht) strict flat

end SmallCaps.GV

