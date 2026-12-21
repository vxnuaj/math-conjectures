import VaryingEntropy
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Counting Discrete
/-- The earlier cubic-in-q allowance remains a theorem for comparison. -/
theorem priorBalance (hh : 0 < h) (mp : 0 < m)
    {l u : Vec (h*m)} {b : Vec (h+m)} {p : Vec (h*m) → ℝ}
    (hp : OnSet (Icc l u) p) (hm : meanOutput (marginMatrix h m) (Icc l u) p b) :
    balanceAt (marginMatrix h m) (Icc l u) b p (tableLoss h m) :=
  (original h m hh mp l u b p hp hm).1

theorem priorCount (hh : 0 < h) (mp : 0 < m) {l u : Vec (h*m)} {b : Vec (h+m)}
    {w : Fin (h*m) → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec (h+m))) (p : Vec (h+m) → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber (marginMatrix h m) (Icc l u) y).Nonempty) :
    0 < count (marginMatrix h m) l u w b ∧
    exp (∑ y ∈ Y, log (count (marginMatrix h m) l u w y) * p y) ≤
      exp (tableLoss h m) * count (marginMatrix h m) l u w b := by
  exact
    weightedOfBalance (fun _ => priorBalance hh mp) s Y p pos norm mean ne

variable {I : Fin (h*m) → Set ℤ}

theorem priorIntegrable (hh : 0 < h) (mp : 0 < m) (box : ∀ i, (I i).OrdConnected)
    {p : Vec (h*m) → ℝ} {b : Vec (h+m)} (hp : First p) (hs : inBox p I)
    (hm : liftA (marginMatrix h m) *ᵥ avg p = liftV b) :
    balanced (marginMatrix h m) I b p (tableLoss h m) :=
  fromUniform (fun _ _ _ _ => priorBalance hh mp) box hp hs hm

theorem priorSeries (hh : 0 < h) (mp : 0 < m) (box : ∀ i, (I i).OrdConnected)
    {w : Fin (h*m) → ℤ → ℝ}
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec (h+m) → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec (h+m)) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points (marginMatrix h m) I y).Nonempty ∧
      Summable (Counting.term (marginMatrix h m) I w y)) :
    ∃ Z : Vec (h+m) → ℝ, (∀ y, HasSum (Counting.term (marginMatrix h m) I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v → exp v ≤ exp (tableLoss h m) * Z b := by
  exact
    intervalOfBalance box s p pos norm b mean (fun _ _ _ _ => priorBalance hh mp) ne

variable {α : Type} [DecidableEq α] {T : Finset α} {μ : α → ℝ}
theorem priorVarying {a d : α → Vec (h*m)} {b : α → Vec (h+m)}
    {l u lo hi : Vec (h*m)} {c : Vec (h+m)} {w : Fin (h*m) → ℤ → ℝ}
    (hh : 0 < h) (mp : 0 < m) (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) (wide : ∀ t ∈ T, lo ≤ a t ∧ d t ≤ hi)
    (s : ∀ i, Site (w i) (lo i) (hi i))
    (ne : ∀ t ∈ T, (fiber (marginMatrix h m) (Icc (a t) (d t)) (b t)).Nonempty) :
    0 < count (marginMatrix h m) l u w c ∧
    exp (∑ t ∈ T, μ t * log (count (marginMatrix h m) (a t) (d t) w (b t))) ≤
      (exp (tableLoss h m)) * count (marginMatrix h m) l u w c := by
  obtain ⟨pos,bound⟩ := varyingCount hh mp (heightProcedure hh mp) hm hl hu hb wide s ne
  exact ⟨pos,bound.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ((heightBound h m).trans (oldBound hh mp))) pos.le)⟩
end Mass.Tables
