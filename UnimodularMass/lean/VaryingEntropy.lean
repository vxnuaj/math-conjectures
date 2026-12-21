import HeightCounts
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {α : Type} [DecidableEq α] {T : Finset α} {μ : α → ℝ}
  {L E : ℝ} {a d : α → Vec (h*m)} {b : α → Vec (h+m)}
  {l u lo hi : Vec (h*m)} {c : Vec (h+m)} {w : Fin (h*m) → ℤ → ℝ}
theorem varyingBound (hp' : 0 < h) (mp : 0 < m) (proc : Procedure h m L E)
    {a0 : ℝ} (le : L + fee (h*m) E ≤ a0)
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) {p : α × Vec (h*m) → ℝ}
    (hp : OnSet (scenarios (marginMatrix h m) T a d b) p)
    (eq : push (scenarios (marginMatrix h m) T a d b) p Prod.fst = μ) :
    Counting.transport (scenarios (marginMatrix h m) T a d b) Prod.fst Prod.snd
      (fiber (marginMatrix h m) (Icc l u) c) p a0 := by
  obtain ⟨q,hq,o,h⟩ := varyingEntropy hp' mp proc hm hl hu hb hp eq
  exact ⟨q,hq,o,le_trans (sub_le_sub_left le _) h⟩

theorem heightVaryingEntropy (hp' : 0 < h) (mp : 0 < m)
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) {p : α × Vec (h*m) → ℝ}
    (hp : OnSet (scenarios (marginMatrix h m) T a d b) p)
    (eq : push (scenarios (marginMatrix h m) T a d b) p Prod.fst = μ) :
    Counting.transport (scenarios (marginMatrix h m) T a d b) Prod.fst Prod.snd
      (fiber (marginMatrix h m) (Icc l u) c) p (heightLoss h m) :=
  varyingBound hp' mp (heightProcedure hp' mp) (heightBound h m) hm hl hu hb hp eq

theorem threeVaryingEntropy {a d : α → Vec (3*m)} {b : α → Vec (3+m)}
    {l u : Vec (3*m)} {c : Vec (3+m)} (mp : 0 < m)
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) {p : α × Vec (3*m) → ℝ}
    (hp : OnSet (scenarios (marginMatrix 3 m) T a d b) p)
    (eq : push (scenarios (marginMatrix 3 m) T a d b) p Prod.fst = μ) :
    Counting.transport (scenarios (marginMatrix 3 m) T a d b) Prod.fst Prod.snd
      (fiber (marginMatrix 3 m) (Icc l u) c) p (log (2*(m:ℝ))) := by
  simpa only [fee,if_true,add_zero] using
    varyingEntropy (by decide) mp (threeProcedure mp) hm hl hu hb hp eq
end Mass.Tables
