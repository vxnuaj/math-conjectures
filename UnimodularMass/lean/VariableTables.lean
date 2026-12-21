import ThreeCounts
import Scenarios
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {α : Type} [DecidableEq α] {T : Finset α} {μ : α → ℝ}
  {L E : ℝ} {a d : α → Vec (h*m)} {b : α → Vec (h+m)}
  {l u lo hi : Vec (h*m)} {c : Vec (h+m)} {w : Fin (h*m) → ℤ → ℝ}

theorem varyingEntropy (hp' : 0 < h) (mp : 0 < m) (proc : Procedure h m L E)
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) {p : α × Vec (h*m) → ℝ}
    (hp : OnSet (scenarios (marginMatrix h m) T a d b) p)
    (eq : push (scenarios (marginMatrix h m) T a d b) p Prod.fst = μ) :
    Counting.transport (scenarios (marginMatrix h m) T a d b) Prod.fst Prod.snd
      (fiber (marginMatrix h m) (Icc l u) c) p (L + fee (h*m) E) :=
  transport hp' mp proc (fun _ _ _ _ e₁ e₂ => Prod.ext e₁ e₂)
    ⟨hp,eq⟩ (fun _ => scenarioBox hm hl hu hb)

theorem varyingCount (hp' : 0 < h) (mp : 0 < m) (proc : Procedure h m L E)
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) (wide : ∀ t ∈ T, lo ≤ a t ∧ d t ≤ hi)
    (s : ∀ i, Site (w i) (lo i) (hi i))
    (ne : ∀ t ∈ T, (fiber (marginMatrix h m) (Icc (a t) (d t)) (b t)).Nonempty) :
    0 < count (marginMatrix h m) l u w c ∧
    exp (∑ t ∈ T, μ t * log (count (marginMatrix h m) (a t) (d t) w (b t))) ≤
      exp (L + fee (h*m) E) * count (marginMatrix h m) l u w c := by
  let A := marginMatrix h m
  have cbox := scenarioLimits hm hl hu wide
  have v (x) (hx : x ∈ scenarios A T a d b) : x.2 ∈ Icc lo hi := by
    obtain ⟨ht,fy⟩ := inScenarios.mp hx
    exact Icc_subset_Icc (wide _ ht).1 (wide _ ht).2 (mem_filter.mp fy).1
  have q : fiber A (Icc l u) c ⊆ Icc lo hi :=
    (filter_subset _ _).trans (Icc_subset_Icc cbox.1 cbox.2)
  obtain ⟨pos,e⟩ := Counting.countsOfTransport hm (scenarioSub ne) (X := Prod.snd)
    v q (fun _ => varyingEntropy hp' mp proc hm hl hu hb) s
  refine ⟨pos,?_⟩
  have wv (t) (ht : t ∈ T) := scenarioSum (A := A) (a := a) (d := d) (b := b) w t ht
  rw [sum_congr rfl (fun t ht => congrArg (fun x => μ t * log x) (wv t ht))] at e
  exact (exp_le_exp.mpr e).trans (by rw [add_comm,exp_add,exp_log pos]; exact le_rfl)

theorem threeVarying {a d : α → Vec (3*m)} {b : α → Vec (3+m)}
    {l u lo hi : Vec (3*m)} {c : Vec (3+m)} {w : Fin (3*m) → ℤ → ℝ}
    (mp : 0 < m) (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) (wide : ∀ t ∈ T, lo ≤ a t ∧ d t ≤ hi)
    (s : ∀ i, Site (w i) (lo i) (hi i))
    (ne : ∀ t ∈ T, (fiber (marginMatrix 3 m) (Icc (a t) (d t)) (b t)).Nonempty) :
    0 < count (marginMatrix 3 m) l u w c ∧
    exp (∑ t ∈ T, μ t * log (count (marginMatrix 3 m) (a t) (d t) w (b t))) ≤
      (2*(m:ℝ)) * count (marginMatrix 3 m) l u w c := by
  simpa only [fee,if_true,add_zero,exp_log (by positivity : 0 < 2*(m:ℝ))] using
    varyingCount (by decide) mp (threeProcedure mp) hm hl hu hb wide s ne
end Mass.Tables
