import TreeCounts
import Scenarios
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {α : Type} [DecidableEq α] {T : Finset α} {μ : α → ℝ}
  {a d : α → Vec (h*m)} {b : α → Vec (h+m)}
  {l u lo hi : Vec (h*m)} {c : Vec (h+m)} {w : Fin (h*m) → ℤ → ℝ}

theorem treeVaryingEntropy
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) {p : α × Vec (h*m) → ℝ}
    (hp : OnSet (scenarios (marginMatrix h m) T a d b) p)
    (eq : push (scenarios (marginMatrix h m) T a d b) p Prod.fst = μ) :
    Counting.transport (scenarios (marginMatrix h m) T a d b) Prod.fst Prod.snd
      (fiber (marginMatrix h m) (Icc l u) c) p (treeLoss h m) :=
  treeTransport (fun _ hx _ hy e =>
    (mem_filter.mp (inScenarios.mp hx).2).2.trans ((congrArg b e).trans
      (mem_filter.mp (inScenarios.mp hy).2).2.symm))
    (fun _ _ _ _ e₁ e₂ => Prod.ext e₁ e₂) ⟨hp,eq⟩ (fun _ => scenarioBox hm hl hu hb)

theorem treeVaryingCount
    (hm : OnSet T μ)
    (hl : expected T μ a = liftV l) (hu : expected T μ d = liftV u)
    (hb : expected T μ b = liftV c) (wide : ∀ t ∈ T, lo ≤ a t ∧ d t ≤ hi)
    (s : ∀ i, Site (w i) (lo i) (hi i))
    (ne : ∀ t ∈ T, (fiber (marginMatrix h m) (Icc (a t) (d t)) (b t)).Nonempty) :
    0 < count (marginMatrix h m) l u w c ∧
    exp (∑ t ∈ T, μ t * log (count (marginMatrix h m) (a t) (d t) w (b t))) ≤
      treeFactor h m * count (marginMatrix h m) l u w c := by
  let A := marginMatrix h m
  have cbox := scenarioLimits hm hl hu wide
  have v (x) (hx : x ∈ scenarios A T a d b) : x.2 ∈ Icc lo hi := by
    obtain ⟨ht,fy⟩ := inScenarios.mp hx
    exact Icc_subset_Icc (wide _ ht).1 (wide _ ht).2 (mem_filter.mp fy).1
  have q : fiber A (Icc l u) c ⊆ Icc lo hi :=
    (filter_subset _ _).trans (Icc_subset_Icc cbox.1 cbox.2)
  obtain ⟨pos,e⟩ := Counting.countsOfTransport hm (scenarioSub ne) (X := Prod.snd)
    v q (fun _ => treeVaryingEntropy hm hl hu hb) s
  refine ⟨pos,?_⟩
  have wv (t) (ht : t ∈ T) := scenarioSum (A := A) (a := a) (d := d) (b := b) w t ht
  rw [sum_congr rfl (fun t ht => congrArg (fun x => μ t * log x) (wv t ht))] at e
  rw [← treeExp]
  exact (exp_le_exp.mpr e).trans (by rw [add_comm,exp_add,exp_log pos]; exact le_rfl)

end Mass.Tables
