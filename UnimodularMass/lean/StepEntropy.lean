import BlockFrame
import LawMaps

/-! Entropy of one rounded scalar conditional on the preceding one. -/
noncomputable section
open Finset Real
namespace Mass.Step
open Info Block
variable {α β γ ι κ : Type} [DecidableEq β] [DecidableEq γ]
  {B : Finset α} {p : α → ℝ} {S : Finset κ} {w : κ → ℝ} {T : Finset ι} {u : ι → ℝ}
  {v : ι → α → ℝ}

def charge (B : Finset α) (p : α → ℝ) (f : α → β × γ) :=
  H B p f - H B p (Prod.fst ∘ f)

theorem transport {C : Finset (β × γ)} {q : β × γ → ℝ} {f : α → β × γ}
    (hp : OnSet B p) (hq : OnSet C q) (eq : push B p f = q) :
    charge B p f = Hfin C q - H C q Prod.fst := by
  rw [charge,entSame (pushVia hp hq eq Prod.fst)]
  subst q
  rw [H,entOn (pushLaw hp f).off hq.off]

theorem lower {C : Finset (β × γ)} (hw : OnSet S w) (hu : OnSet T u)
    (a : κ → β) (b : κ → ι → γ)
    (cv : ∀ s ∈ S, OnSet C (push T u (fun t => (a s,b s t)))) :
    let q := mix S w fun s => push T u (fun t => (a s,b s t))
    ∑ s ∈ S, w s * H T u (b s) ≤ Hfin C q - H C q Prod.fst := by
  have e := gain hw cv Prod.fst
  have v (s) (hs : s ∈ S) : H C (push T u (fun t => (a s,b s t))) Prod.fst = 0 := by
    rw [← entSame (pushVia hu (cv s hs) rfl Prod.fst),H,Function.comp_def,
      constantPush hu _ (a s) (fun _ _ => rfl),pointEntropy]
  rw [sum_eq_zero (fun s hs => mul_eq_zero_of_right _ (v s hs)),sub_zero] at e
  refine le_trans ?_ (le_sub_comm.mp e)
  apply sum_le_sum
  intro s hs
  apply le_of_eq
  congr 1
  have eq : H T u (b s) = H T u (fun t => (a s,b s t)) :=
    entEqOfPartition hu (fun _ _ _ _ _ _ => by simp)
  rw [eq,H]
  exact entOn (pushLaw hu _).off (cv _ hs).off

theorem stepGain (hw : OnSet S w) (hu : OnSet T u) (hv : ∀ t ∈ T, OnSet B (v t))
    (f : α → β × γ) (a : κ → β) (b : κ → ι → γ)
    (eq : ∀ t ∈ T, push B (v t) f = push S w (fun s => (a s,b s t))) :
    ∑ s ∈ S, w s * H T u (b s) ≤ charge B (mix T u v) f := by
  let C := (S ×ˢ T).image (fun x => (a x.1,b x.1 x.2))
  have cv (s) (hs : s ∈ S) : OnSet C (push T u (fun t => (a s,b s t))) :=
    pushOn hu (fun t ht _ => mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,rfl⟩)
  have e : push B (mix T u v) f = mix S w fun s => push T u (fun t => (a s,b s t)) := by
    rw [mix_push]
    refine Eq.trans ?_ ((mixSwap (T := T) (u := u) (S := S) w
      (fun t s => point (a s,b s t))).trans ?_)
    · funext y
      apply sum_congr rfl
      intro t ht
      dsimp only
      rw [eq _ ht,mixPoint]
    · simp only [mixPoint]
  rw [transport (mixLaw hu hv) (mixLaw hw cv) e]
  exact lower hw hu a b cv

end Mass.Step
