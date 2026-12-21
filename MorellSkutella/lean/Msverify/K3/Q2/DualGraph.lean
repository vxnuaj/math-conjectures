/- Dual criterion on the graph, including the literal normalized slack formula. -/
import Msverify.K3.Q2.Dual
import Msverify.K3.Q2.RealProjection

namespace Msverify.K3.Q2.Dual
open JointFractional RealProjection LowLowerSlack

noncomputable section
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {t : Fin 3 → V} {T M : A → Prop} {L : A → ℤ}

def blueDemand (s : V) (t : Fin 3 → V) (v : V) : ℝ := Endpoint.blue s t v
def redDemand (s : V) (t : Fin 3 → V) : V → ℝ := realEndpointBalance s (t 2) 1

theorem joint (hr : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s) :
    (∃ y, Feasible tail head s t T M L y) ↔
      ∀ φ ψ μ τ β, Admissible tail head T M φ ψ μ τ β →
        0 ≤ value T M L φ ψ μ τ β (blueDemand s t) (redDemand s t) := by
  rw [← alternative tail head T M L hr,primal]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨g,r,hg,hr,he⟩ := (eligible_of_joint hy).split
    exact ⟨g,r,hg.nonneg,hr.1,hg.balance,hr.2,fun a => (hy.lower a).trans_eq (he a).symm,
      fun a ha => (he a).trans_le (hy.thin a ha),hg.mid⟩
  · rintro ⟨g,r,hg,hr',hB,hR,hl,ht',hm⟩
    have h : Eligible tail head s t T M L (fun a => g a + r a) :=
      ⟨⟨g,r,⟨hg,hB,hm⟩,⟨hr',hR⟩,fun _ => rfl⟩,hl,ht'⟩
    obtain ⟨y,hy,_⟩ := (eligible_iff_joint hr ht).mp h
    exact ⟨y,hy⟩

variable {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

omit [Fintype V] in
theorem normalized_blue (v : V) :
    div tail head (blueTotal X.normalized) v = blueDemand I.source I.terminal v := by
  rw [blueDemand,Endpoint.blue,Int.cast_add,endpointBalance_one_cast,endpointBalance_one_cast,
    ← X.div_normalized 0 v,← X.div_normalized 1 v]
  unfold div blueTotal
  simp_rw [Finset.sum_add_distrib]
  ring

theorem infeasible_iff :
    (¬ ∃ y, Feasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower y) ↔
    ∃ φ ψ μ τ β, Admissible tail head X.Thin X.Mid φ ψ μ τ β ∧
    (∑ a, (penalty tail head X.Thin X.Mid φ ψ μ τ β (blueTotal X.normalized)
        (X.normalized 2) a + μ a * max 0 (total X.normalized a - X.undiscountedLower a))) <
      ∑ a, μ a * max 0 ((X.undiscountedLower a : ℝ) - total X.normalized a) := by
  rw [joint I.dag I.terminal_ne_source]
  simp only [not_forall,not_le,exists_prop]
  refine exists_congr fun φ => exists_congr fun ψ => exists_congr fun μ =>
    exists_congr fun τ => exists_congr fun β => and_congr_right fun _ => ?_
  exact domination tail head X.Thin X.Mid X.undiscountedLower φ ψ μ τ β
    (blueDemand I.source I.terminal) (redDemand I.source I.terminal)
    (blueTotal X.normalized) (X.normalized 2) (normalized_blue X) (X.div_normalized 2)

theorem normalized_penalty (hm : I.m = 1) (hq : I.q = 1)
    {φ ψ μ τ β} (hd : Admissible tail head X.Thin X.Mid φ ψ μ τ β) (a : A) :
    0 ≤ penalty tail head X.Thin X.Mid φ ψ μ τ β (blueTotal X.normalized)
      (X.normalized 2) a :=
  penalty_nonneg tail head X.Thin X.Mid φ ψ μ τ β hd _ _
    (fun e => add_nonneg (X.normalized_nonneg 0 e) (X.normalized_nonneg 1 e))
    (X.normalized_nonneg 2) (fun e he => (graph_thin_strict_total X hm hq e he).le)
    (fun e he => (graph_below_d2_strict_blue X hq e he.2).le) a

theorem paid_deficit (hm : I.m = 1) (hq : I.q = 1)
    {φ ψ μ τ β} (hd : Admissible tail head X.Thin X.Mid φ ψ μ τ β)
    (h : value X.Thin X.Mid X.undiscountedLower φ ψ μ τ β
      (blueDemand I.source I.terminal) (redDemand I.source I.terminal) < 0) :
    ∃ a, 0 < μ a ∧ total X.normalized a < X.undiscountedLower a ∧
      penalty tail head X.Thin X.Mid φ ψ μ τ β (blueTotal X.normalized) (X.normalized 2) a <
        μ a * ((X.undiscountedLower a : ℝ) - total X.normalized a) := by
  unfold redDemand at h
  rw [identity tail head X.Thin X.Mid X.undiscountedLower φ ψ μ τ β _ _
    (blueTotal X.normalized) (X.normalized 2) (normalized_blue X) (X.div_normalized 2)] at h
  have negative (f : A → ℝ) (hh : ∑ a, f a < 0) : ∃ a, f a < 0 := by
    by_contra! hneg
    exact hh.not_ge (Finset.sum_nonneg fun a _ => hneg a)
  obtain ⟨a,ha⟩ := negative _ h
  have hp := normalized_penalty X hm hq hd a
  refine ⟨a,?_,?_,?_⟩
  · by_contra! hμ
    rw [le_antisymm hμ (hd.lower a),zero_mul,add_zero] at ha
    exact ha.not_ge hp
  · by_contra! h'
    exact ha.not_ge (add_nonneg hp (mul_nonneg (hd.lower a) (sub_nonneg.mpr h')))
  · unfold total
    linarith

end
end Msverify.K3.Q2.Dual
