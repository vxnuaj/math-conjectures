/- A graph example for the cost questions in the input conventions of equation (1).
   See Cost.md. -/
import Msverify.EstablishedBounds.Separation

namespace Msverify

namespace CostQuestion

/-- upper only for nonnegative costs, or both bounds for arbitrary costs. -/
def At (n : ℕ) [NeZero n] (both : Bool) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x c : A → ℝ),
    C1.Acyclic tail head → Function.Injective t → (∀ i, t i ≠ s) →
    (∀ i, 0 < d i) → C1.EquationOne tail head s t d x →
    (both = false → ∀ a, 0 ≤ c a) →
    ∃ p : Routing tail head s t,
      (∀ a, routingLoad tail head d p a ≤ x a + C1.largest d) ∧
      (both = true → ∀ a, x a - C1.largest d ≤ routingLoad tail head d p a) ∧
      EstablishedBounds.cost c (routingLoad tail head d p) ≤ EstablishedBounds.cost c x

def Goemans : Prop := ∀ n : ℕ, At (n+1) false
def ConjectureTwo : Prop := ∀ n : ℕ, At (n+1) true
theorem consequences (h : ConjectureTwo) : Goemans ∧ C1.ConjectureOne := by
  constructor
  · intro n V A fv fa ev ea u v s t d x c hag hi ht hd hx _
    obtain ⟨p,hu,_,hc⟩ := h n V A u v s t d x c hag hi ht hd hx (by simp)
    exact ⟨p,hu,by simp,hc⟩
  · intro n V A fv fa ev ea u v s t d x hag hi ht hd hx
    obtain ⟨p,hu,hl,_⟩ := h n V A u v s t d x 0 hag hi ht hd hx (by simp)
    exact ⟨p,fun a => ⟨hl rfl a,hu a⟩⟩

def Mixture : Prop :=
  ∀ (n : ℕ) (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin (n+1) → V) (d : Fin (n+1) → ℝ) (x : A → ℝ),
    C1.Acyclic tail head → Function.Injective t → (∀ i, t i ≠ s) →
    (∀ i, 0 < d i) → C1.EquationOne tail head s t d x →
    let y := fun p : Routing tail head s t => routingLoad tail head d p
    x ∈ convexHull ℝ (y '' {p | ∀ a,
      x a - C1.largest d ≤ y p a ∧ y p a ≤ x a + C1.largest d})

theorem equivalence : Mixture ↔ ConjectureTwo := by
  constructor
  · intro h n V A fv fa ev ea u v s t d x c hag hi ht hd hx _
    obtain ⟨p,hp,hc⟩ := (EstablishedBounds.two_sided_hull_iff_cost u v s t d x
      (C1.largest d)).mp (h n V A u v s t d x hag hi ht hd hx) c
    exact ⟨p,fun a => (hp a).2,fun _ a => (hp a).1,hc⟩
  · intro h n V A fv fa ev ea u v s t d x hag hi ht hd hx
    apply (EstablishedBounds.two_sided_hull_iff_cost u v s t d x (C1.largest d)).mpr
    intro c
    obtain ⟨p,hu,hl,hc⟩ := h n V A u v s t d x c hag hi ht hd hx (by simp)
    exact ⟨p,fun a => ⟨hl rfl a,hu a⟩,hc⟩


end CostQuestion

namespace EstablishedBounds.CostInstance
open Vertex Arc Commodity

def idx : Fin 3 ≃ Commodity where
  toFun := ![c1,c2,c3]
  invFun := fun | c1 => 0 | c2 => 1 | c3 => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; cases i <;> rfl

def t := terminal ∘ idx
def d := realDemand ∘ idx
def x (a : Arc) : ℝ := fractionalLoad a
def c (a : Arc) : ℝ := arcCost a

theorem injective : Function.Injective t := by
  have h : Function.Injective terminal := by
    intro i j
    cases i <;> cases j <;> simp [terminal]
  exact h.comp idx.injective

theorem distinct (i : Fin 3) : t i ≠ s := by fin_cases i <;> decide

theorem input : C1.EquationOne tail head s t d x := by
  rw [C1.equationOne_iff injective distinct]
  refine ⟨fractionalLoad_is_fractional.1,fun z => ?_⟩
  apply (fractionalLoad_is_fractional.2 z).trans
  exact (Equiv.sum_comp idx (fun i => realEndpointBalance s (terminal i) (realDemand i) z)).symm

theorem largest : C1.largest d = 15 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => realDemand_le_fifteen (idx i))
  · have h : d 0 = 15 := by change ((15 : ℤ) : ℝ) = _; norm_num
    exact h.ge.trans (Finset.le_sup' d (Finset.mem_univ 0))

theorem back (p : Routing tail head s t) :
    ∃ q : Routing tail head s terminal,
      ∀ a, routingLoad tail head d p a = (intRoutingLoad tail head demand q a : ℝ) := by
  let P := fun j => DirectedPath tail head s (terminal j)
  let q := Equiv.piCongrLeft P idx p
  have ep (i) : q (idx i) = p i := Equiv.piCongrLeft_apply_apply P idx p i
  refine ⟨q,fun a => ?_⟩
  rw [cast_intRoutingLoad]
  unfold routingLoad
  rw [← Equiv.sum_comp idx (fun j => (demand j : ℝ) * ((q j).flow a : ℝ))]
  exact Finset.sum_congr rfl (fun i _ => by rw [ep]; rfl)

theorem cost_lower (p : Routing tail head s t)
    (hp : ∀ a, routingLoad tail head d p a ≤ x a + C1.largest d) :
    60 ≤ cost c (routingLoad tail head d p) := by
  obtain ⟨q,hq⟩ := back p
  have hu (a : Arc) : intRoutingLoad tail head demand q a ≤ fractionalLoad a + 15 := by
    specialize hp a
    rw [hq,largest,x] at hp
    exact_mod_cast hp
  unfold cost c
  simp_rw [hq]
  exact_mod_cast every_upper_good_graph_routing_cost_ge_sixty q hu

theorem no_cost (both : Bool) : ¬ CostQuestion.At 3 both := by
  intro h
  obtain ⟨p,hp,_,hc⟩ := h Vertex Arc tail head s t d x c
    ((C1.ranked_iff_acyclic _ _).mp graph_is_acyclic) injective distinct
    (fun i => realDemand_positive (idx i)) input (fun _ a => by
      unfold c
      exact_mod_cast arcCost_nonneg a)
  have hf : cost c x = 58 := real_fractional_cost_exact
  linarith [cost_lower p hp]

theorem refutations : ¬ CostQuestion.Goemans ∧ ¬ CostQuestion.ConjectureTwo :=
  ⟨fun h => no_cost false (h 2), fun h => no_cost true (h 2)⟩

theorem no_mixture : ¬ CostQuestion.Mixture := fun h =>
  refutations.2 (CostQuestion.equivalence.mp h)

theorem no_hull :
    x ∉ convexHull ℝ ((fun p : Routing tail head s t => routingLoad tail head d p) ''
      {p | ∀ a, x a - C1.largest d ≤ routingLoad tail head d p a ∧
        routingLoad tail head d p a ≤ x a + C1.largest d}) := by
  intro h
  obtain ⟨p,hp,hc⟩ := (two_sided_hull_iff_cost tail head s t d x (C1.largest d)).mp h c
  have hf : cost c x = 58 := real_fractional_cost_exact
  linarith [cost_lower p (fun a => (hp a).2)]

def displayed : Choice := fun | c1 => true | c2 => true | c3 => false
def extrema (p : Choice) : ℤ × ℤ :=
  match p c1, p c2, p c3 with
  | false,false,false => (26,26)
  | false,false,true | false,true,false | true,false,false => (16,16)
  | false,true,true | true,true,false => (10,10)
  | true,false,true => (6,6)
  | true,true,true => (5,14)

theorem table :
    ∀ p : Choice,
      let e := fun a => encodedLoad p a - fractionalLoad a
      (∀ a, e a ≤ (extrema p).1 ∧ |e a| ≤ (extrema p).2) ∧
      (∃ a, e a = (extrema p).1) ∧ (∃ a, |e a| = (extrema p).2) ∧
      encodedCost p = (if p c1 then 30 else 0) + (if p c2 then 30 else 0) +
        (if p c3 then 30 else 0) := by
  decide +kernel


theorem displayed_cost : encodedCost displayed = 60 ∧
    ∀ a, |encodedLoad displayed a - fractionalLoad a| ≤ 10 := by
  constructor
  · decide
  · intro a
    cases a <;> decide

theorem good : C1.Good tail head s t d x := by
  let p : Routing tail head s t := fun i => encodedRouting displayed (idx i)
  refine ⟨p,fun a => ?_⟩
  have he : routingLoad tail head d p a = (encodedLoad displayed a : ℝ) := by
    rw [encodedLoad,cast_intRoutingLoad]
    exact Equiv.sum_comp idx (fun j => (demand j : ℝ) * ((encodedRouting displayed j).flow a : ℝ))
  rw [he,largest,x]
  have h : |(encodedLoad displayed a : ℝ) - fractionalLoad a| ≤ 10 := by
    exact_mod_cast displayed_cost.2 a
  rw [abs_le] at h
  constructor <;> linarith

theorem encoding_injective : Function.Injective encodedRouting := by
  intro p q he
  funext i
  have heq := congrArg (fun P : DirectedPath tail head s (terminal i) => P.arcs) (congrFun he i)
  change (path i (p i)).arcs = (path i (q i)).arcs at heq
  cases i <;> cases hp : p _ <;> cases hq : q _ <;>
    simp [hp,hq,path,free1,free2,free3,paid1,paid2,paid3] at heq ⊢

theorem graph_counts : Nat.card (Routing tail head s terminal) = 8 ∧
    Nat.card {p : Routing tail head s terminal // GraphTwoSidedGood p} = 4 := by
  classical
  have he : Function.Bijective encodedRouting := by
    refine ⟨encoding_injective, fun p => ?_⟩
    obtain ⟨q,hq⟩ := every_routing_encoded p
    exact ⟨q,hq.symm⟩
  let e := Equiv.ofBijective encodedRouting he
  let e' := e.subtypeEquiv (p := TwoSidedGood) (q := GraphTwoSidedGood) (fun _ => Iff.rfl)
  constructor
  · rw [← Nat.card_congr e,Nat.card_eq_fintype_card]
    simp [Choice]
    decide
  · rw [← Nat.card_congr e',Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact exactly_four_two_sided_good

end EstablishedBounds.CostInstance
end Msverify
