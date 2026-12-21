/- Signed cost and the convex hull on a fixed planar graph. The support
of an optimum inherits parity even when its edge set is disconnected. -/
import Msverify.ExternalInputs.Planar.Graph
import Msverify.ExternalInputs.CostTransfer

namespace Msverify.Planar
open CostTransfer EstablishedBounds

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {o : A ⊕ A → ℕ}

omit [Fintype V] [DecidableEq A] in
theorem Rotation.restrict (R : Rotation u v o) (p : A → Prop) [DecidablePred p] :
    Rotation (u ∘ (@Subtype.val _ p)) (v ∘ Subtype.val)
      (o ∘ Sum.map Subtype.val Subtype.val) := by
  let f : Subtype p ⊕ Subtype p → A ⊕ A := Sum.map Subtype.val Subtype.val
  have hi : Function.Injective f := by
    rintro (a|a) (b|b) h <;> simp [f] at h
    · rw [Subtype.ext h]
    rw [Subtype.ext h]
  let l : Subtype p ⊕ Subtype p → V := Sum.elim (u ∘ (@Subtype.val _ p)) (v ∘ Subtype.val)
  have hl (a) : l a = Sum.elim u v (f a) := by cases a <;> rfl
  have hn : ∀ ⦃a b⦄, l a = l b → (o ∘ f) a = (o ∘ f) b → a = b :=
    fun a b h he => hi (R.distinct ((hl a).symm.trans (h.trans (hl b))) he)
  have L : Color.Lift (Sum.elim u v) o Sum.swap l (o ∘ f) Sum.swap (some ∘ f) := by
    refine ⟨by rintro (a|a) <;> rfl,by rintro (a|a) <;> simp,R.distinct,
      by rintro (a|a) <;> rfl,hn,?_,?_,?_,?_,?_⟩
    · intro x h
      cases h
    · intro x a h
      exact (hl x).trans (congrArg _ (Option.some.inj h))
    · rintro (a|a) b h <;> rw [← Option.some.inj h] <;> rfl
    · intro x y a b ha hb _ h
      rwa [← Option.some.inj ha,← Option.some.inj hb] at h
    intro x y a ha hb h
    have he := hi ((Option.some.inj ha).trans (Option.some.inj hb).symm)
    exact (h.ne (congrArg _ he)).elim
  exact ⟨hn,L.plane R.plane⟩

variable {k : ℕ} [NeZero k] {s : V} {t : Fin k → V} {d : Fin k → ℝ} {x : A → ℝ}

theorem Rotation.supported (R : Rotation u v o)
    (hg : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x) :
    ∃ P : Routing u v s t, ∀ a,
      (x a - C1.largest d ≤ routingLoad u v d P a ∧ routingLoad u v d P a ≤ x a + C1.largest d) ∧
      (x a = 0 → routingLoad u v d P a = 0) := by
  let p := fun a => x a ≠ 0
  let u' := u ∘ (@Subtype.val _ p)
  let v' := v ∘ (@Subtype.val _ p)
  obtain ⟨r,hr⟩ := (C1.ranked_iff_acyclic _ _).mpr hg
  have ac : C1.Acyclic u' v' := (C1.ranked_iff_acyclic _ _).mp ⟨r,fun a => hr a.val⟩
  have hy : C1.EquationOne u' v' s t d (x ∘ Subtype.val) := by
    apply (C1.equationOne_iff hi ht).mpr
    exact ⟨fun a => hx.1 a.val,fun w =>
      (restrict_div p u v x (fun _ h => not_not.mp h) w).trans
      (((C1.equationOne_iff hi ht).mp hx).2 w)⟩
  obtain ⟨P,hP⟩ := (R.restrict p).good ac hi ht hd hy
  let Q : Routing u v s t := fun i => liftPath (P i)
  refine ⟨Q,fun a => ?_⟩
  by_cases ha : p a
  · have he : routingLoad u v d Q a = routingLoad u' v' d P ⟨a,ha⟩ := by
      exact Finset.sum_congr rfl (fun i _ => by rw [show (Q i).flow a = _ from
        lift_present (P i) ⟨a,ha⟩])
    rw [he]
    exact ⟨hP ⟨a,ha⟩,fun h0 => (ha h0).elim⟩
  have hz : x a = 0 := not_not.mp ha
  have h0 : routingLoad u v d Q a = 0 := Finset.sum_eq_zero fun i _ => by
    rw [show (Q i).flow a = 0 from lift_absent (P i) ha,Int.cast_zero,mul_zero]
  have hD : 0 < C1.largest d := (hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0))
  rw [h0,hz]
  exact ⟨⟨by linarith,by linarith⟩,fun _ => rfl⟩

theorem Graph.cost_bound (G : Graph u v)
    (hg : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x) (c : A → ℝ) :
    ∃ P : Routing u v s t,
      (∀ a, x a - 2*C1.largest d ≤ routingLoad u v d P a ∧
        routingLoad u v d P a ≤ x a + 2*C1.largest d) ∧
      cost c (routingLoad u v d P) ≤ cost c x := by
  obtain ⟨_,R⟩ := G.rotation
  have hD : 0 ≤ C1.largest d := (hd 0).le.trans (Finset.le_sup' d (Finset.mem_univ 0))
  have hb := ((C1.equationOne_iff hi ht).mp hx).2
  obtain ⟨y,hn,hdiv,hy,hmin⟩ := optimum hx.1 hD c u v
  have hy' : C1.EquationOne u v s t d y :=
    (C1.equationOne_iff hi ht).mpr ⟨hn,by rw [hdiv]; exact hb⟩
  obtain ⟨P,hP⟩ := R.supported hg hi ht hd hy'
  let z := routingLoad u v d P
  have hz : div u v z = div u v x :=
    funext fun w => (div_routingLoad u v d P w).trans (hb w).symm
  obtain ⟨e,he,he1,hew⟩ := small_step (z := z) hx.1 hn (fun a => (hP a).2)
  obtain ⟨hw,hbox,hcost⟩ := step y z c he he1 hy (fun a => (hP a).1) hz
  refine ⟨P,fun a => ?_,hcost (hmin _ hew (hw.trans hdiv) hbox)⟩
  constructor <;> linarith [(hy a).1,(hy a).2,(hP a).1.1,(hP a).1.2]

theorem Graph.mixture (G : Graph u v)
    (hg : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x) :
    let y := fun p : Routing u v s t => routingLoad u v d p
    x ∈ convexHull ℝ (y '' {p | ∀ a, x a - 2*C1.largest d ≤ y p a ∧
      y p a ≤ x a + 2*C1.largest d}) :=
  (two_sided_hull_iff_cost u v s t d x (2*C1.largest d)).mpr
    (G.cost_bound hg hi ht hd hx)


end Msverify.Planar
