/- A single priced arc, three destinations and an unbounded price ratio. -/
import Msverify.EstablishedBounds.TollPaths

namespace Msverify.Toll.Close

open Finset Circuit EstablishedBounds

variable {V A : Type} (C : Circuit V A) (n : ℕ)

variable [Fintype A] [DecidableEq V] [DecidableEq A]
  (ok : C.Works n (n+1))


include ok in
theorem strict [Fintype V] :
    ∃ t : Routes C, (∀ a, |Y C n t a - x C n a| < 49 + (n:ℝ)) ∧
      cost price (Y C n t) = 38 + (n:ℝ) := by
  obtain ⟨p,hp⟩ := ok.realizes
  obtain ⟨t,loads,h0,h1⟩ := attach C n ok p true hp.1 (by simpa using hp.2.1)
  refine ⟨t,?_,by rw [paid,h1]; rfl⟩
  rintro (e|a)
  · rw [loads,x]
    change |(amount n p e : ℝ) - (C.ref e : ℝ)| < _
    exact_mod_cast hp.2.2 e
  fin_cases a <;> simp [h0,h1,x,ref] <;> try positivity
  rw [abs_lt]; constructor <;> linarith

include ok in
theorem free [Fintype V] (esc : C.Escape n) :
    ∃ t : Routes C, cost price (Y C n t) = 0 ∧
      ∃ e, Y C n t e - x C n e = -(50 + (n:ℝ)) ∧
        ∀ a, a ≠ e → |Y C n t a - x C n a| < 49 + (n:ℝ) := by
  obtain ⟨p,e,hb,hp,he,hf⟩ := esc
  obtain ⟨t,loads,h0,h1⟩ := attach C n ok p false hb (by simpa using hp)
  refine ⟨t,by rw [paid,h1]; rfl,.inl e,?_,?_⟩
  · rw [loads,x]
    change (amount n p e : ℝ) - (C.ref e : ℝ) = _
    exact_mod_cast he
  rintro (a|a) ha
  · rw [loads,x]
    change |(amount n p a : ℝ) - (C.ref a : ℝ)| < _
    exact_mod_cast hf a (fun h => ha (congrArg Sum.inl h))
  fin_cases a <;> simp [h0,h1,x,ref] <;> linarith

include ok in
theorem gap (t : Routes C) (hc : cost price (Y C n t) < 38 + (n:ℝ)) :
    ∃ a, 50+(n:ℝ) ≤ |Y C n t a - x C n a| := by
  have h : ¬ ∀ a, |Y C n t a - x C n a| ≤ C1.largest (demand n) := by
    intro all
    exact hc.ne (forced C n ok t all)
  push Not at h
  obtain ⟨e,he⟩ := h
  refine ⟨e,?_⟩
  rw [expand,x,maximum] at he
  rw [expand,x]
  have hi : 49 + (n:ℤ) < |amount n (fun i => (t i).flow) e - ref C n e| := by
    exact_mod_cast he
  have hj : 50 + (n:ℤ) ≤ |amount n (fun i => (t i).flow) e - ref C n e| := by omega
  exact_mod_cast hj

end Msverify.Toll.Close

namespace Msverify.Toll
open Close EstablishedBounds C1

def Tradeoff (n : ℕ) {V A : Type} [Fintype A] [DecidableEq A] [DecidableEq V]
    (u v : A → V) (s : V) (t : Fin 3 → V) (x : A → ℝ) (a : A) : Prop :=
  let c (e : A) : ℝ := if e = a then 1 else 0
  let y := fun r : Routing u v s t => routingLoad u v (demand n) r
  cost c x = 37 ∧
  (∀ r, (∀ e, |y r e - x e| ≤ largest (demand n)) → cost c (y r) = 38 + (n:ℝ)) ∧
  (∃ r, (∀ e, |y r e - x e| < largest (demand n)) ∧ cost c (y r) = 38 + (n:ℝ)) ∧
  (∀ r, cost c (y r) < 38 + (n:ℝ) → ∃ e, 50 + (n:ℝ) ≤ |y r e - x e|) ∧
  ∃ r, cost c (y r) = 0 ∧ ∃ e, y r e - x e = -(50 + (n:ℝ)) ∧
    ∀ d, d ≠ e → |y r d - x d| < largest (demand n)

theorem family (n : ℕ) :
    ∃ (V A : Type) (_fv : Fintype V) (_fa : Fintype A) (_ev : DecidableEq V) (_ea : DecidableEq A)
      (u v : A → V) (s : V) (t : Fin 3 → V) (x : A → ℝ) (a : A),
      Acyclic u v ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧ (∀ i, 0 < demand n i) ∧
      largest (demand n) = 49+(n:ℝ) ∧ EquationOne u v s t (demand n) x ∧
      (∀ e, 0 < x e) ∧ Tradeoff n u v s t x a := by
  obtain ⟨V,A,fv,fa,ev,ea,C,ok,esc⟩ := Circuit.escape_chain n n le_rfl
  refine ⟨Node V,Arc A,inferInstance,inferInstance,inferInstance,inferInstance,
    tail C,head C,.inl C.src,target C,Close.x C n,endArc 1,
    (ranked_iff_acyclic _ _).mp (ranked C n ok),distinct C n ok,off C n ok,
    by intro i; fin_cases i <;> simp +decide [demand,w] <;> positivity,
    maximum n,equation C n ok,fun e => Int.cast_pos.mpr (Close.positive C n ok e),?_⟩
  refine ⟨?_,forced C n ok,?_,gap C n ok,?_⟩
  · change cost price (Close.x C n) = 37
    rw [paid]; simp [Close.x,Close.ref]
  · rw [maximum]
    exact strict C n ok
  rw [maximum]
  exact free C n ok esc

theorem unbounded (r : ℝ) :
    ∃ (n : ℕ) (V A : Type) (_fv : Fintype V) (_fa : Fintype A)
      (_ev : DecidableEq V) (_ea : DecidableEq A)
      (u v : A → V) (s : V) (t : Fin 3 → V) (x : A → ℝ) (a : A),
      let c (e : A) : ℝ := if e = a then 1 else 0
      Acyclic u v ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧ (∀ i, 0 < demand n i) ∧
      EquationOne u v s t (demand n) x ∧ (∀ e, 0 < x e) ∧ Tradeoff n u v s t x a ∧
      ∀ p : Routing u v s t, (∀ e, |routingLoad u v (demand n) p e - x e| ≤ largest (demand n)) →
        r * cost c x < cost c (routingLoad u v (demand n) p) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r*37)
  obtain ⟨V,A,fv,fa,ev,ea,u,v,s,t,x,a,h1,h2,h3,h4,_,h5,h6,h⟩ := family n
  refine ⟨n,V,A,fv,fa,ev,ea,u,v,s,t,x,a,h1,h2,h3,h4,h5,h6,h,fun p hp => ?_⟩
  rw [h.1,h.2.1 p hp]
  linarith

end Msverify.Toll
