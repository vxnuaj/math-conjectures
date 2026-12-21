/- All weakly admissible routings must use the priced arc. -/
import Msverify.EstablishedBounds.TollClose

namespace Msverify.Toll.Close

open Finset Circuit EstablishedBounds

variable {V A : Type} (C : Circuit V A) (n : ℕ)

variable [Fintype A] [DecidableEq V] [DecidableEq A]
  (ok : C.Works n (n+1))


include ok in
theorem forced (p : Routes C)
    (h : ∀ a, |Y C n p a - x C n a| ≤ C1.largest (demand n)) :
    cost price (Y C n p) = 38+(n:ℝ) := by
  let f (i : Fin 3) (e : A) := (p i).flow (.inl e)
  let b (i : Fin 3) (a : Fin 2) := (p i).flow (endArc a)
  have h0 (i : Fin 3) : b i 0 = if i = 0 then 1 else 0 := by
    have e := DirectedPath.div_flow _ _ (p i) (.inr ())
    rw [leaf] at e
    change -b i 0 = _ at e
    fin_cases i <;> simp +decide [endpointBalance,target] at e ⊢ <;> omega
  have h1 (i : Fin 3) (hi : i ≠ 2) : b i 1 = 0 := by
    have a := ok.early (f i) (fun e => (p i).flow_nonneg _)
    have e := DirectedPath.div_flow _ _ (p i) (.inl C.early)
    have ne : (Sum.inl C.early : Node V) ≠ target C i := by
      fin_cases i <;> simp +decide [target,ok.sep.2.2] at hi ⊢
    rw [old,if_neg ok.sep.2.2,if_pos rfl,endpointBalance,if_neg (by
      exact fun h => ok.sep.1.symm (Sum.inl.inj h)),if_neg ne] at e
    change div C.tail C.head (f i) _ + 0 - b i 1 = _ at e
    have hn : 0 ≤ b i 1 := (p i).flow_nonneg _
    omega
  have h2 : b 2 1 = 1 := by
    rcases (p 2).flow_eq_zero_or_one (endArc 1) with hz|hz
    · exfalso
      have hb (i) : b i 1 = 0 := by
        by_cases he : i = 2
        · subst i; exact hz
        exact h1 i he
      apply ok.rejects f (fun i e => (p i).flow_eq_zero_or_one _) _ _
      · intro i z
        have h := DirectedPath.div_flow _ _ (p i) (.inl z)
        rw [old] at h
        unfold b at hb h0
        rw [hb,h0] at h
        change div C.tail C.head (fun a => (p i).flow (.inl a)) z = _
        fin_cases i <;> simp +decide [endpointBalance,target,goal] at h ⊢ <;> omega
      intro e
      have t := h (.inl e)
      rw [maximum,expand,x] at t
      change |(amount n f e : ℝ) - (C.ref e : ℝ)| ≤ 49 + n at t
      exact_mod_cast t
    exact hz
  unfold b at h1 h2
  rw [paid,expand,amount,Fin.sum_univ_three,h1 0 (by decide),h1 1 (by decide),h2]
  simp [w]

def add (p : Fin 3 → A → ℤ) (pay : Bool) (i : Fin 3) : Arc A → ℤ
  | .inl e => p i e
  | .inr a => if a = 0 then (if i = 0 then 1 else 0) else
      if pay ∧ i = 2 then 1 else 0

include ok in
theorem attach [Fintype V] (p : Fin 3 → A → ℤ) (pay : Bool) (bp : bit p)
    (hp : ∀ i z, div C.tail C.head (p i) z =
      endpointBalance C.src (if pay then C.last else C.goal i) 1 z) :
    ∃ t : Routes C, (∀ e, Y C n t (.inl e) = (amount n p e : ℝ)) ∧
      Y C n t (endArc 0) = 49+(n:ℝ) ∧
      Y C n t (endArc 1) = (if pay then 38+(n:ℝ) else 0) := by
  have each (i : Fin 3) : ∃ t : DirectedPath (tail C) (head C) (.inl C.src) (target C i),
      ∀ a, t.flow a = add p pay i a := by
    have hi : IntegralMultiflow (tail C) (head C) (.inl C.src) (fun _ : Fin 1 => target C i)
        (fun _ => 1) (add p pay i) := by
      constructor
      · rintro (e|a)
        · rcases bp i e with he|he <;> simp [add,he]
        simp [add]; split_ifs <;> norm_num
      intro z
      simp only [intMultiflowBalance,Fin.sum_univ_one]
      rcases z with z|⟨⟩
      · rw [old]
        change div C.tail C.head (p i) z + _ - _ = _
        rw [hp]
        cases pay <;> fin_cases i <;> simp +decide [endpointBalance,goal,target,add]
      rw [leaf]
      fin_cases i <;> simp +decide [add,target,endpointBalance]
    obtain ⟨r,hr⟩ := K3.Eight.units (ranked C n ok) (fun _ => off C n ok i) hi
    exact ⟨r 0,fun e => by simpa using (hr e).symm⟩
  choose t ht using each
  refine ⟨t,?_,?_,?_⟩
  · intro a
    simp [expand,amount,ht,add]
  · simp +decide [expand,amount,ht,add,w]
  cases pay <;> simp +decide [expand,amount,ht,add,w]

end Msverify.Toll.Close
