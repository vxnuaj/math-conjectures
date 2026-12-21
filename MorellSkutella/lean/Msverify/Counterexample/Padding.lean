/- Add a fresh destination without changing the error on any old arc. -/
import Msverify.Counterexample.Question

namespace Msverify.C1

namespace Padding

variable {V A : Type} {n : ℕ}

def src (s : V) (tail : A → V) (e : Option A) : Option V :=
  some (e.elim s tail)

def dst (head : A → V) (e : Option A) : Option V := e.map head

def terminals (t : Fin n → V) : Fin (n+1) → Option V :=
  Fin.cons none (fun i => some (t i))

def demands [NeZero n] (d : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (d 0) d

def loads [NeZero n] (d : Fin n → ℝ) (x : A → ℝ) (e : Option A) : ℝ :=
  e.elim (d 0) x

variable {tail head : A → V} {s : V} {t : Fin n → V}

theorem acyclic [Fintype V] (h : Acyclic tail head) :
    Acyclic (src s tail) (dst head) := by
  obtain ⟨r, hr⟩ := (ranked_iff_acyclic _ _).mpr h
  apply (ranked_iff_acyclic _ _).mp
  refine ⟨fun v => v.elim (r s + 1) r, ?_⟩
  rintro (_ | a)
  · exact Nat.lt_succ_self _
  · exact hr a

theorem distinct (ht : Function.Injective t) : Function.Injective (terminals t) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [terminals, ht.eq_iff]

theorem off (hne : ∀ i, t i ≠ s) : ∀ i, terminals t i ≠ some s := by
  intro i
  cases i using Fin.cases <;> simp [terminals, hne]

theorem maximum [NeZero n] (d : Fin n → ℝ) : largest (demands d) = largest d := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    have h (j : Fin n) : d j ≤ largest d := Finset.le_sup' d (Finset.mem_univ j)
    cases i using Fin.cases with
    | zero => simpa [demands] using h 0
    | succ j => simpa [demands] using h j
  · apply Finset.sup'_le
    intro i _
    exact Finset.le_sup' (demands d) (Finset.mem_univ i.succ)

theorem equation [Fintype A] [DecidableEq V] [NeZero n]
    {d : Fin n → ℝ} {x : A → ℝ}
    (ht : Function.Injective t) (hne : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hx : EquationOne tail head s t d x) :
    EquationOne (src s tail) (dst head) (some s) (terminals t) (demands d) (loads d x) := by
  rw [equationOne_iff (distinct ht) (off hne)]
  obtain ⟨hn, hb⟩ := (equationOne_iff ht hne).mp hx
  constructor
  · rintro (_ | a)
    · exact (hd 0).le
    · exact hn a
  · rintro (_ | v)
    · simp [div, Finset.sum_filter, Fintype.sum_option, src, dst, loads,
        multiflowBalance, realEndpointBalance, Fin.sum_univ_succ, terminals, demands]
    · have old := hb v
      simp [div, Finset.sum_filter, multiflowBalance, realEndpointBalance] at old
      simp [div, Finset.sum_filter, Fintype.sum_option, src, dst, loads,
        multiflowBalance, realEndpointBalance, Fin.sum_univ_succ, terminals, demands,
        add_sub_assoc, old, eq_comm (a := s)]
      by_cases hvs : v = s <;> simp [hvs, add_sub_assoc]

/-- A chain avoiding the source among its heads can only use the new arc alone. -/
theorem classify {l : List (Option A)}
    (hc : l.IsChain (fun a b => dst head a = src s tail b))
    (hs : some s ∉ l.map (dst head)) :
    l = [none] ∨ ∃ w : List A, l = w.map some := by
  induction l using List.twoStepInduction with
  | nil => exact .inr ⟨[], rfl⟩
  | singleton a =>
    cases a with
    | none => exact .inl rfl
    | some a => exact .inr ⟨[a], rfl⟩
  | cons_cons a b l _ ih =>
    have hab : dst head a = src s tail b := hc.rel
    cases a with
    | none => simp [dst, src] at hab
    | some a =>
      rw [List.map_cons, List.mem_cons, not_or] at hs
      rcases ih b hc.tail hs.2 with h | ⟨w, hw⟩
      · have he : b = none := (List.cons.inj h).1
        subst b
        exact (hs.1 hab.symm).elim
      · exact .inr ⟨a :: w, by rw [hw, List.map_cons]⟩

theorem restrict [DecidableEq A] {v : V}
    (p : DirectedPath (src s tail) (dst head) (some s) (some v)) :
    ∃ q : DirectedPath tail head s v, ∀ a, q.flow a = p.flow (some a) := by
  obtain ⟨l, hn, ha, hstart, hend, hc, hv⟩ := p
  rcases classify hc (List.nodup_cons.mp hv).1 with rfl | ⟨w, rfl⟩
  · simp [dst] at hend
  have hw : w ≠ [] := fun h => hn (by rw [h, List.map_nil])
  have h1 : tail (w.head hw) = s := by simpa [src, List.head_map] using hstart
  have h2 : head (w.getLast hw) = v := by simpa [dst, List.getLast_map] using hend
  have h3 : w.IsChain (fun a b => head a = tail b) := by
    simpa [List.isChain_map, src, dst] using hc
  have h4 : (s :: w.map head).Nodup := by
    apply List.Nodup.of_map some
    simpa [List.map_map, Function.comp_def, dst] using hv
  refine ⟨⟨w, hw, ha.of_map some, h1, h2, h3, h4⟩, fun a => ?_⟩
  change arcListFlow w a = arcListFlow (w.map some) (some a)
  rw [arcListFlow_eq_indicator (ha.of_map some), arcListFlow_eq_indicator ha]
  simp

theorem forced [DecidableEq A]
    (p : DirectedPath (src s tail) (dst head) (some s) none) (a : A) :
    p.flow (some a) = 0 := by
  rw [p.flow_eq_zero_iff_not_mem]
  have he := p.end_eq
  rcases classify p.chain (List.nodup_cons.mp p.vertex_nodup).1 with h | ⟨w, h⟩
  · simp [h]
  · simp [h, dst, List.getLast_map] at he

theorem failure [DecidableEq A] [NeZero n] {d : Fin n → ℝ} {x : A → ℝ}
    (hf : Fails tail head s t d x) :
    Fails (src s tail) (dst head) (some s) (terminals t) (demands d) (loads d x) := by
  intro r
  have hr (i : Fin n) : ∃ p : DirectedPath tail head s (t i),
      ∀ a, p.flow a = (r i.succ).flow (some a) :=
    restrict (v := t i) (r i.succ)
  choose p hp using hr
  obtain ⟨a, ha⟩ := hf p
  have he : routingLoad (src s tail) (dst head) (demands d) r (some a) =
      routingLoad tail head d p a := by
    unfold routingLoad
    have hzero : (r 0).flow (some a) = 0 := forced (r 0) a
    rw [Fin.sum_univ_succ, hzero, Int.cast_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => by rw [hp i]; rfl
  exact ⟨some a, by rw [he, maximum]; exact ha⟩

end Padding

variable {n m : ℕ} [NeZero n]

open Padding in
theorem CounterexampleAt.succ (h : CounterexampleAt n) : CounterexampleAt (n+1) := by
  obtain ⟨V, A, fv, fa, ev, ea, tail, head, s, t, d, x, hac, ht, hne, hd, hx, hf⟩ := h
  refine ⟨Option V, Option A, inferInstance, inferInstance, inferInstance, inferInstance,
    src s tail, dst head, some s, terminals t, demands d, loads d x,
    acyclic hac, distinct ht, off hne, ?_, equation ht hne hd hx, failure hf⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hd 0
  | succ j => exact hd j

theorem CounterexampleAt.mono [NeZero m] (h : CounterexampleAt n) (hnm : n ≤ m) :
    CounterexampleAt m := by
  have step : ∀ j, n ≤ j → ∀ [inst : NeZero j], CounterexampleAt j := by
    apply Nat.le_induction
    · intro
      exact h
    · intro j hj ih _
      letI : NeZero j := ⟨(lt_of_lt_of_le (NeZero.pos n) hj).ne'⟩
      exact (ih (inst := inferInstance)).succ
  exact step m hnm

theorem At.of_le [NeZero m] (h : At m) (hnm : n ≤ m) : At n := by
  by_contra hn
  exact (counterexampleAt_iff m).mp (((counterexampleAt_iff n).mpr hn).mono hnm) h

theorem counterexampleAt_of_seventeen_le [NeZero m] (hm : 17 ≤ m) :
    CounterexampleAt m :=
  BLRT.seventeen.mono hm

end Msverify.C1

