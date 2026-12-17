/- Generalize the Word graph from three to arbitrarily many sinks.
   Keep the original three-sink audit independent of this construction. -/
import Msverify.K3.Independent.FiniteGame

namespace Msverify.K3.Game.Network

open Finset Forward

inductive Vertex (Ω : Type*) (n r : ℕ)
  | source
  | sink (j : Fin r)
  | enter (m : Fin n)
  | leave (m : Fin n)
  | stay (m : Fin n) (i : Ω)
  deriving DecidableEq, Fintype

open Vertex

abbrev Arc (Ω : Type*) (n : ℕ) := (Fin (n+1) × Ω) ⊕ Fin n

variable {Ω : Type*} {n r : ℕ} [DecidableEq Ω] (E : Fin n → Finset Ω) (t : Ω → Fin r)

abbrev strand (m : Fin (n+1)) (i : Ω) : Arc Ω n := .inl (m,i)
abbrev gate (m : Fin n) : Arc Ω n := .inr m

def tail : Arc Ω n → Vertex Ω n r
  | .inl (j,i) => Fin.lastCases source
      (fun m => if i ∈ E m then leave m else stay m i) j
  | .inr m => enter m

def head : Arc Ω n → Vertex Ω n r
  | .inl (j,i) => Fin.cases (sink (t i))
      (fun m => if i ∈ E m then enter m else stay m i) j
  | .inr m => leave m

def level : Vertex Ω n r → ℕ
  | source => 0
  | sink _ => 2*n+1
  | enter m => 2*(n-1-m.val)+1
  | leave m => 2*(n-1-m.val)+2
  | stay m _ => 2*(n-1-m.val)+2

theorem ranked : IsRankedDAG (tail E) (head E t) := by
  refine ⟨level,?_⟩
  rintro (⟨j,i⟩|m)
  · have hl : level (r := r) (tail E (strand j i)) = 2*(n-j.val) := by
      induction j using Fin.lastCases with
      | last => simp [tail,level]
      | cast m =>
        simp only [tail,Fin.lastCases_castSucc,Fin.val_castSucc]
        split <;> simp only [level] <;> omega
    have hr : 2*(n-j.val) < level (head E t (strand j i)) := by
      induction j using Fin.cases with
      | zero => simp [head,level]
      | succ m =>
        simp only [head,Fin.cases_succ,Fin.val_succ]
        split <;> simp only [level] <;> omega
    exact hl.trans_lt hr
  simp [tail,head,level]

variable [Fintype Ω] {M : Type*} [AddCommGroup M] (y : Arc Ω n → M)

/-- Separate the interstage arcs and the event arcs. -/
theorem balance (v : Vertex Ω n r) :
    div (tail E) (head E t) y v =
    (((∑ m : Fin n, ∑ i, if (if i ∈ E m then leave m else stay m i) = v
      then y (strand m.castSucc i) else 0) +
      (∑ i, if source = v then y (strand (Fin.last n) i) else 0)) +
      (∑ m : Fin n, if enter m = v then y (gate m) else 0)) -
    (((∑ i, if sink (t i) = v then y (strand 0 i) else 0) +
      (∑ m : Fin n, ∑ i, if (if i ∈ E m then enter m else stay m i) = v
        then y (strand m.succ i) else 0)) +
      (∑ m : Fin n, if leave m = v then y (gate m) else 0)) := by
  simp only [div,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  conv_lhs =>
    lhs
    lhs
    rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    rhs
    lhs
    rw [Fin.sum_univ_succ]
  simp only [tail,head,gate,strand,Fin.lastCases_castSucc,Fin.lastCases_last,
    Fin.cases_succ,Fin.cases_zero]
  rfl

theorem div_source :
    div (tail E) (head E t) y source = ∑ i, y (strand (Fin.last n) i) := by
  simp [balance,ite_eq_iff]

theorem div_sink (j : Fin r) :
    div (tail E) (head E t) y (sink j) = -∑ i, if t i = j then y (strand 0 i) else 0 := by
  simp [balance,ite_eq_iff]

theorem div_enter (m : Fin n) :
    div (tail E) (head E t) y (enter m) = y (gate m) - ∑ i ∈ E m, y (strand m.succ i) := by
  simp [balance,ite_eq_iff,ite_and]

theorem div_leave (m : Fin n) :
    div (tail E) (head E t) y (leave m) =
      (∑ i ∈ E m, y (strand m.castSucc i)) - y (gate m) := by
  simp [balance,ite_eq_iff,ite_and]

theorem div_pass (m : Fin n) (j : Ω) :
    div (tail E) (head E t) y (stay m j) =
      if j ∈ E m then 0 else y (strand m.castSucc j) - y (strand m.succ j) := by
  have aux (k : Fin n) (f : Ω → M) :
      (∑ i, if i ∈ E k then 0 else if k = m then if i = j then f i else 0 else 0) =
        if k = m then (if j ∈ E k then 0 else f j) else 0 := by
    rw [sum_eq_single j]
    · by_cases h : k = m <;> simp [h]
    · intro i _ hne
      simp [hne]
    · simp
  simp [balance,ite_eq_iff,ite_and,aux]
  split <;> simp

noncomputable def mass (p : Ω → ℝ) : Arc Ω n → ℝ
  | .inl (_,i) => p i
  | .inr m => ∑ i ∈ E m, p i

theorem equation (p : Ω → ℝ) (d : Fin r → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ j, (∑ i, if t i = j then p i else 0) = d j) :
    C1.EquationOne (tail E) (head E t) source sink d (mass E p) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (⟨m,i⟩|m)
    · exact hp i
    exact sum_nonneg (fun i _ => hp i)
  · intro j
    rw [div_sink,neg_neg]
    exact ht j
  · rw [div_source]
    have he : ∑ i, p i = ∑ j, d j := by
      simp_rw [← ht]
      rw [sum_comm]
      simp
    exact congrArg Neg.neg he
  intro v hn hh
  cases v with
  | source => exact (hn rfl).elim
  | sink j => exact (hh j rfl).elim
  | enter m => rw [div_enter]; simp [mass]
  | leave m => rw [div_leave]; simp [mass]
  | stay m i => rw [div_pass]; simp [mass]

variable {E t} {j : Fin r}
abbrev Track (E : Fin n → Finset Ω) (t : Ω → Fin r) (j : Fin r) :=
  DirectedPath (tail E) (head E t) source (sink j)

theorem in_gate (q : Track E t j) (m : Fin n) :
    ∑ i ∈ E m, q.flow (strand m.succ i) = q.flow (gate m) := by
  have he := DirectedPath.div_flow (tail E) (head E t) q (enter m)
  rw [div_enter] at he
  simp [endpointBalance] at he
  omega

theorem out_gate (q : Track E t j) (m : Fin n) :
    ∑ i ∈ E m, q.flow (strand m.castSucc i) = q.flow (gate m) := by
  have he := DirectedPath.div_flow (tail E) (head E t) q (leave m)
  rw [div_leave] at he
  simp [endpointBalance] at he
  omega

theorem idle (q : Track E t j) (m : Fin n) (i : Ω) (hi : i ∉ E m) :
    q.flow (strand m.castSucc i) = q.flow (strand m.succ i) := by
  have he := DirectedPath.div_flow (tail E) (head E t) q (stay m i)
  rw [div_pass,if_neg hi] at he
  simp [endpointBalance] at he
  omega

theorem total (q : Track E t j) (l : Fin (n+1)) :
    ∑ i, q.flow (strand l i) = 1 := by
  induction l using Fin.reverseInduction with
  | last =>
    have he := DirectedPath.div_flow (tail E) (head E t) q source
    rw [div_source] at he
    simpa [endpointBalance] using he
  | cast m ih =>
    rw [← sum_add_sum_compl (E m)] at ih ⊢
    rw [in_gate] at ih
    rw [out_gate,← ih]
    congr 1
    exact sum_congr rfl fun i hi => idle q m i (mem_compl.mp hi)

theorem picked (q : Track E t j) (l : Fin (n+1)) :
    ∃ i : Ω, ∀ a, q.flow (strand l a) = if a = i then (1:ℤ) else 0 := by
  have he := total q l
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i => q.flow (strand l i))
    (s := univ) (by rw [he]; decide)
  have hone := (q.flow_eq_zero_or_one (strand l i)).resolve_left hi
  refine ⟨i,fun a => ?_⟩
  split
  · subst a
    exact hone
  rename_i hn
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun i => q.flow (strand l i))
    (subset_univ {a,i}) (fun i _ _ => q.flow_nonneg _)
  rw [sum_pair hn,he,hone] at hle
  have := q.flow_nonneg (strand l a)
  omega

theorem trace (q : Track E t j) :
    ∃ f : Fin (n+1) → Ω, t (f 0) = j ∧
      (∀ m : Fin n, Exchange (E m) (f m.succ) (f m.castSucc)) ∧
      ∀ m : Fin n, q.flow (gate m) = if f m.succ ∈ E m then 1 else 0 := by
  choose f hf using picked q
  refine ⟨f,?_,?_,?_⟩
  · have he := DirectedPath.div_flow (tail E) (head E t) q (sink j)
    rw [div_sink] at he
    have eq (i) : (if t i = j then q.flow (strand 0 i) else 0) =
        if i = f 0 then (if t (f 0) = j then (1:ℤ) else 0) else 0 := by
      rw [hf]
      by_cases h : i = f 0 <;> simp [h]
    simp only [eq,sum_ite_eq',mem_univ,if_true,endpointBalance] at he
    by_contra hn
    simp [hn] at he
  · intro m
    by_cases hn : f m.succ = f m.castSucc
    · exact Or.inl hn
    right
    constructor
    · by_contra h
      have he := idle q m (f m.succ) h
      simp [hf,hn] at he
    by_contra h
    have he := idle q m (f m.castSucc) h
    simp [hf,Ne.symm hn] at he
  · intro m
    rw [← in_gate]
    simp [hf]


/-- Concatenate the local exchanges in the order of the event list. -/
theorem assemble {l : ℕ} {d : Fin r → ℕ} {R : ℕ}
    (L : List (Finset (Fin l))) (f : Fin r → Fin (L.length+1) → Fin l)
    (hf : ∀ i, ∀ m : Fin L.length, Exchange (L.get m) (f i m.succ) (f i m.castSucc))
    (fit : ∀ m : Fin L.length,
      |weight d (L.get m) (fun i => f i m.succ) - ((L.get m).card : ℤ)| < (R : ℤ)) :
    Run d R L (fun i => f i 0) := by
  induction L with
  | nil => exact .free _
  | cons E L ih =>
    have prior := ih (fun i j => f i j.succ) (fun i m => hf i m.succ) (fun m => fit m.succ)
    exact .step prior (fit 0) (fun i => hf i 0)

end Msverify.K3.Game.Network

namespace Msverify.K3.Game

open Finset Network Network.Vertex

variable {k n : ℕ}

/-- Integer demands with real aggregate input. Neither support nor a cost
constraint is assumed in the conclusion. -/
def Strict (d : Fin k → ℕ) (R : ℕ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (x : A → ℝ),
    C1.Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
    C1.EquationOne u v s t (fun i => (d i : ℝ)) x →
    ∃ p : Routing u v s t, ∀ a,
      |routingLoad u v (fun i => (d i : ℝ)) p a - x a| < (R : ℝ)

theorem read_run {t : Fin n → Fin k} {d : Fin k → ℕ} {R : ℕ}
    (L : List (Finset (Fin n)))
    (p : Routing (Network.tail L.get) (Network.head L.get t) source sink)
    (hp : ∀ a, |routingLoad (Network.tail L.get) (Network.head L.get t)
      (fun i => (d i : ℝ)) p a - mass L.get (fun _ => 1) a| < (R : ℝ)) :
    ∃ f, (∀ i, t (f i) = i) ∧ Run d R L f := by
  let E := L.get
  choose f tf hf hg using fun i => trace (p i)
  refine ⟨_,tf,assemble L f hf ?_⟩
  intro m
  have hl : routingLoad (Network.tail E) (Network.head E t)
      (fun i => (d i : ℝ)) p (gate m) =
      (weight d (L.get m) (fun i => f i m.succ) : ℝ) := by
    rw [routingLoad,weight,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [hg]
    simp [mul_ite]
  specialize hp (gate m)
  rw [hl, mass, sum_const, nsmul_eq_mul, mul_one] at hp
  exact_mod_cast hp

theorem necessary {t : Fin n → Fin k} {d : Fin k → ℕ} {R : ℕ}
    (hc : Copies t d) (solve : Strict d R) : Wins t d R := by
  intro L
  let E := L.get
  have ht (j : Fin k) : (∑ i, if t i = j then (1 : ℝ) else 0) = (d j : ℝ) := by
    rw [← hc j,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  obtain ⟨p,hp⟩ := solve _ _ (Network.tail E) (Network.head E t) source sink
    (mass E (fun _ => 1)) ((C1.ranked_iff_acyclic _ _).mp (ranked E t))
    (fun i j h => Vertex.sink.inj h) (fun i => by simp)
    (equation E t _ _ (fun _ => by norm_num) ht)
  exact read_run L p hp

end Msverify.K3.Game
