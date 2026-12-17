/- Approximate real demands by a finite grid, then remove the additive loss. -/
import Msverify.K3.Independent.FiniteNetwork
import Msverify.K3.Independent.FiniteRouting

namespace Msverify.K3.Game

open Finset C1

namespace Limit

variable {k N : ℕ} [NeZero k] {V A : Type} [Fintype V] [Fintype A]
  [DecidableEq V] [DecidableEq A] {tail head : A → V} {s : V} {t : Fin k → V}
  {d : Fin k → ℝ} {x : A → ℝ}

omit [NeZero k] in
/-- Only a single arbitrary initial routing is needed to carry the
additional mass. There is no discrepancy condition on this routing. -/
theorem seed (ha : Acyclic tail head) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x) :
    Nonempty (Routing tail head s t) := by
  classical
  obtain ⟨z,hz,_⟩ := hx.exists_pathDecomposition tail head
    ((ranked_iff_acyclic _ _).mpr ha) hne (fun i => (hd i).le)
  have h (i) : Nonempty (DirectedPath tail head s (t i)) := by
    obtain ⟨w,_,hw,_⟩ := hz i
    by_contra! hn
    have h0 : ∑ p, w p = 0 := sum_eq_zero fun p _ => (hn.false p).elim
    exact (hd i).ne (h0.symm.trans hw)
  exact ⟨fun i => Classical.choice (h i)⟩

theorem largest_pos (hd : ∀ i, 0 < d i) : 0 < largest d :=
  (hd 0).trans_le (le_sup' d (mem_univ 0))

/-- Round up after normalizing the largest demand to N. A maximizer
has zero increment, so at most k−1 units are added in total. -/
theorem normalize (hN : 0 < N) (hd : ∀ i, 0 < d i) :
    ∃ (z : Fin k → ℕ) (b : Fin k → ℝ), (∀ i, 0 < z i) ∧ univ.sup z = N ∧
      (∀ i, 0 ≤ b i) ∧ (∑ i, b i) ≤ (k : ℝ)-1 ∧
      ∀ i, (z i : ℝ) = ((N : ℝ) / largest d) * d i + b i := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty d
  change largest d = d j at hj
  let r := (N : ℝ) / largest d
  let z (i) := ⌈r * d i⌉₊
  let b (i) := (z i : ℝ) - r * d i
  have hD := largest_pos hd
  have hr : 0 < r := div_pos (by exact_mod_cast hN) hD
  have hs : r * d j = (N : ℝ) := by
    rw [← hj]
    exact div_mul_cancel₀ _ hD.ne'
  have hz : z j = N := by simp [z,hs]
  have hle (i) : z i ≤ N := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left (show d i ≤ largest d from le_sup' d (mem_univ i)) hr.le).trans
      (div_mul_cancel₀ _ hD.ne').le)
  have hb (i) : 0 ≤ b i := sub_nonneg.mpr (Nat.le_ceil _)
  refine ⟨z,b,fun i => Nat.ceil_pos.mpr (mul_pos hr (hd i)),?_,hb,?_,fun i => ?_⟩
  · exact (Finset.sup_le (fun i _ => hle i)).antisymm (hz ▸ Finset.le_sup (f := z) (mem_univ j))
  · have hh (i : Fin k) (_ : i ∈ univ) : b i ≤ 1 - if i = j then (1:ℝ) else 0 := by
      split
      · subst i
        simp [b,hz,hs]
      have hh := Nat.ceil_lt_add_one (mul_pos hr (hd i)).le
      unfold b z
      linarith
    simpa [sum_sub_distrib] using sum_le_sum hh
  · unfold b r
    ring


omit [NeZero k] [Fintype V] in
theorem added {b z : Fin k → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : FractionalMultiflow tail head s t d x) (q : Routing tail head s t)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, z i = r*d i+b i) :
    FractionalMultiflow tail head s t z (fun a => r*x a + routingLoad tail head b q a) := by
  refine ⟨fun a => add_nonneg (mul_nonneg hr.le (hx.1 a))
    (routingLoad_nonneg tail head hb q a),fun v => ?_⟩
  have he : div tail head (fun a => r*x a + routingLoad tail head b q a) v =
      div tail head (fun a => r*x a) v + div tail head (routingLoad tail head b q) v := by
    simp only [div,sum_add_distrib]
    ring
  rw [he,div_const_mul,hx.2,div_routingLoad]
  simp only [multiflowBalance,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hz,realEndpointBalance_mul]
  unfold realEndpointBalance
  split_ifs <;> ring

omit [NeZero k] [Fintype V] [Fintype A] [DecidableEq V] in
theorem perturbation {b z : Fin k → ℝ} {r : ℝ} (p q : Routing tail head s t)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, z i = r*d i+b i) (a : A) :
    |r * (routingLoad tail head d p a - x a)| ≤
      |routingLoad tail head z p a - (r*x a + routingLoad tail head b q a)| + ∑ i, b i := by
  have he : routingLoad tail head z p a =
      r * routingLoad tail head d p a + routingLoad tail head b p a := by
    simp only [routingLoad,hz,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  have h (w : Routing tail head s t) :
      0 ≤ routingLoad tail head b w a ∧ routingLoad tail head b w a ≤ ∑ i, b i := by
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (hb i) (by exact_mod_cast (w i).flow_nonneg a)
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hb i)
      (by exact_mod_cast (w i).flow_le_one a)
  rw [he]
  apply abs_le.mpr
  have h0 := le_abs_self
    (r * routingLoad tail head d p a + routingLoad tail head b p a -
      (r * x a + routingLoad tail head b q a))
  have h1 := neg_le_abs
    (r * routingLoad tail head d p a + routingLoad tail head b p a -
      (r * x a + routingLoad tail head b q a))
  constructor <;> linarith [(h p).1,(h p).2,(h q).1,(h q).2]


omit [Fintype V] [DecidableEq V] in
/-- A hypothetical failure has a uniform positive gap since the graph
has only finitely many routings. -/
theorem gap (q : Routing tail head s t) (bad : ¬ Good tail head s t d x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Routing tail head s t, ∃ a,
      largest d + ε ≤ |routingLoad tail head d p a - x a| := by
  classical
  have h (p : Routing tail head s t) :
      ∃ a, largest d < |routingLoad tail head d p a - x a| := by
    obtain ⟨a,ha⟩ := fails_iff.mpr bad p
    refine ⟨a,?_⟩
    by_contra! hh
    rw [abs_le] at hh
    rcases ha with ha|ha <;> linarith
  choose a ha using h
  let y (p : Routing tail head s t) := |routingLoad tail head d p (a p) - x (a p)|
  obtain ⟨m,_,hm⟩ := exists_min_image univ y ⟨q,mem_univ _⟩
  refine ⟨y m-largest d,sub_pos.mpr (ha m),fun p => ⟨a p,?_⟩⟩
  rw [add_sub_cancel]
  exact hm p (mem_univ _)

end Limit

variable {k N R : ℕ} [NeZero k]

/-- A strict integer grid bound gives a bound for every real input,
losing at most k−1 additional units at scale largest(d)/N. -/
theorem grid_sharp (hN : 0 < N)
    (all : ∀ z : Fin k → ℕ, (∀ i, 0 < z i) → univ.sup z = N → Strict z R) :
    ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ),
      Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
      (∀ i, 0 < d i) → EquationOne u v s t d x →
      ∃ p : Routing u v s t, ∀ a,
        |routingLoad u v d p a - x a| < ((R : ℝ)+k-1)*largest d/N := by
  intro V A _ _ _ _ u v s t d x ha ht hne hd hx
  have hf := (equationOne_iff ht hne).mp hx
  obtain ⟨q⟩ := Limit.seed ha hne hd hf
  obtain ⟨z,b,hz,hmax,hb,hs,he⟩ := Limit.normalize hN hd
  have hD := Limit.largest_pos hd
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let r := (N : ℝ)/largest d
  have hr : 0 < r := div_pos hN' hD
  have hy := Limit.added (z := fun i => (z i : ℝ)) hr hf q hb he
  obtain ⟨p,hp⟩ := all z hz hmax V A u v s t _ ha ht hne ((equationOne_iff ht hne).mpr hy)
  refine ⟨p,fun a => ?_⟩
  have h := Limit.perturbation (z := fun i => (z i : ℝ)) (x := x)
    (r := r) (d := d) p q hb he a
  rw [abs_mul,abs_of_pos hr] at h
  have hlt : r * |routingLoad u v d p a - x a| < (R : ℝ)+k-1 := by
    linarith [hp a]
  rw [lt_div_iff₀ hN']
  unfold r at hlt
  rw [div_mul_eq_mul_div,div_lt_iff₀ hD] at hlt
  rwa [mul_comm _ (N : ℝ)]

theorem grid (hN : 0 < N)
    (all : ∀ z : Fin k → ℕ, (∀ i, 0 < z i) → univ.sup z = N → Strict z R) :
    ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ),
      Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
      (∀ i, 0 < d i) → EquationOne u v s t d x →
      ∃ p : Routing u v s t, ∀ a,
        |routingLoad u v d p a - x a| < ((R : ℝ)+k)*largest d/N := by
  intro V A _ _ _ _ u v s t d x ha ht hne hd hx
  obtain ⟨p,hp⟩ := grid_sharp hN all V A u v s t d x ha ht hne hd hx
  exact ⟨p,fun a => (hp a).trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Limit.largest_pos hd).le) (by positivity))⟩


/-- Strict discrepancy below max(z)+1 at every positive integer
demand vector suffices for the original weak real-demand question. -/
theorem real_of_all (k : ℕ) [NeZero k]
    (all : ∀ d : Fin k → ℕ, (∀ i, 0 < d i) → Strict d (univ.sup d + 1)) :
    C1.At k := by
  intro V A _ _ _ _ u v s t d x ha ht hne hd hx
  by_contra bad
  obtain ⟨q⟩ := Limit.seed ha hne hd ((equationOne_iff ht hne).mp hx)
  obtain ⟨ε,hε,hgap⟩ := Limit.gap q bad
  have hD := Limit.largest_pos hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((k : ℝ) * largest d / ε)
  have hN' : (0:ℝ) < N := (by positivity : 0 ≤ (k : ℝ) * largest d / ε).trans_lt hN
  have hsolve (z : Fin k → ℕ) (hz : ∀ i, 0 < z i) (hm : univ.sup z = N) :
      Strict z (N+1) := by
    rw [← hm]
    exact all z hz
  obtain ⟨p,hp⟩ := grid_sharp (by exact_mod_cast hN') hsolve V A u v s t d x ha ht hne hd hx
  obtain ⟨a,ha'⟩ := hgap p
  have hh := ha'.trans_lt (hp a)
  rw [lt_div_iff₀ hN'] at hh
  push_cast at hh
  linarith [(div_lt_iff₀ hε).mp hN]

end Msverify.K3.Game
