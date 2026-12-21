/- H01–H03 on actual paths. See LocalSearch.md for the hypotheses on the
space of perturbations. -/
import Msverify.K3.Historical.Proofs
import Msverify.Foundations.RealDecomposition

namespace Msverify.K3.Historical.Search

open H01

variable {A V I : Type*} [Fintype A] [Fintype V] [Fintype I]
variable [DecidableEq A] [DecidableEq V] [DecidableEq I]
variable {tail head : A → V} {s : V} {t : I → V}
variable (d : I → ℝ) (x : A → ℝ) (r : Routing tail head s t)

def Weak : Prop :=
  ∀ i (p : DirectedPath tail head s (t i)),
    potential x (routingLoad tail head d r) ≤
      potential x (routingLoad tail head d (Function.update r i p))

def Neighbor (r r' : Routing tail head s t) : Prop :=
  ∃ (i : I) (p : DirectedPath tail head s (t i)), r' = Function.update r i p

omit [Fintype A] [Fintype V] [DecidableEq V] in
theorem presence {v : V} (p : DirectedPath tail head s v) (a : A) :
    indicator p.arcs.toFinset a = (p.flow a : ℝ) := by
  by_cases h : a ∈ p.arcs
  · simp [indicator, h, (p.flow_eq_one_iff_mem a).2 h]
  · simp [indicator, h, (p.flow_eq_zero_iff_not_mem a).2 h]

omit [Fintype A] [Fintype V] [DecidableEq V] in
theorem update_load (i : I) (p : DirectedPath tail head s (t i)) :
    routingLoad tail head d (Function.update r i p) =
      movedLoad (routingLoad tail head d r) (d i) (r i).arcs.toFinset p.arcs.toFinset := by
  ext a
  unfold movedLoad routingLoad
  rw [presence, presence, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => d j * ((r j).flow a : ℝ))
      (Finset.mem_univ i), Function.update_self]
  have h : (∑ j ∈ Finset.univ.erase i, d j * ((Function.update r i p j).flow a : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, d j * ((r j).flow a : ℝ) := by
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  ring

omit [Fintype V] [DecidableEq V] in
theorem weak_iff (hd : ∀ i, 0 < d i) :
    Weak d x r ↔ ∀ i (p : DirectedPath tail head s (t i)),
      let w := localWeight x (routingLoad tail head d r) (d i) (r i).arcs.toFinset
      (∑ a, ((r i).flow a : ℝ) * w a) ≤ ∑ a, (p.flow a : ℝ) * w a := by
  have cost {v} (p : DirectedPath tail head s v) (w : A → ℝ) :
      (∑ a, (p.flow a : ℝ) * w a) = pathCost w p.arcs.toFinset := by
    simp_rw [← presence]
    simp [indicator, pathCost, -List.mem_toFinset]
  unfold Weak
  apply forall_congr'
  intro i
  apply forall_congr'
  intro p
  dsimp only
  rw [cost, cost, update_load, ← sub_nonneg, quadratic_move_weight_formula,
    mul_nonneg_iff_of_pos_left (hd i), sub_nonneg]

omit [Fintype V] in
theorem equilibrium (hd : ∀ i, 0 < d i) (hw : Weak d x r)
    (f : I → A → ℝ)
    (hdec : ∀ i, PathDecomposition tail head s (t i) (d i) (f i))
    (hs : ∀ a, ∑ i, f i a = x a) :
    2 * potential x (routingLoad tail head d r) ≤
      ∑ i, (d i)^2 * ((∑ a, ((r i).flow a : ℝ)) + ∑ a, f i a / d i) := by
  apply H02.equilibrium_inequality d (fun i a => (r i).flow a)
    (fun i a => f i a / d i) (fun a => routingLoad tail head d r a - x a)
    (fun i => (hd i).le)
  · intro i a
    rcases (r i).flow_eq_zero_or_one a with h|h <;> simp [h]
  · exact fun i a => div_nonneg ((hdec i).flow_nonneg tail head a) (hd i).le
  · intro a
    rw [← hs, routingLoad, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_div_cancel₀ _ (hd i).ne']
  · intro i
    obtain ⟨w,hn,ht,hf⟩ := hdec i
    let c := localWeight x (routingLoad tail head d r) (d i) (r i).arcs.toFinset
    have he : ∀ a, c a = 2 * (routingLoad tail head d r a - x a) + d i -
        2 * d i * ((r i).flow a : ℝ) := fun a => by simp [c, localWeight, presence]
    simp_rw [← he]
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun p _ => mul_le_mul_of_nonneg_left ((weak_iff d x r hd).mp hw i p)
        (div_nonneg (hn p) (hd i).le))
    change (∑ p, w p / d i * ∑ a, ((r i).flow a : ℝ) * c a) ≤
      ∑ p, w p / d i * ∑ a, (p.flow a : ℝ) * c a at h
    rw [← Finset.sum_mul, ← Finset.sum_div, ht, div_self (hd i).ne', one_mul] at h
    refine h.trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [hf, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring

theorem equilibrium_of_aggregate (hd : ∀ i, 0 < d i) (hw : Weak d x r)
    (dag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hx : FractionalMultiflow tail head s t d x) :
    ∃ f : I → A → ℝ,
      (∀ i, PathDecomposition tail head s (t i) (d i) (f i)) ∧
      (∀ a, ∑ i, f i a = x a) ∧
      2 * potential x (routingLoad tail head d r) ≤
        ∑ i, (d i)^2 * ((∑ a, ((r i).flow a : ℝ)) + ∑ a, f i a / d i) := by
  obtain ⟨f,hdec,hs⟩ := hx.exists_pathDecomposition tail head dag ht (fun i => (hd i).le)
  exact ⟨f,hdec,hs,equilibrium d x r hd hw f hdec hs⟩

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem feasible_convex :
    Convex ℝ {y | FractionalMultiflow tail head s t d y} := by
  intro u hu v hv b c hb hc hbc
  refine ⟨fun a => add_nonneg (mul_nonneg hb (hu.1 a)) (mul_nonneg hc (hv.1 a)), ?_⟩
  intro w
  have eq : div tail head (b • u + c • v) w =
      b * div tail head u w + c * div tail head v w := by
    simp only [div, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [eq, hu.2, hv.2, ← add_mul, hbc, one_mul]

open H03

theorem strict_reduction (hd : ∀ i, 0 < d i) (ht : ∀ i, t i ≠ s)
    (hx : FractionalMultiflow tail head s t d x)
    (budget : ℝ)
    (hg : ∀ z, FractionalMultiflow tail head s t d z →
      GenericPotential (routingLoad tail head d (s := s) (terminal := t)) z →
      ∀ p : Routing tail head s t, StrictLocalMinimum (routingLoad tail head d) Neighbor z p →
      FinalGoodAt (routingLoad tail head d) budget z p) :
    ∃ p : Routing tail head s t, FinalGoodAt (routingLoad tail head d) budget x p := by
  have hp : ∀ i, Nonempty (DirectedPath tail head s (t i)) := fun i =>
    ⟨(RealDecomposition.supported_path tail head hx
      (fun j => (hd j).le) i (hd i) (ht i)).choose⟩
  letI : Nonempty (Routing tail head s t) := ⟨fun i => Classical.choice (hp i)⟩
  exact strict_local_minimum_reduction_on_convex
    (routingLoad tail head d) Neighbor budget
    {z | FractionalMultiflow tail head s t d z} (feasible_convex d)
    (routingLoad_is_fractional tail head (fun i => (hd i).le))
    (fun z hz p h hmin => hg z hz h p hmin) x hx

end Msverify.K3.Historical.Search
