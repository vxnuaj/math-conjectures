/- Strict rounding with costs for divisible tails and for three demands.
See PriceBounds.md for the statements and sources. -/
import Msverify.EstablishedBounds.DemandChange
import Msverify.ExternalInputs.DGG.Cycles

namespace Msverify.PriceBounds
open EstablishedBounds ExternalInputs DemandChange

variable {n k : ℕ} {d : Fin k → ℝ} {R : ℝ}

/-- Lower the first demand to the second. The transfer spends exactly the
difference, so its strict radius is the original first demand. -/
theorem divisible_tail {d : Fin (n+2) → ℝ} (h01 : d 1 ≤ d 0)
    (hc : PositiveDivisibilityChain (fun i : Fin (n+1) => d i.succ)) :
    Bound d (d 0) := by
  let e : Fin (n+2) → ℝ := Fin.cases (d 1) (fun i => d i.succ)
  have h1 : 0 < d 1 := hc.1 0
  have hd (i) : 0 < d i := Fin.cases (h1.trans_le h01) hc.1 i
  have he : PositiveDivisibilityChain e := by
    refine ⟨fun i => Fin.cases h1 hc.1 i, realDivides_all_of_adjacent e ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact realDivides_refl (d 1)
    · exact hc.2 j.castSucc j.succ (Fin.castSucc_le_succ j)
  have eq : e 0 + ∑ i, |d i - e i| = d 0 := by
    rw [Fin.sum_univ_succ]
    simp [e, abs_of_nonneg (sub_nonneg.mpr h01)]
  rw [← eq]
  exact transfer (chain he) hd he.1

/-- Work in the original index order even if the radius was obtained by sorting. -/
theorem reindex (σ : Equiv.Perm (Fin k)) (h : Bound (d ∘ σ) R) : Bound d R := by
  intro V A fv fa ev ea u v s t x c hg ht hx
  have hf : FractionalMultiflow u v s (t ∘ σ) (d ∘ σ) x :=
    ⟨hx.1, fun w => by rw [C1.permute_balance, hx.2]⟩
  obtain ⟨r,hr,hc⟩ := h V A u v s (t ∘ σ) x c hg (fun i => ht (σ i)) hf
  obtain ⟨p,hp⟩ := C1.unpermute (d := d) σ r
  rw [← funext hp] at hr hc
  exact ⟨p,hr,hc⟩

theorem permuted_tail {d : Fin (n+2) → ℝ} (σ : Equiv.Perm (Fin (n+2)))
    (hs : Antitone (d ∘ σ))
    (hc : PositiveDivisibilityChain (fun i : Fin (n+1) => d (σ i.succ))) :
    Bound d (C1.largest d) := by
  rw [C1.sorted_maximum hs]
  exact reindex σ (divisible_tail (hs (Fin.zero_le 1)) hc)

variable {u v D : ℝ} {j : ℕ}

/-- The two replacements can be made in a single transfer from a full chain. -/
theorem replacement {d : Fin 3 → ℝ} (h1 : 0 < d 1) (h01 : d 1 ≤ d 0) (hj : 1 ≤ j) :
    let e : Fin 3 → ℝ := ![d 1, d 1, d 1 / j]
    PositiveDivisibilityChain e ∧
    d 0 + |d 2 - d 1 / j| = e 0 + ∑ i, |d i - e i| := by
  let e : Fin 3 → ℝ := ![d 1, d 1, d 1 / j]
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have he (i) : 0 < e i := by
    fin_cases i
    · exact h1
    · exact h1
    · exact div_pos h1 hj'
  refine ⟨⟨he, realDivides_all_of_adjacent e ?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact realDivides_refl (d 1)
    · refine ⟨j,?_⟩
      change d 1 = ((j : ℤ) : ℝ) * (d 1 / j)
      rw [Int.cast_natCast, mul_div_cancel₀ _ hj'.ne']
  · simp [Fin.sum_univ_three, abs_of_nonneg (sub_nonneg.mpr h01)]
    ring

noncomputable def surcharge (u v : ℝ) : ℝ :=
  let m : ℝ := ⌊u / v⌋₊
  min (u / m - v) (v - u / (m+1))

theorem neighbors (hv : 0 < v) (hvu : v ≤ u) :
    let m := ⌊u / v⌋₊
    1 ≤ m ∧ v ≤ u / m ∧ u / ((m : ℝ) + 1) < v := by
  let m := ⌊u / v⌋₊
  have hu := hv.trans_le hvu
  have hm : 1 ≤ m := Nat.le_floor (by push_cast; exact (one_le_div hv).mpr hvu)
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  refine ⟨hm, (le_div_iff₀ hp).mpr ?_, (div_lt_iff₀ (by positivity : 0 < (m : ℝ)+1)).mpr ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hv).mp (Nat.floor_le (by positivity))
  · rw [mul_comm]
    exact (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (u / v))

theorem choose_neighbor (hv : 0 < v) (hvu : v ≤ u) :
    let m := ⌊u / v⌋₊
    ∃ j : ℕ, (j = m ∨ j = m+1) ∧ 1 ≤ j ∧ surcharge u v = |v - u / j| := by
  let m := ⌊u / v⌋₊
  obtain ⟨hm,hl,hr⟩ := neighbors hv hvu
  unfold surcharge
  rcases le_total (u / m - v) (v - u / ((m : ℝ)+1)) with h|h
  · refine ⟨m,Or.inl rfl,hm,?_⟩
    rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]
  · refine ⟨m+1,Or.inr rfl,Nat.succ_pos _,?_⟩
    rw [min_eq_right h, Nat.cast_add, Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hr.le)]

theorem radius_bounds (hv : 0 < v) (hvu : v ≤ u) (huD : u ≤ D) :
    let m : ℝ := ⌊u / v⌋₊
    D ≤ D + surcharge u v ∧
    D + surcharge u v ≤ D + u / (2*m*(m+1)) ∧
    D + u / (2*m*(m+1)) ≤ 5*D/4 := by
  let m : ℝ := ⌊u / v⌋₊
  obtain ⟨hm,hl,hr⟩ := neighbors hv hvu
  have hm' : 1 ≤ m := by unfold m; exact_mod_cast hm
  have hp : 0 < m := by linarith
  have hu := hv.trans_le hvu
  have havg : (u / m - v) + (v - u / (m+1)) = 2 * (u / (2*m*(m+1))) := by
    field_simp
    ring
  have hden : 4 ≤ 2*m*(m+1) := by nlinarith
  change D ≤ D + min (u / m - v) (v - u / (m+1)) ∧
    D + min (u / m - v) (v - u / (m+1)) ≤ D + u / (2*m*(m+1)) ∧
    D + u / (2*m*(m+1)) ≤ 5*D/4
  refine ⟨le_add_of_nonneg_right (le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)),?_,?_⟩
  · linarith [min_le_left (u / m - v) (v - u / (m+1)),
      min_le_right (u / m - v) (v - u / (m+1))]
  · linarith [div_le_div_of_nonneg_left hu.le (by norm_num) hden]

theorem surcharge_le (hv : 0 < v) (hvu : v ≤ u) (hj : 1 ≤ j) :
    surcharge u v ≤ |v - u / j| := by
  let m := ⌊u / v⌋₊
  have hu := hv.trans_le hvu
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  unfold surcharge
  by_cases hjm : j ≤ m
  · apply (min_le_left _ _).trans
    have h := div_le_div_of_nonneg_left hu.le hp (by exact_mod_cast hjm : (j : ℝ) ≤ m)
    linarith [neg_le_abs (v - u / j)]
  · apply (min_le_right _ _).trans
    have hle : (m : ℝ)+1 ≤ j := by exact_mod_cast (show m+1 ≤ j by omega)
    have h := div_le_div_of_nonneg_left hu.le (by positivity) hle
    linarith [le_abs_self (v - u / j)]

/-- Optimality only among transfer bounds from full chains in this order. -/
theorem optimal_chain {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) (hs : Antitone d) :
    IsLeast {r : ℝ | ∃ e : Fin 3 → ℝ, PositiveDivisibilityChain e ∧
      r = e 0 + ∑ i, |d i - e i|} (d 0 + surcharge (d 1) (d 2)) := by
  have h12 := hs (by decide : (1 : Fin 3) ≤ 2)
  constructor
  · obtain ⟨j,_,hj,eq⟩ := choose_neighbor (hd 2) h12
    rw [eq]
    exact ⟨_, replacement (hd 1) (hs (Fin.zero_le 1)) hj⟩
  · rintro _ ⟨e,he,rfl⟩
    obtain ⟨z,hz⟩ := he.2 1 2 (by decide)
    have hz' : 0 < z := by
      have h : 0 < (z : ℝ) * e 2 := hz ▸ he.1 1
      exact_mod_cast pos_of_mul_pos_left h (he.1 2).le
    let j := z.toNat
    have hj : 1 ≤ j := by omega
    have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hj0 : 0 < (j : ℝ) := by linarith
    have heq : e 1 = (j : ℝ) * e 2 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz'.le]
      exact hz
    have bound : |e 2 - d 1 / j| ≤ |d 1 - e 1| := by
      have eq : (e 1 - d 1) / j = e 2 - d 1 / j := by
        rw [sub_div, heq, mul_div_cancel_left₀ _ hj0.ne']
      rw [← eq, abs_div, abs_of_pos hj0, abs_sub_comm (e 1)]
      exact div_le_self (abs_nonneg _) hj'
    rw [Fin.sum_univ_three]
    linarith [surcharge_le (hd 2) h12 hj, abs_sub_le (d 2) (e 2) (d 1 / j),
      le_abs_self (d 0 - e 0)]

/-- A tie attaining the universal factor in the transfer estimate alone. -/
theorem tie :
    let d : Fin 3 → ℝ := ![4,4,3]
    IsLeast {r : ℝ | ∃ e : Fin 3 → ℝ, PositiveDivisibilityChain e ∧
      r = e 0 + ∑ i, |d i - e i|} (5 * d 0 / 4) := by
  intro d
  have hd (i) : 0 < d i := by fin_cases i <;> norm_num [d]
  have hs : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [d] <;> revert hij <;> decide
  have eq : 5 * d 0 / 4 = d 0 + surcharge (d 1) (d 2) := by
    change 5 * (4 : ℝ) / 4 = 4 + surcharge 4 3
    norm_num [surcharge]
  rw [eq]
  exact optimal_chain hd hs

theorem sorted_three {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) (hs : Antitone d) :
    Bound d (d 0 + surcharge (d 1) (d 2)) := by
  obtain ⟨e,he,eq⟩ := (optimal_chain hd hs).1
  rw [eq]
  exact transfer (chain he) hd he.1

theorem permuted_three {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) (σ : Equiv.Perm (Fin 3))
    (hs : Antitone (d ∘ σ)) :
    Bound d (C1.largest d + surcharge (d (σ 1)) (d (σ 2))) := by
  rw [C1.sorted_maximum hs]
  exact reindex σ (sorted_three (fun i => hd (σ i)) hs)

theorem five_fourths {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    Bound d (5 * C1.largest d / 4) := by
  obtain ⟨σ,hs⟩ := C1.exists_sort d
  have hr : C1.largest d + surcharge (d (σ 1)) (d (σ 2)) ≤ 5 * C1.largest d / 4 := by
    rw [C1.sorted_maximum hs]
    obtain ⟨_,h₁,h₂⟩ := radius_bounds (hd (σ 2)) (hs (by decide : (1 : Fin 3) ≤ 2))
      (hs (Fin.zero_le 1))
    exact h₁.trans h₂
  intro V A fv fa ev ea f g s t x c hg ht hx
  obtain ⟨p,hp,hc⟩ := permuted_three hd σ hs V A f g s t x c hg ht hx
  exact ⟨p,fun a => (hp a).trans_le hr,hc⟩

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {f g : A → V} {s : V} {t : Fin k → V} {x : A → ℝ}

/-- One distribution works for all prices. The selected term may depend on the price. -/
def Signed (f g : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ) (R : ℝ) :
    Prop :=
  ∃ w : FiniteProbability (Routing f g s t),
    w.IsBarycenter (routingLoad f g d) x ∧
    (∀ p, 0 < w.weight p → ∀ a, |routingLoad f g d p a - x a| < R) ∧
    ∀ c : A → ℝ, ∃ p, 0 < w.weight p ∧ cost c (routingLoad f g d p) ≤ cost c x

theorem signed_of_bound (h : Bound d R) (hg : C1.Acyclic f g) (hi : Function.Injective t)
    (ht : ∀ i, t i ≠ s) (hx : C1.EquationOne f g s t d x) :
    Signed f g s t d x R := by
  obtain ⟨w,hm,hs⟩ := mixture h ((C1.ranked_iff_acyclic f g).mpr hg)
    ht ((C1.equationOne_iff hi ht).mp hx)
  exact ⟨w,hm,hs,TwoCost.select (ok := fun p => 0 < w.weight p) w hm (fun _ hp => hp)⟩

theorem tail_dag {d : Fin (n+2) → ℝ} {t : Fin (n+2) → V}
    (hg : C1.Acyclic f g) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hx : C1.EquationOne f g s t d x) (σ : Equiv.Perm (Fin (n+2))) (hs : Antitone (d ∘ σ))
    (hc : PositiveDivisibilityChain (fun i : Fin (n+1) => d (σ i.succ))) :
    Signed f g s t d x (C1.largest d) :=
  signed_of_bound (permuted_tail σ hs hc) hg hi ht hx

theorem three_dag {d : Fin 3 → ℝ} {t : Fin 3 → V}
    (hg : C1.Acyclic f g) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne f g s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    let D := C1.largest d
    let u := d (σ 1)
    let v := d (σ 2)
    let m : ℝ := ⌊u / v⌋₊
    let R := D + min (u / m - v) (v - u / (m+1))
    D ≤ R ∧ R ≤ D + u / (2*m*(m+1)) ∧ D + u / (2*m*(m+1)) ≤ 5*D/4 ∧
    Signed f g s t d x R := by
  have h01 : d (σ 1) ≤ C1.largest d := Finset.le_sup' _ (Finset.mem_univ _)
  obtain ⟨h₁,h₂,h₃⟩ :=
    radius_bounds (hd (σ 2)) (hs (by decide : (1 : Fin 3) ≤ 2)) h01
  exact ⟨h₁,h₂,h₃,signed_of_bound (permuted_three hd σ hs) hg hi ht hx⟩

theorem five_fourths_dag {d : Fin 3 → ℝ} {t : Fin 3 → V}
    (hg : C1.Acyclic f g) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne f g s t d x) :
    Signed f g s t d x (5 * C1.largest d / 4) :=
  signed_of_bound (five_fourths hd) hg hi ht hx

/-- On arbitrary digraphs the mean only has to be dominated by the input.
Every selected routing avoids zero arcs of the input. -/
def Upper (f g : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ) (R : ℝ) :
    Prop :=
  ∃ w : FiniteProbability (Routing f g s t),
    (∀ a, w.expectation (fun p => routingLoad f g d p a) ≤ x a) ∧
    (∀ p, 0 < w.weight p → ∀ a, routingLoad f g d p a < x a + R ∧
      (x a = 0 → routingLoad f g d p a = 0)) ∧
    ∀ c : A → ℝ, (∀ a, 0 ≤ c a) → ∃ p, 0 < w.weight p ∧
      cost c (routingLoad f g d p) ≤ cost c x

open CostTransfer in
theorem upper_of_bound (h : Bound d R) (hR : 0 < R)
    (ht : ∀ i, t i ≠ s) (hx : FractionalMultiflow f g s t d x) :
    Upper f g s t d x R := by
  classical
  obtain ⟨y,hy,hle,hac⟩ := DGG.cancel hx
  let present := fun a => 0 < y a
  let F := f ∘ (@Subtype.val _ present)
  let G := g ∘ (@Subtype.val _ present)
  have hz (a) (ha : ¬present a) : y a = 0 := le_antisymm (not_lt.mp ha) (hy.1 a)
  have hf : FractionalMultiflow F G s t d (y ∘ Subtype.val) :=
    ⟨fun a => hy.1 a.val,fun z => (restrict_div present f g y hz z).trans (hy.2 z)⟩
  obtain ⟨w,hm,hs⟩ := mixture h ((C1.ranked_iff_acyclic F G).mpr hac) ht hf
  let lift : Routing F G s t → Routing f g s t := fun p i => liftPath (p i)
  have on_arc (a : Subtype present) (p : Routing F G s t) :
      routingLoad f g d (lift p) a.val = routingLoad F G d p a :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (lift p i).flow a.val = _ from lift_present (p i) a]
  have off_arc (a) (ha : ¬present a) (p : Routing F G s t) :
      routingLoad f g d (lift p) a = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [show (lift p i).flow a = 0 from lift_absent (p i) ha, Int.cast_zero, mul_zero]
  have mean : (w.map lift).IsBarycenter (routingLoad f g d) y := by
    intro a
    rw [FiniteProbability.expectation_map]
    by_cases ha : present a
    · simp_rw [on_arc ⟨a,ha⟩]
      exact hm ⟨a,ha⟩
    · simp_rw [off_arc a ha, FiniteProbability.expectation_const, hz a ha]
  refine ⟨w.map lift,fun a => (mean a).le.trans (hle a),?_,?_⟩
  · intro q hq a
    obtain ⟨p,rfl,hp⟩ := w.exists_positive_of_map_weight_pos lift hq
    by_cases ha : present a
    · have hu : routingLoad F G d p ⟨a,ha⟩ - y a < R := (abs_lt.mp (hs p hp ⟨a,ha⟩)).2
      rw [on_arc ⟨a,ha⟩]
      exact ⟨by linarith [hle a],fun he => ((ha.trans_le (hle a)).ne' he).elim⟩
    · rw [off_arc a ha]
      exact ⟨add_pos_of_nonneg_of_pos (hx.1 a) hR,fun _ => rfl⟩
  · intro c hc
    obtain ⟨p,hp,hl⟩ := TwoCost.select (ok := fun p => 0 < (w.map lift).weight p)
      (w.map lift) mean (fun _ hp => hp) c
    exact ⟨p,hp,hl.trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (hc a))⟩

theorem tail_cyclic {d : Fin (n+2) → ℝ} {t : Fin (n+2) → V}
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hx : C1.EquationOne f g s t d x) (σ : Equiv.Perm (Fin (n+2))) (hs : Antitone (d ∘ σ))
    (hc : PositiveDivisibilityChain (fun i : Fin (n+1) => d (σ i.succ))) :
    Upper f g s t d x (C1.largest d) := by
  have hD : 0 < C1.largest d :=
    (hc.1 0).trans_le (Finset.le_sup' d (Finset.mem_univ _))
  exact upper_of_bound (permuted_tail σ hs hc) hD ht ((C1.equationOne_iff hi ht).mp hx)

theorem three_cyclic {d : Fin 3 → ℝ} {t : Fin 3 → V}
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne f g s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    Upper f g s t d x (C1.largest d + surcharge (d (σ 1)) (d (σ 2))) := by
  have h01 : d (σ 1) ≤ C1.largest d := Finset.le_sup' _ (Finset.mem_univ _)
  have hR := (hd (σ 1)).trans_le (h01.trans
    (radius_bounds (hd (σ 2)) (hs (by decide : (1 : Fin 3) ≤ 2)) h01).1)
  exact upper_of_bound (permuted_three hd σ hs) hR ht ((C1.equationOne_iff hi ht).mp hx)

theorem five_fourths_cyclic {d : Fin 3 → ℝ} {t : Fin 3 → V}
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne f g s t d x) :
    Upper f g s t d x (5 * C1.largest d / 4) := by
  have hD : 0 < C1.largest d := (hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0))
  exact upper_of_bound (five_fourths hd) (by positivity) ht ((C1.equationOne_iff hi ht).mp hx)

end Msverify.PriceBounds
