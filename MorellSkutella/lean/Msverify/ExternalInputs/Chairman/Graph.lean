/-
Liu and Reis, arXiv:2511.18546v1, §2, Figure 1, p. 3.
An arbitrary feasible aggregate flow on the full parallel chains is enough.
-/
import Msverify.ExternalInputs.Chairman.Assignment
import Msverify.ExternalInputs.Chairman.Chains

namespace Msverify.ExternalInputs.Chairman

open Finset C1

variable {m n : ℕ} [NeZero n] {d : Fin n → ℝ}

omit [NeZero n] in
private lemma cell_le {f : Fin m → Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (hcol : ∀ j, ∑ i, f i j = d j) (i : Fin m) (j : Fin n) :
    f i j ≤ d j :=
  (single_le_sum (f := fun a => f a j) (fun a _ => hf a j) (mem_univ i)).trans (hcol j).le

/-- Translate the theorem to finite indices and column masses. -/
theorem select_load (hm : 1 < m) (hd : ∀ j, 0 < d j) {f : Fin m → Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (hcol : ∀ j, ∑ i, f i j = d j) :
    ∃ σ : Fin n → Fin m, ∀ i j,
      |∑ b ∈ Iic j, (f i b - if i = σ b then d b else 0)| ≤
        (1 - 1 / (2 * (m : ℝ) - 2)) * largest d := by
  let w := fun j => if h : j < n then d ⟨j, h⟩ else 0
  let x := fun i j => if a : i < m then
      if b : j < n then f ⟨i, a⟩ ⟨j, b⟩ / d ⟨j, b⟩ else 0
    else 0
  have weight (j : Fin n) : w j.val = d j := dif_pos j.isLt
  have share (i : Fin m) (j : Fin n) : x i.val j.val = f i j / d j := by
    simp [x]
  have he : FractionalAssignment m n x := by
    constructor
    · intro i hi j hj
      let a : Fin m := ⟨i, hi⟩
      let b : Fin n := ⟨j, hj⟩
      change 0 ≤ x a.val b.val ∧ x a.val b.val ≤ 1
      rw [share]
      exact ⟨div_nonneg (hf a b) (hd b).le, (div_le_one (hd b)).mpr (cell_le hf hcol a b)⟩
    · intro j hj
      let b : Fin n := ⟨j, hj⟩
      rw [sum_range]
      change ∑ i : Fin m, x i.val b.val = 1
      simp_rw [share]
      rw [← sum_div, hcol, div_self (hd b).ne']
  have hw (j) (hj : j < n) : 0 < w j := by simpa [w, hj] using hd ⟨j, hj⟩
  have hD : IsMaximumOn n w (largest d) := by
    constructor
    · intro j hj
      simpa [w, hj, largest] using le_sup' d (mem_univ (⟨j, hj⟩ : Fin n))
    · obtain ⟨j, _, eq⟩ := exists_mem_eq_sup' univ_nonempty d
      exact ⟨j.val, j.isLt, (weight j).trans eq.symm⟩
  obtain ⟨s, hs, h⟩ := select hm he hw hD
  let σ := fun j : Fin n => (⟨s j.val, hs j.val j.isLt⟩ : Fin m)
  refine ⟨σ, fun i j => ?_⟩
  have eq : (∑ b ∈ Iic j, (f i b - if i = σ b then d b else 0)) =
      ∑ b ∈ range (j.val+1), w b * (x i.val b - indicator s i.val b) := by
    refine sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
    · exact fun b hb => mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp hb)))
    · exact fun _ _ _ _ heq => Fin.ext heq
    · intro b hb
      have hbj := Nat.le_of_lt_succ (mem_range.mp hb)
      exact ⟨⟨b, hbj.trans_lt j.isLt⟩, mem_Iic.mpr (Fin.le_def.mpr hbj), rfl⟩
    · intro b _
      rw [weight, share, mul_sub, mul_div_cancel₀ _ (hd b).ne']
      simp [indicator, Fin.ext_iff, σ, mul_ite]
  rw [eq]
  exact h i.val i.isLt _ j.isLt

namespace Chains

variable {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {t : Fin n → V} {x : A → ℝ}
  (G : Chains tail head s t m)

/-- Simultaneous arc bounds. The improved factor is on the chain arcs,
while the absolute error at a terminal attachment is at most its demand. -/
theorem round (hm : 1 < m) (hi : Function.Injective t) (ht : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : EquationOne tail head s t d x) :
    ∃ p : Routing tail head s t, ∀ i j,
      |x (G.rail i j) - routingLoad tail head d p (G.rail i j)| ≤
        (1 - 1 / (2 * (m : ℝ) - 2)) * largest d ∧
      |x (G.exitArc i j) - routingLoad tail head d p (G.exitArc i j)| ≤ d j := by
  let f := fun i j => x (G.exitArc i j)
  have hf (i j) : 0 ≤ f i j := hx.1 _
  have hcol : ∀ j, ∑ i, f i j = d j := G.column hi ht hx
  obtain ⟨σ, hσ⟩ := select_load hm hd hf hcol
  obtain ⟨p, hp⟩ := G.route ht d σ
  have hy := (equationOne_iff hi ht).mpr
    (routingLoad_is_fractional tail head (fun j => (hd j).le) p)
  refine ⟨p, fun i j => ⟨?_, ?_⟩⟩
  · rw [G.rail_load hx, G.rail_load hy, ← sum_sub_distrib]
    simp_rw [hp]
    exact hσ i j
  · rw [hp]
    have lower := hf i j
    have upper := cell_le hf hcol i j
    change |f i j - _| ≤ d j
    split
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr upper)]
      exact sub_le_self _ lower
    · rw [sub_zero, abs_of_nonneg lower]
      exact upper

end Chains

end Msverify.ExternalInputs.Chairman

namespace Msverify.C1

open ExternalInputs.Chairman

variable {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
  {m n : ℕ} [NeZero n] {tail head : A → V} {s : V} {t : Fin n → V}
  {d : Fin n → ℝ} {x : A → ℝ}

/-- E10 applied to any flow satisfying equation (1) on the parallel chains. -/
theorem good_of_parallelChains (hm : 1 < m)
    (hi : Function.Injective t) (ht : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : EquationOne tail head s t d x) (G : Chains tail head s t m) :
    Good tail head s t d x := by
  obtain ⟨p, hp⟩ := G.round hm hi ht hd hx
  have le (j) : d j ≤ largest d := Finset.le_sup' d (Finset.mem_univ j)
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have bound : (1 - 1 / (2 * (m : ℝ) - 2)) * largest d ≤ largest d := by
    apply mul_le_of_le_one_left ((hd 0).le.trans (le 0))
    exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  refine ⟨p, fun a => ?_⟩
  have ha : |x a - routingLoad tail head d p a| ≤ largest d := by
    obtain ⟨i, j, rfl | rfl⟩ := G.covers a
    · exact (hp i j).1.trans bound
    · exact (hp i j).2.trans (le j)
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  constructor <;> linarith

end Msverify.C1

namespace Msverify.ExternalInputs.Chairman

open C1

/-- Concrete instances at every allowed size and demand vector. -/
theorem instances (m n : ℕ) (hm : 1 < m) (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) :
    ∃ (tail head : (Fin m × Fin n) ⊕ (Fin m × Fin n) → Option ((Fin m × Fin n) ⊕ Fin n))
      (s : Option ((Fin m × Fin n) ⊕ Fin n)) (t : Fin n → Option ((Fin m × Fin n) ⊕ Fin n))
      (x : (Fin m × Fin n) ⊕ (Fin m × Fin n) → ℝ),
      Acyclic tail head ∧ Function.Injective t ∧ (∀ j, t j ≠ s) ∧
      Nonempty (Chains tail head s t m) ∧ EquationOne tail head s t d x := by
  let site := fun (i : Fin m) (j : Fin n) => (some (.inl (i,j)) : Option ((Fin m × Fin n) ⊕ Fin n))
  let t := fun (j : Fin n) => (some (.inr j) : Option ((Fin m × Fin n) ⊕ Fin n))
  let tail := Sum.elim (fun a : Fin m × Fin n =>
    if h : a.2.val + 1 < n then site a.1 ⟨a.2.val + 1, h⟩ else none) (fun a : Fin m × Fin n => site a.1 a.2)
  let head := Sum.elim (fun a : Fin m × Fin n => site a.1 a.2) (fun a : Fin m × Fin n => t a.2)
  have hi : Function.Injective t := fun _ _ h => by simpa [t] using h
  have ht (j) : t j ≠ none := by simp [t]
  let G : Chains tail head none t m := {
    site := site
    rail := fun i j => .inl (i,j)
    exitArc := fun i j => .inr (i,j)
    distinct := by simp [site]
    offSource := by simp [site]
    offTerminals := by simp [site, t]
    railTail := by intros; rfl
    railHead := by intros; rfl
    exitTail := by intros; rfl
    exitHead := by intros; rfl
    covers := by
      rintro (⟨i,j⟩ | ⟨i,j⟩)
      · exact ⟨i, j, Or.inl rfl⟩
      · exact ⟨i, j, Or.inr rfl⟩
  }
  obtain ⟨p, _⟩ := G.route ht d (fun _ => ⟨0, by omega⟩)
  exact ⟨tail, head, none, t, routingLoad tail head d p,
    (ranked_iff_acyclic _ _).mp (G.ranked ht), hi, ht, ⟨G⟩,
    (equationOne_iff hi ht).mpr (routingLoad_is_fractional _ _ (fun j => (hd j).le) p)⟩

end Msverify.ExternalInputs.Chairman
