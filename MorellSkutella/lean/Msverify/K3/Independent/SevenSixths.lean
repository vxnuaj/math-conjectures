import Msverify.K3.Independent.EightSolution
import Msverify.EstablishedBounds.PriceBounds

namespace Msverify.K3.SevenSixths

open C1 PriceBounds Omit

noncomputable def loss (u v : ℝ) : ℝ :=
  min (surcharge u v) |v - 2*u/3|

theorem loss_le {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    loss u v ≤ u/6 := by
  unfold loss
  have approx (j : ℕ) (hj : 1 ≤ j) :
      min (surcharge u v) |v - 2*u/3| ≤ |v - u / j| :=
    (min_le_left _ _).trans (surcharge_le hv hvu hj)
  rcases le_total v (u/3) with h|h
  · have h6 := approx 6 (by decide)
    norm_num only [Nat.cast_ofNat] at h6
    exact h6.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  rcases le_total v (u/2) with g|g
  · have h2 := approx 2 (by decide)
    norm_num only [Nat.cast_ofNat] at h2
    exact h2.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  rcases le_total v (5*u/6) with k|k
  · exact (min_le_right _ _).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h1 := approx 1 (by decide)
  norm_num only [Nat.cast_one, div_one] at h1
  exact h1.trans (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem tie : loss 6 5 = 1 := by
  norm_num [loss,surcharge]

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

noncomputable def anchor (K : K3Instance tail head) : K3Instance tail head where
  source := K.source
  terminal := K.terminal
  demand := fun i => if i = 2 then 2*K.d2/3 else K.demand i
  dag := K.dag
  terminal_ne_source := K.terminal_ne_source
  demand_pos := by
    intro i
    split
    · linarith [K.d2_pos]
    · exact K.demand_pos i
  demand_order₁₂ := K.demand_order₁₂
  demand_order₂₃ := by
    change 2*K.d2/3 ≤ K.d2
    linarith [K.d2_pos]

noncomputable def change (X : K3FractionalFlow tail head I) :
    K3FractionalFlow tail head (anchor I) where
  commodity i a := (anchor I).demand i * X.normalized i a
  nonneg i a := mul_nonneg ((anchor I).demand_pos i).le (X.normalized_nonneg i a)
  divergence i v := by
    rw [div_const_mul,X.div_normalized,realEndpointBalance_mul,mul_one]
    rfl

theorem anchor_bound (X : K3FractionalFlow tail head I) :
    ∃ r : Routing tail head I.source I.terminal,
      (∀ a, |routingLoad tail head I.demand r a - X.aggregate a| < I.d1 + |I.d3-2*I.d2/3|) ∧
      ∀ a, X.aggregate a = 0 → ∀ i, (r i).flow a = 0 := by
  have ratio : 2*(anchor I).d2 = 3*(anchor I).d3 := by
    change 2*I.d2 = 3*(2*I.d2/3)
    ring
  obtain ⟨r,hs,he⟩ := Eight.strict (change X) ratio
  refine ⟨r,fun a => ?_,fun a hx i => ?_⟩
  · let z : ℝ := (r 2).flow a
    have hu : |z - X.normalized 2 a| ≤ 1 := by
      obtain ⟨hl,hh⟩ := X.windows.normalized_bounds 2 a
      rcases (r 2).flow_eq_zero_or_one a with h|h <;>
        simp only [z,h,Int.cast_zero,Int.cast_one] <;> rw [abs_le] <;> constructor <;> linarith
    have ht : |(I.d3-2*I.d2/3)*(z-X.normalized 2 a)| ≤ |I.d3-2*I.d2/3| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hu
    have eq : routingLoad tail head I.demand r a - X.aggregate a =
        (routingLoad tail head (anchor I).demand r a - (change X).aggregate a) +
        (I.d3-2*I.d2/3)*(z-X.normalized 2 a) := by
      simp only [routingLoad, K3FractionalFlow.aggregate, Fin.sum_univ_three,
        X.commodity_eq_demand_mul_normalized]
      change I.d1 * ((r 0).flow a : ℝ) + I.d2 * ((r 1).flow a : ℝ) + I.d3*z -
        (I.d1*X.normalized 0 a + I.d2*X.normalized 1 a + I.d3*X.normalized 2 a) =
        (I.d1 * ((r 0).flow a : ℝ) + I.d2 * ((r 1).flow a : ℝ) + (2*I.d2/3)*z -
        (I.d1*X.normalized 0 a + I.d2*X.normalized 1 a + (2*I.d2/3)*X.normalized 2 a)) + _
      ring
    erw [eq]
    exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (he a) ht)
  rcases (r i).flow_eq_zero_or_one a with h|h
  · exact h
  have pos := hs i a h
  exfalso
  apply pos.not_ge
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro j _
  have hz : X.commodity j a = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun k => X.commodity k a)
      (fun k _ => X.nonneg k a) (Finset.mem_univ j)).trans hx.le) (X.nonneg j a)
  change (anchor I).demand j * (X.commodity j a / I.demand j) = 0
  rw [hz,zero_div,mul_zero]


/-- Take the better of the divisible-tail approximation and the new
eight-position approximation. Values need not be supplied in sorted order. -/
theorem by_ratio (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (hac : Acyclic tail head) (ht : Function.Injective t)
    (hne : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    ∃ p : Routing tail head s t, (∀ a, |routingLoad tail head d p a - x a| <
      largest d + loss (d (σ 1)) (d (σ 2))) ∧ ∀ a, x a = 0 → ∀ i, (p i).flow a = 0 := by
  have hf := (equationOne_iff ht hne).mp hx
  have dag := (ranked_iff_acyclic tail head).mpr hac
  unfold loss
  rcases le_total (surcharge (d (σ 1)) (d (σ 2))) |d (σ 2)-2*d (σ 1)/3| with h|h
  · rw [min_eq_left h]
    obtain ⟨p,hp,_,hsup⟩ := DemandChange.supported
      (permuted_three hd σ hs) hd dag hne hf (fun _ => 0)
    exact ⟨p,hp,hsup⟩
  rw [min_eq_right h,sorted_maximum hs]
  let K : K3Instance tail head :=
    ⟨s,t ∘ σ,d ∘ σ,dag,fun i => hne (σ i),fun i => hd (σ i),
      hs (by decide),hs (by decide)⟩
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun w => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate tail head x).mp flow
  obtain ⟨r,he,hr⟩ := anchor_bound Y
  obtain ⟨p,hp⟩ := unpermute (d := d) σ r
  refine ⟨p,fun a => ?_,fun a ha i => ?_⟩
  · rw [hp,← hY]
    exact he a
  have zero : routingLoad tail head d p a = 0 := by
    rw [hp]
    have hy : Y.aggregate a = 0 := by rw [hY,ha]
    apply Finset.sum_eq_zero
    intro j _
    rw [hr a hy j,Int.cast_zero,mul_zero]
  rcases (p i).flow_eq_zero_or_one a with hi|hi
  · exact hi
  have hpos : 0 < routingLoad tail head d p a := by
    unfold routingLoad
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hd j).le (by exact_mod_cast (p j).flow_nonneg a))
      ⟨i,Finset.mem_univ i,by simpa [hi] using hd i⟩
  exact (hpos.ne' zero).elim

theorem universal (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (hac : Acyclic tail head) (ht : Function.Injective t)
    (hne : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x) :
    ∃ p : Routing tail head s t, (∀ a, |routingLoad tail head d p a - x a| <
      7 * largest d / 6) ∧ ∀ a, x a = 0 → ∀ i, (p i).flow a = 0 := by
  obtain ⟨σ,hs⟩ := exists_sort d
  obtain ⟨p,hp,hsup⟩ := by_ratio tail head s t d x hac ht hne hd hx σ hs
  have hvu : d (σ 2) ≤ d (σ 1) := hs (by decide : (1 : Fin 3) ≤ 2)
  have huD : d (σ 1) ≤ largest d := Finset.le_sup' _ (Finset.mem_univ _)
  refine ⟨p,fun a => (hp a).trans_le ?_,hsup⟩
  linarith [loss_le (hd (σ 2)) hvu]

/-- The original two-sided requirement, including ties in demand order. -/
theorem exact (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (hac : Acyclic tail head) (ht : Function.Injective t)
    (hne : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) (ratio : 2*d (σ 1) = 3*d (σ 2)) :
    Good tail head s t d x := by
  obtain ⟨p,hp,_⟩ := by_ratio tail head s t d x hac ht hne hd hx σ hs
  have hl : loss (d (σ 1)) (d (σ 2)) ≤ 0 := by
    unfold loss
    refine (min_le_right _ _).trans ?_
    rw [show d (σ 2) - 2*d (σ 1)/3 = 0 by linarith,abs_zero]
  refine ⟨p,fun a => ?_⟩
  have he := abs_lt.mp (hp a)
  constructor <;> linarith

end Msverify.K3.SevenSixths
