/- E06. Use a dyadic replacement chain starting at half the maximum. -/
import Msverify.EstablishedBounds.Aggregate

namespace Msverify.FactorTwo
open ExternalInputs

variable {n : ℕ} {d : Fin (n+1) → ℝ}

theorem scale (hd : ∀ i, 0 < d i) (hs : Antitone d) :
    ∃ e : Fin (n+1) → ℝ, PositiveDivisibilityChain e ∧ e 0 = d 0 / 2 ∧
      ∀ i, e i ≤ d i ∧ d i ≤ 2 * e i := by
  let D := d 0 / 2
  have hD : 0 < D := half_pos (hd 0)
  have hex (i) : ∃ k : ℕ, D ≤ (2:ℝ)^k * d i := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D / d i) (show (1:ℝ) < 2 by norm_num)
    exact ⟨k,((div_lt_iff₀ (hd i)).mp hk).le⟩
  let j := fun i => Nat.find (hex i)
  have hmin (i) : D ≤ (2:ℝ)^(j i) * d i := Nat.find_spec (hex i)
  have hj : Monotone j := by
    intro i k hik
    exact Nat.find_min' (hex i) ((hmin k).trans
      (mul_le_mul_of_nonneg_left (hs hik) (by positivity)))
  let e := fun i => D / (2:ℝ)^(j i)
  have hz : j 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hex 0) (by
    rw [pow_zero,one_mul]
    unfold D
    linarith [hd 0]))
  refine ⟨e,⟨fun i => div_pos hD (by positivity),?_⟩,by simp [e,hz,D],fun i => ⟨?_,?_⟩⟩
  · intro i k hik
    refine ⟨(2:ℤ)^(j k - j i),?_⟩
    have he : (2:ℝ)^(j k) = 2^(j k - j i)*2^(j i) := by
      rw [← pow_add,Nat.sub_add_cancel (hj hik)]
    unfold e
    rw [he]
    push_cast
    field_simp
  · exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hmin i)
  by_cases h : j i = 0
  · simp only [e,h,pow_zero,div_one,D]
    linarith [hs (Fin.zero_le i)]
  have ht : (2:ℝ)^(j i - 1) * d i < D :=
    lt_of_not_ge (Nat.find_min (hex i) (show j i - 1 < j i by omega))
  have he : (2:ℝ)^(j i) = 2^(j i - 1) * 2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold e
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),he]
  linarith

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {s : V} {tail head : A → V} {t : Fin (n+1) → V} {x : A → ℝ}

theorem sorted (hg : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : Antitone d)
    (hx : FractionalMultiflow tail head s t d x) :
    ∃ r : Routing tail head s t, ∀ a,
      (x a - d 0) / 2 < routingLoad tail head d r a ∧
      routingLoad tail head d r a < 2*x a + d 0 := by
  obtain ⟨e,hc,h0,he⟩ := scale hd hs
  obtain ⟨g,hg',hsum⟩ := hx.exists_pathDecomposition tail head hg ht fun i => (hd i).le
  let w := fun i => e i / d i
  let g' := fun i a => w i * g i a
  let x' := fun a => ∑ i, g' i a
  have hw (i) : 0 < w i := div_pos (hc.1 i) (hd i)
  have dec (i) : PathDecomposition tail head s (t i) (e i) (g' i) := by
    obtain ⟨p,hp,h1,h2⟩ := hg' i
    refine ⟨fun r => w i * p r,fun r => mul_nonneg (hw i).le (hp r),?_,?_⟩
    · rw [← Finset.mul_sum,h1]
      exact div_mul_cancel₀ _ (hd i).ne'
    intro a
    unfold g'
    rw [h2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
  have hx' : FractionalMultiflow tail head s t e x' :=
    fractionalMultiflow_of_pathDecomposition tail head dec fun _ => rfl
  obtain ⟨p,_,herr⟩ := morellSkutella4_strict tail head hg ht hc hx'
  obtain ⟨r,_,hr⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => p.nonneg i)).mp
    (show 0 < ∑ i, p.weight i by rw [p.sum_weight]; norm_num)
  refine ⟨r,fun a => ?_⟩
  have hn (i) : 0 ≤ g i a := (hg' i).flow_nonneg tail head a
  have hp (i) : (0:ℝ) ≤ (r i).flow a := by exact_mod_cast (r i).flow_nonneg a
  have hxl : x a ≤ 2*x' a := by
    rw [← hsum]
    unfold x'
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hw' : 1 ≤ 2*w i := by
      rw [show 2*w i = 2*e i / d i from (mul_div_assoc _ _ _).symm]
      exact (one_le_div (hd i)).mpr (he i).2
    unfold g'
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hn i) hw'
  have hxu : x' a ≤ x a := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (hn i) ((div_le_one (hd i)).mpr (he i).1)
  have hyl : routingLoad tail head e r a ≤ routingLoad tail head d r a :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i).1 (hp i)
  have hyu : routingLoad tail head d r a ≤ 2 * routingLoad tail head e r a := by
    unfold routingLoad
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he i).2 (hp i)
  obtain ⟨hl,hu⟩ := abs_lt.mp (herr r hr a)
  constructor <;> linarith

theorem strict (hg : C1.Acyclic tail head) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne tail head s t d x) :
    ∃ r : Routing tail head s t, ∀ a,
      (x a - C1.largest d) / 2 < routingLoad tail head d r a ∧
      routingLoad tail head d r a < 2*x a + C1.largest d := by
  have hf := (C1.equationOne_iff hi ht).mp hx
  obtain ⟨σ, hs⟩ := C1.exists_sort d
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1, fun v => ?_⟩
    rw [C1.permute_balance, hf.2]
  obtain ⟨r, hr⟩ := sorted ((C1.ranked_iff_acyclic tail head).mpr hg) (fun i => ht (σ i))
    (fun i => hd (σ i)) hs flow
  obtain ⟨p,hp⟩ := C1.unpermute (d := d) σ r
  refine ⟨p,fun a => ?_⟩
  rw [hp,C1.sorted_maximum hs]
  exact hr a

theorem e06 (hg : C1.Acyclic tail head) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne tail head s t d x) :
    ∃ r : Routing tail head s t, FactorTwoError x (routingLoad tail head d r) (C1.largest d) := by
  obtain ⟨r,hr⟩ := strict hg hi ht hd hx
  have hD : 0 < C1.largest d := (hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0))
  exact ⟨r,fun a => ⟨by linarith [(hr a).1],(hr a).2.le⟩⟩


end Msverify.FactorTwo
