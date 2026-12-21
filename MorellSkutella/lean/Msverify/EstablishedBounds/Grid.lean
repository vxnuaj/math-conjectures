/- A uniform rational witness for failure at fixed integer demands.
The denominator depends on the size of the graph only. -/
import Msverify.ExternalInputs.Chain
import Msverify.Question
import Msverify.Foundations.RealDecomposition

namespace Msverify.C1.Grid

open Finset

theorem bracket {T : Type*} [Fintype T] (w : FiniteProbability T) (f : T → ℝ)
    (z : ℝ) (h : w.expectation f = z) :
    (∃ i, f i ≤ z) ∧ (∃ i, z ≤ f i) := by
  have ex : ∃ i, 0 < w.weight i := by
    by_contra! h
    have := sum_nonpos (s := univ) fun i _ => h i
    linarith [w.sum_weight]
  obtain ⟨i,hi⟩ := ex
  constructor
  · by_contra! no
    have lt : w.expectation (fun _ => z) < w.expectation f :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (no j).le (w.nonneg j))
        ⟨i,mem_univ i,mul_lt_mul_of_pos_left (no i) hi⟩
    rw [w.expectation_const,h] at lt
    exact (lt_irrefl _) lt
  · by_contra! no
    have lt : w.expectation f < w.expectation (fun _ => z) :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (no j).le (w.nonneg j))
        ⟨i,mem_univ i,mul_lt_mul_of_pos_left (no i) hi⟩
    rw [w.expectation_const,h] at lt
    exact (lt_irrefl _) lt

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {x : A → ℝ} {b : V → ℤ}

abbrev Box (u v : A → V) (x : A → ℝ) (b : V → ℤ) :=
  IntegralBoxFlow u v (fun a => ⌊x a⌋) (fun a => ⌈x a⌉) b

theorem sample (hn : ∀ a, 0 ≤ x a) (hd : ∀ t, div u v x t = (b t : ℝ))
    (hs : ∑ t, b t = 0) :
    ∃ g : Option A → Box u v x b, ∀ a,
      (∃ i, ((g i).value a : ℝ) ≤ x a) ∧ (∃ i, x a ≤ ((g i).value a : ℝ)) := by
  classical
  obtain ⟨w,hw⟩ := floorCeilFlow_convex_decomposition u v hn hd hs
  have h i := bracket w (fun g => (g.value i : ℝ)) (x i) (hw i)
  choose l hl using fun a => (h a).1
  choose r hr using fun a => (h a).2
  obtain ⟨a,_⟩ := (bracket w (fun _ => 0) 0 (w.expectation_const _)).1
  let g : Option A → Box u v x b
    | none => a
    | some e => if (a.value e : ℝ) ≤ x e then r e else l e
  refine ⟨g,fun e => ?_⟩
  by_cases ha : (a.value e : ℝ) ≤ x e
  · exact ⟨⟨none,ha⟩,⟨some e,by simpa [g,ha] using hr e⟩⟩
  · exact ⟨⟨some e,by simpa [g,ha] using hl e⟩,⟨none,(not_le.mp ha).le⟩⟩

def size (A : Type*) [Fintype A] : ℤ := Fintype.card A + 1

theorem size_pos (A : Type*) [Fintype A] : 0 < size A := by unfold size; omega

noncomputable def mean (y : A → ℤ) (a : A) : ℝ := y a / (size A : ℝ)

theorem separate (hn : ∀ a, 0 ≤ x a) (hd : ∀ t, div u v x t = (b t : ℝ))
    (hs : ∑ t, b t = 0) :
    ∃ y : A → ℤ, (∀ a, 0 ≤ mean y a) ∧ (∀ t, div u v (mean y) t = (b t : ℝ)) ∧
      ∀ a (m : ℤ), ((m : ℝ) < x a → (m : ℝ) + 1/(size A : ℝ) ≤ mean y a) ∧
        (x a < (m : ℝ) → mean y a + 1/(size A : ℝ) ≤ (m : ℝ)) := by
  obtain ⟨g,hg⟩ := sample hn hd hs
  let y : A → ℤ := fun a => ∑ i, (g i).value a
  have pos : 0 < (size A : ℝ) := by exact_mod_cast size_pos A
  have const (m : ℤ) : ∑ _i : Option A, m = m * size A := by
    simp [size,mul_comm]
  refine ⟨y,fun a => ?_,fun t => ?_,fun a m => ⟨fun hm => ?_,fun hm => ?_⟩⟩
  · have hy : 0 ≤ y a := sum_nonneg fun i _ =>
      (Int.floor_nonneg.mpr (hn a)).trans ((g i).lower_le a)
    exact div_nonneg (by exact_mod_cast hy) pos.le
  · have h : div u v y t = b t * size A := by
      rw [← const,← sum_congr (s₁ := univ) rfl (fun i _ => (g i).div_value t)]
      unfold y div
      rw [sum_sub_distrib, sum_comm (s := univ.filter (fun a => u a = t)),
        sum_comm (s := univ.filter (fun a => v a = t))]
    have e : mean y = fun a => (size A : ℝ)⁻¹ * (y a : ℝ) := by
      funext a
      simp [mean,div_eq_mul_inv,mul_comm]
    rw [e,div_const_mul,div_intCast,h,Int.cast_mul]
    field_simp
  · obtain ⟨i,hi⟩ := (hg a).2
    have h : m * size A < y a := by
      rw [← const]
      apply sum_lt_sum
      · exact fun j _ => (Int.le_floor.mpr hm.le).trans ((g j).lower_le a)
      · exact ⟨i,mem_univ _,by exact_mod_cast hm.trans_le hi⟩
    have h' : (m:ℝ) * size A + 1 ≤ (y a : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    rw [mean,le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
    exact h'
  · obtain ⟨i,hi⟩ := (hg a).1
    have h : y a < m * size A := by
      rw [← const]
      apply sum_lt_sum
      · exact fun j _ => ((g j).le_upper a).trans (Int.ceil_le.mpr hm.le)
      · exact ⟨i,mem_univ _,by exact_mod_cast hi.trans_lt hm⟩
    have h' : (y a : ℝ) + 1 ≤ (m:ℝ) * size A := by exact_mod_cast Int.add_one_le_of_lt h
    rwa [mean,← add_div,div_le_iff₀ pos]

variable {s : V} {k : ℕ} [NeZero k] {t : Fin k → V} (d : Fin k → ℤ)

noncomputable def demand (d : Fin k → ℤ) : Fin k → ℝ := fun i => d i

def Wide (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℤ) (y : A → ℤ) :=
  ∀ p : Routing u v s t, ∃ a,
    largest (demand d) + 1/(size A : ℝ) ≤ |routingLoad u v (demand d) p a - mean y a|

theorem witness (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hx : EquationOne u v s t (demand d) x) (hf : Fails u v s t (demand d) x) :
    ∃ y : A → ℤ, EquationOne u v s t (demand d) (mean y) ∧ Wide u v s t d y := by
  have bal (w : V) :
      multiflowBalance s t (demand d) w = (intMultiflowBalance s t d w : ℝ) := by
    simp [multiflowBalance,intMultiflowBalance,realEndpointBalance,endpointBalance,demand]
  have hx' := (equationOne_iff hi ht).mp hx
  have hdiv (w) := (hx'.2 w).trans (bal w)
  obtain ⟨y,hn,hd,he⟩ := separate hx'.1 hdiv (intMultiflowBalance_sum s t d)
  refine ⟨y,(equationOne_iff hi ht).mpr ⟨hn,fun w => (hd w).trans (bal w).symm⟩,?_⟩
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (demand d)
  have hD : largest (demand d) = (d j : ℝ) := hj
  intro p
  obtain ⟨a,ha⟩ := hf p
  have heq : routingLoad u v (demand d) p a = (intRoutingLoad u v d p a : ℝ) :=
    (cast_intRoutingLoad u v d p a).symm
  rw [hD,heq] at ha
  refine ⟨a,?_⟩
  rw [hD,heq]
  rcases ha with h|h
  · have z := (he a (intRoutingLoad u v d p a + d j)).1
    push_cast at z
    exact le_trans (by linarith [z (by linarith)]) (neg_le_abs _)
  · have z := (he a (intRoutingLoad u v d p a - d j)).2
    push_cast at z
    exact le_trans (by linarith [z (by linarith)]) (le_abs_self _)

theorem grid_iff (ha : Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hp : ∀ i, 0 < d i) :
    (∃ x, EquationOne u v s t (demand d) x ∧ Fails u v s t (demand d) x) ↔
    ∃ y : A → ℤ, (∀ a, y a ∈ Icc 0 (size A * (∑ i, d i))) ∧
      EquationOne u v s t (demand d) (mean y) ∧ Wide u v s t d y := by
  have pos : 0 < (size A : ℝ) := by exact_mod_cast size_pos A
  constructor
  · rintro ⟨x,hx,hf⟩
    obtain ⟨y,hy,hw⟩ := witness d hi ht hx hf
    refine ⟨y,fun a => mem_Icc.mpr ⟨?_,?_⟩,hy,hw⟩
    · have H := (le_div_iff₀ pos).mp (hy.1 a)
      rw [zero_mul] at H
      exact_mod_cast H
    have hpos (i) : 0 ≤ demand d i := by unfold demand; exact_mod_cast (hp i).le
    obtain ⟨g,hg,eq⟩ := FractionalMultiflow.exists_pathDecomposition u v
      ((equationOne_iff hi ht).mp hy) ((ranked_iff_acyclic _ _).mpr ha) ht hpos
    have bound : mean y a ≤ ∑ i, demand d i := by
      rw [← eq]
      exact sum_le_sum fun i _ => (hg i).flow_le_value _ _ _
    have := (div_le_iff₀ pos).mp bound
    rw [mul_comm] at this
    unfold demand at this
    exact_mod_cast this
  · rintro ⟨y,_,hy,hw⟩
    refine ⟨mean y,hy,fun p => ?_⟩
    obtain ⟨a,ha⟩ := hw p
    have h := lt_of_lt_of_le (lt_add_of_pos_right _ (one_div_pos.mpr pos)) ha
    refine ⟨a,?_⟩
    by_contra! h'
    exact (not_le_of_gt h) (abs_le.mpr ⟨by linarith [h'.1],by linarith [h'.2]⟩)


end Msverify.C1.Grid
