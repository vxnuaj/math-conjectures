import Covering.Dense
import Covering.Protection
import Covering.Rows
import Covering.Host

/-! Finite covers of mixed products, with parameters for the interpolated
capped estimate. All hosts and all sets of labels used in sampling are finite. -/
open Finset Real

namespace Covers.Product
noncomputable section
open Classical
variable {V C W I : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

lemma cheap (B K : ℕ) (T : Finset (Multiset V)) (hK : K ≤ Fintype.card C)
    (hT : ∀ a ∈ T, a.Nodup ∧ B * a.card ^ 2 ≤ K)
    (hm : 0 < Fintype.card C) :
    ∃ g : V → C, Fintype.card C * (∑ a ∈ T, weight B (a.map g)) ≤
      (Fintype.card C + K)*T.card := by
  haveI := Fintype.card_pos_iff.mp hm
  have le (a) (ha : a ∈ T) :
      Fintype.card C * mass B a C ≤ (Fintype.card C + K)*Fintype.card (V → C) := by
    exact (pairWeight B a (hT a ha).1 ((hT a ha).2.trans hK) hm).1.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hT a ha).2 _))
  have u := sum_le_sum le
  rw [← mul_sum, sum_const, smul_eq_mul, mul_comm T.card, mul_right_comm] at u
  unfold mass at u
  rw [sum_comm] at u
  by_contra! h
  have v := sum_lt_sum_of_nonempty univ_nonempty fun g _ => h g
  rw [sum_const, smul_eq_mul, card_univ, mul_comm (Fintype.card (V → C)), ← mul_sum] at v
  exact v.not_ge u

def multi (A : ∀ i, E i → Finset W) (t : ℕ) (T S : Finset (Multiset V)) : Prop :=
  ∀ g : I × W → V, (∀ i, lab A g i ∈ T) →
    t ≤ (univ.filter fun i => lab A g i ∈ S).card

/-- A quantitative form of the mixed product multicover. The term z is
the reciprocal cap, and η bounds the probability that any row fails. -/
theorem finite_ext (A : ∀ i, E i → Finset W)
    {b t m K : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    {z p L e η c : ℝ} (ht : feasible A b t z p L) (hz : 0 ≤ z) (hp : 0 ≤ p) (hl : floorScore A z L)
    (he : 0 ≤ e) (he' : e ≤ 1) (hη : η < 1) (hc : 0 ≤ c)
    (budget : (1+e)*(z*t) ≤ p * L)
    (hm : 0 < m) (hK : K ≤ m)
    (hfail : (m:ℝ)^(Fintype.card I * Fintype.card W) * exp (-(e^2*(z*t)/8)) ≤ η)
    (cost : p * (m + (K:ℝ)) ≤ (m:ℝ)*((1-η)*c))
    (T : Finset (Multiset V))
    (hT : ∀ a ∈ T, a.Nodup ∧ base b * a.card ^ 2 ≤ K) :
    ∃ S ⊆ T, multi A t T S ∧ (S.card : ℝ) ≤ c*T.card := by
  obtain ⟨g,hg⟩ := cheap (C := Fin m) (base b) K T
    (by simpa using hK) hT (by simpa using hm)
  rw [Fintype.card_fin] at hg
  let Y := I × W → Fin m
  let U := insert (0 : Multiset (Fin m))
    (T.image (Multiset.map g) ∪ univ.biUnion fun f : Y => univ.image (lab A f))
  let enc : Multiset (Fin m) → U := fun x =>
    if h : x ∈ U then ⟨x,h⟩ else ⟨0,mem_insert_self _ _⟩
  let host := fun a : Multiset V => enc (a.map g)
  let F := fun (f : Y) i => enc (lab A f i)
  let prob := fun x : U => chance b p x.val
  have rh (a) (ha : a ∈ T) : (host a).val = a.map g := by
    have h : a.map g ∈ U := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ ha))
    simp [host,enc,h]
  have rf (f : Y) (i) : (F f i).val = lab A f i := by
    have h : lab A f i ∈ U := mem_insert_of_mem (mem_union_right _
      (mem_biUnion.mpr ⟨f,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩))
    simp [F,enc,h]
  have bud (f : Y) :
      t ≤ (univ.filter fun i => prob (F f i) = 1).card ∨
        (1+e)*(z*t) ≤ ∑ x ∈ univ.image (F f), Sample.adjusted z prob (F f) x * prob x := by
    exact (protect_adjust A f hb bound ht hz hp hl (F f) Subtype.val (rf f)).imp_right
      (fun h => budget.trans h)
  let fee := fun s : U → Bool => ((T.filter fun a => s (host a)).card : ℝ)
  have paid : ∑ s, Sample.mass prob s * fee s ≤ (1-η)*(c*T.card) := by
    unfold fee
    rw [Sample.filter_mean]
    have le (a) (ha : a ∈ T) : prob (host a) ≤ p * (weight (base b) (a.map g) : ℝ) := by
      unfold prob chance
      rw [rh a ha]
      exact min_le_left _ _
    apply (sum_le_sum le).trans
    rw [← mul_sum]
    have co : (m:ℝ)*(∑ a ∈ T, (weight (base b) (a.map g) : ℝ)) ≤
        (m + (K:ℝ))*T.card := by exact_mod_cast hg
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hm)
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left co hp).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  have fail : (Fintype.card Y : ℝ)*exp (-(e^2*(z*t)/8)) ≤ η := by
    simpa [Y,Fintype.card_fun,Fintype.card_prod] using hfail
  obtain ⟨s,hs,hs'⟩ := Sample.cover prob (fun x => chance_mem b hp x.val) F
    hz he he' bud fee (by intro s; unfold fee; positivity)
    hη (mul_nonneg hc (Nat.cast_nonneg _)) fail paid
  refine ⟨_,filter_subset _ _,?_,hs'⟩
  intro u hu
  apply (hs (g ∘ u)).trans
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hu i,?_⟩⟩
  have eq : host (lab A u i) = F (g ∘ u) i := by
    apply Subtype.ext
    rw [rh _ (hu i),rf]
    change Multiset.mapAddMonoidHom g _ = _
    unfold lab
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    exact Multiset.map_map _ _ _
  rw [eq]
  exact (mem_filter.mp hi).2

/-- A quantitative form of the mixed product multicover. The term z is
the reciprocal cap, and η bounds the probability that any row fails. -/
theorem finite (A : ∀ i, E i → Finset W)
    {b t m K : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (ht : (2*b^2)*t ≤ Fintype.card (∀ i, E i))
    {z p L e η c : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hl : floorScore A z L)
    (he : 0 ≤ e) (he' : e ≤ 1) (hη : η < 1) (hc : 0 ≤ c)
    (budget : (1+e)*(z*t) ≤ p * L)
    (hm : 0 < m) (hK : K ≤ m)
    (hfail : (m:ℝ)^(Fintype.card I * Fintype.card W) * exp (-(e^2*(z*t)/8)) ≤ η)
    (cost : p * (m + (K:ℝ)) ≤ (m:ℝ)*((1-η)*c))
    (T : Finset (Multiset V))
    (hT : ∀ a ∈ T, a.Nodup ∧ base b * a.card ^ 2 ≤ K) :
    ∃ S ⊆ T, multi A t T S ∧ (S.card : ℝ) ≤ c*T.card :=
  finite_ext A hb bound (Or.inl ht) hz hp hl he he' hη hc budget hm hK hfail cost T hT
