import Covering.Score
import Covering.Sampling

/-! Complete-host densities for arbitrary demands. We count distinct
original edges under every embedding. The finite ratio is set to zero for
hosts smaller than the rank. -/
open Finset Filter Topology
namespace Covers.Lower
noncomputable section
open Classical

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

lemma complete_card (r : ℕ) :
    (complete V r).card = (Fintype.card V).choose r := by
  unfold complete
  rw [card_image_of_injective _ val_injective,card_powersetCard,card_univ]

lemma in_complete {e : Multiset V} {r : ℕ} :
    e ∈ complete V r ↔ e.Nodup ∧ e.card = r := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨s.nodup,(mem_powersetCard.mp hs).2⟩
  · rintro ⟨hd,hc⟩
    exact mem_image.mpr ⟨⟨e,hd⟩,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,rfl⟩

omit [DecidableEq W] in
lemma prob_inj (e : Multiset W) (S : Finset (Multiset V)) {r : ℕ}
    (sub : S ⊆ complete V r) :
    (Fintype.card V).choose r * count (fun g : W ↪ V => e.map g ∈ S) ≤
    S.card * Fintype.card (W ↪ V) := by
  let T := complete V r
  let c := fun a : Multiset V => count (fun g : W ↪ V => e.map g = a)
  have same : ∀ a ∈ T, ∀ b ∈ T, c a = c b := by
    intro a ha b hb
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨σ,hσ⟩ := permute s t ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp ht).2.symm)
    unfold c
    rw [count_eq,count_eq,card_filter,card_filter]
    refine Fintype.sum_equiv ((Equiv.refl W).embeddingCongr σ) _ _ ?_
    intro g
    change (if e.map g = s.val then 1 else (0:ℕ)) =
      (if e.map (σ ∘ g) = t.val then 1 else 0)
    simp only [← Multiset.map_map, ← hσ, (Multiset.map_injective σ.injective).eq_iff]
  have split (P : Finset (Multiset V)) :
      count (fun g : W ↪ V => e.map g ∈ P) = ∑ a ∈ P, c a := by
    unfold c
    simp_rw [count_eq,card_filter]
    rw [sum_comm (s := P)]
    exact sum_congr rfl fun g _ => (sum_ite_eq P (e.map g) (fun _ => (1:ℕ))).symm
  have size : (Fintype.card V).choose r = T.card := by
    unfold T complete
    rw [card_image_of_injective _ val_injective,card_powersetCard,card_univ]
  have sm : ∀ u v : ℕ, u • v = u*v := by intros; rfl
  rw [size,split,mul_sum,← sm S.card,← sum_const]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_const_nat (s := T) (f := c) (fun b hb => same b hb a (sub ha)),← split]
  rw [count_eq]
  exact (card_filter_le _ _).trans_eq card_univ

section FiniteRatios
omit [Fintype W] [DecidableEq W]
def choices (A : Finset (Finset W)) (r t n : ℕ) :=
  let T := complete (Fin n) r
  insert T (T.powerset.filter (covers A t))

variable (A : Finset (Finset W)) (r t : ℕ)
def opt (n : ℕ) := Classical.choose (exists_min_image (choices A r t n)
  Finset.card (insert_nonempty _ _))

def ratio (n : ℕ) : ℝ := ((opt A r t n).card : ℝ) / n.choose r

def density : ℝ := ⨆ n, ratio A r t n

lemma opt_mem (n : ℕ) : opt A r t n ∈ choices A r t n :=
  (Classical.choose_spec (exists_min_image (choices A r t n)
    Finset.card (insert_nonempty _ _))).1

lemma opt_sub (n : ℕ) : opt A r t n ⊆ complete (Fin n) r := by
  rcases mem_insert.mp (opt_mem A r t n) with h|h
  · exact h.subset
  exact mem_powerset.mp (mem_filter.mp h).1

lemma min_opt {n : ℕ} (S : Finset (Multiset (Fin n))) (sub : S ⊆ complete (Fin n) r)
    (hit : covers A t S) : (opt A r t n).card ≤ S.card :=
  (Classical.choose_spec (exists_min_image (choices A r t n) Finset.card
    (insert_nonempty _ _))).2 S (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_powerset.mpr sub,hit⟩))

lemma opt_hit (hr : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card) (n : ℕ) :
    covers A t (opt A r t n) := by
  rcases mem_insert.mp (opt_mem A r t n) with h|h
  · rw [h]
    intro g
    apply ht.trans
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨ha, in_complete.mpr ⟨Multiset.Nodup.map g.injective a.nodup,
      by rw [Multiset.card_map]; exact hr a ha⟩⟩
  exact (mem_filter.mp h).2

lemma ratio_one (n : ℕ) : ratio A r t n ≤ 1 := by
  by_cases h : n.choose r = 0
  · simp [ratio,h]
  rw [ratio,div_le_iff₀ (by positivity : 0 < (n.choose r:ℝ)),one_mul]
  have u := card_le_card (opt_sub A r t n)
  rw [complete_card,Fintype.card_fin] at u
  exact_mod_cast u

lemma ratio_zero (n) : 0 ≤ ratio A r t n := by unfold ratio; positivity

lemma density_one : density A r t ≤ 1 := ciSup_le (ratio_one A r t)

lemma ratio_bdd : BddAbove (Set.range (ratio A r t)) :=
  ⟨1,by rintro a ⟨n,rfl⟩; exact ratio_one A r t n⟩

lemma ratio_le (n) : ratio A r t n ≤ density A r t :=
  le_ciSup (ratio_bdd A r t) n

lemma density_nonneg : 0 ≤ density A r t := (ratio_zero A r t 0).trans (ratio_le A r t 0)

lemma ratio_mono (hr : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card) :
    Monotone (ratio A r t) := by
  intro n m hnm
  by_cases hn : r ≤ n
  swap
  · simpa only [ratio,Nat.choose_eq_zero_of_lt (lt_of_not_ge hn),Nat.cast_zero,div_zero]
      using (ratio_zero A r t m)
  let E := Fin n ↪ Fin m
  let S := opt A r t m
  let T := complete (Fin n) r
  let P (g : E) := T.filter fun a => a.map g ∈ S
  have h (g : E) : (opt A r t n).card ≤ (P g).card := by
    apply min_opt _ _ _ _ (filter_subset _ _)
    intro f
    apply (opt_hit A r t hr ht m (f.trans g)).trans
    apply card_le_card
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,mem_filter.mpr ⟨in_complete.mpr
      ⟨Multiset.Nodup.map f.injective a.nodup,by rw [Multiset.card_map]; exact hr a ha⟩,?_⟩⟩
    rw [Multiset.map_map]
    exact he
  have p : ∑ g : E, (P g).card = ∑ a ∈ T, count (fun g : E => a.map g ∈ S) := by
    unfold P
    simp_rw [count_eq,card_filter]
    rw [sum_comm]
  have u := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_const,smul_eq_mul,card_univ,p] at u
  have v := sum_le_sum (s := T) fun a _ =>
    prob_inj (W := Fin n) a S (opt_sub A r t m)
  rw [← mul_sum, Fintype.card_fin, sum_const, smul_eq_mul] at v
  have lt := (Nat.mul_le_mul_left (m.choose r) u).trans v
  have sz : T.card = n.choose r := by simp [T,complete_card]
  rw [sz] at lt
  haveI : Nonempty E := ⟨Fin.castLEEmb hnm⟩
  have hpos := Nat.choose_pos hn
  have hpos' := Nat.choose_pos (hn.trans hnm)
  rw [ratio,ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  suffices (opt A r t n).card*m.choose r ≤ S.card*n.choose r by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := E))
  exact le_trans (le_of_eq (by ac_rfl)) (lt.trans (le_of_eq (by ac_rfl)))

theorem density_limit (hr : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card) :
    Tendsto (ratio A r t) atTop (𝓝 (density A r t)) :=
  tendsto_atTop_ciSup (ratio_mono A r t hr ht) (ratio_bdd A r t)

end FiniteRatios
variable (A : Finset (Finset W)) (r t : ℕ)
/-- Arbitrarily large hosts convert the finite capped estimate to a clean
inequality with no loss. -/
theorem density_capped (hr : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card)
    (f : W → W) (proper : ∀ a ∈ A, (a.val.map f).Nodup) :
    (t : ℝ) ≤ numerator A f t * density A r t := by
  by_contra! lt
  have pos : 0 < (t:ℝ) - numerator A f t * density A r t := sub_pos.mpr lt
  obtain ⟨k,hk⟩ := exists_nat_gt ((t:ℝ)/((t:ℝ) - numerator A f t * density A r t))
  have kp : 0 < k := by
    have := lt_of_le_of_lt (by positivity : 0 ≤ (t:ℝ)/((t:ℝ) - numerator A f t * density A r t)) hk
    exact_mod_cast this
  let n := threshold A k + 1 + r
  have hn : r ≤ n := by unfold n; omega
  have hn' : threshold A k < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; unfold n; omega
  have b := cappedLower A f t _ (opt_sub A r t n) k proper (opt_hit A r t hr ht n) hn'
  have b' : ((k:ℝ)-1)*t*(n.choose r:ℝ) ≤
      k*(numerator A f t:ℝ)*(opt A r t n).card := by
    rw [Fintype.card_fin] at b
    have h : ((k-1:ℕ):ℝ)*t*(n.choose r:ℝ) ≤
        k*(numerator A f t:ℝ)*(opt A r t n).card := by exact_mod_cast b
    rwa [Nat.cast_sub kp,Nat.cast_one] at h
  have le : ((k:ℝ)-1)*t ≤ k*(numerator A f t:ℝ)*density A r t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (ratio_le A r t n)
        (by positivity : 0 ≤ (k:ℝ)*numerator A f t))
    have hpos := Nat.choose_pos hn
    rwa [ratio,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n.choose r:ℝ))]
  linarith [(div_lt_iff₀ pos).mp hk]
