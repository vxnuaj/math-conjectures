import Covering.Density

/-! A finite family of simultaneous obstructions on an arbitrary common
palette. The cost may be measured on any list of probes, with repetitions. -/

open Finset
namespace Covers.Lower
noncomputable section
open Classical
variable {W C V X Y : Type} [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype Y] [Nonempty Y]

def pad (A : Finset (Finset W)) (i : W ↪ C) : Finset (Finset C) :=
  A.image (fun a => a.map i)

omit [Fintype W] [DecidableEq W] [Fintype C] [Fintype V] in
lemma pad_count (A : Finset (Finset W)) (i : W ↪ C) (g : C → V)
    (S : Finset (Multiset V)) :
    ((pad A i).filter fun a => a.val.map g ∈ S).card =
      (A.filter fun a => a.val.map (g ∘ i) ∈ S).card := by
  rw [pad,filter_image,card_image_of_injective _ (Finset.map_injective i)]
  congr 1
  apply filter_congr
  intro a _
  exact iff_of_eq (congrArg (· ∈ S) (Multiset.map_map _ _ _))

omit [Fintype C] [Fintype V] in
lemma marked_le (A : Finset (Finset C)) (f : C → C) (t : ℕ)
    (S : Finset (Multiset V)) (g : C → V) :
    score A f t S g ≤ (marked A f S g).card := by
  let B := (labels A f).filter fun e => e.map g ∈ S
  let p := fun a : Finset C => a.val.map f
  have maps : ∀ a ∈ marked A f S g, p a ∈ B := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha, by unfold p; rw [Multiset.map_map]; exact hb⟩
  have eq := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
  simp at eq
  rw [← eq]
  apply sum_le_sum
  intro e he
  apply (min_le_right ..).trans
  apply card_le_card
  intro a ha
  have hb := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1,?_⟩,hb.2⟩
  rw [← Multiset.map_map,hb.2]
  exact (mem_filter.mp he).2

def accepted (A : Finset (Finset W)) (t : ℕ) (f : W → C) (P : Multiset C → Prop) :=
  t ≤ (A.filter fun a => P (a.val.map f)).card

omit [Fintype W] [DecidableEq W] in
lemma few_on_palette (A : Finset (Finset W)) (i : W ↪ C) (t : ℕ)
    (f : W → C) (hf : ∀ a ∈ A, (a.val.map f).Nodup) (S : Finset (Multiset V))
    (hit : covers A t S) (k : ℕ) (big : threshold (pad A i) k < Fintype.card V) :
    k * count (fun g : C → V => ¬accepted A t f (fun e => e.map g ∈ S)) <
      Fintype.card (C → V) := by
  let F : C → C := Function.extend i f id
  have comp : F ∘ i = f := by
    funext w
    exact i.injective.extend_apply f id w
  have hp : ∀ a ∈ pad A i, (a.val.map F).Nodup := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    change ((s.val.map i).map F).Nodup
    rw [Multiset.map_map,comp]
    exact hf s hs
  have hc : covers (pad A i) t S := by
    intro g
    rw [pad_count]
    exact hit (i.trans g)
  apply lt_of_le_of_lt _ (fewBad (pad A i) F t S k hp hc big)
  apply Nat.mul_le_mul_left
  rw [count_eq,count_eq]
  apply card_le_card
  intro g hg
  refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (marked_le ..) ?_⟩
  rw [marked,pad_count,Function.comp_assoc,comp]
  have h := lt_of_not_ge (mem_filter.mp hg).2
  simpa only [Multiset.map_map] using h

lemma many {U : Type} [Fintype U] (B : Y → U → Prop) (c : U → ℕ) (k u : ℕ)
    (bound : ∀ z, (∀ y, ¬B y z) → u ≤ c z)
    (few : ∀ y, k * Fintype.card Y * count (B y) < Fintype.card U) :
    (k-1) * u * Fintype.card U ≤ k * ∑ z, c z := by
  let D := univ.biUnion fun y => univ.filter (B y)
  have small : k * D.card ≤ Fintype.card U := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Y))
    rw [← mul_assoc, mul_comm _ k]
    apply (Nat.mul_le_mul_left _ (card_biUnion_le (s := univ)
      (t := fun y => univ.filter (B y)))).trans
    rw [mul_sum]
    have e := sum_le_sum (s := univ) fun y _ => (few y).le
    simpa only [count_eq,sum_const,smul_eq_mul,card_univ] using e
  have good : (k-1)*Fintype.card U ≤ k*(univ \ D).card := by
    have h := card_sdiff_add_card_eq_card (subset_univ D)
    rw [card_univ] at h
    have aux := congrArg (k * ·) h
    rw [mul_add] at aux
    rw [Nat.sub_mul,one_mul]
    omega
  have high : (univ \ D).card * u ≤ ∑ z, c z := by
    rw [← sum_const_nat (s := univ \ D) (f := fun _ => u) (by intros; rfl)]
    apply le_trans _ (sum_le_sum_of_subset (sdiff_subset (t := D)))
    apply sum_le_sum
    intro z hz
    apply bound
    exact fun y hy => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨y,mem_univ _,
      mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right u good).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left k high)

variable (A : Finset (Finset W)) (F : Y → W → C) (T : Finset X) (e : X → Multiset C)
  (r t u : ℕ) (i : W ↪ C)
  (proper : ∀ y, ∀ a ∈ A, (a.val.map (F y)).Nodup)
  (test : ∀ P : Multiset C → Prop, (∀ y, accepted A t (F y) P) →
    u ≤ (T.filter fun x => P (e x)).card)
include proper test i

omit [Fintype W] [DecidableEq W] in
lemma template_finite (S : Finset (Multiset V)) (sub : S ⊆ complete V r) (hit : covers A t S)
    (k : ℕ) (big : threshold (pad A i) (k * Fintype.card Y) < Fintype.card V) :
    (k-1) * u * (Fintype.card V).choose r ≤ k * T.card * S.card := by
  let c (g : C → V) := (T.filter fun x => (e x).map g ∈ S).card
  have hi := many (fun y (g : C → V) => ¬accepted A t (F y) (fun a => a.map g ∈ S))
    c k u (fun g hg => by
      apply (test (fun a => a.map g ∈ S) (fun y => not_not.mp (hg y))).trans_eq
      unfold c
      apply congrArg Finset.card
      ext x
      simp only [mem_filter])
    (fun y => few_on_palette A i t _ (proper y) S hit _ big)
  have lo : (Fintype.card V).choose r * ∑ g, c g ≤ T.card * (S.card * Fintype.card (C → V)) := by
    unfold c
    simp_rw [card_filter]
    rw [sum_comm,mul_sum]
    have eq := sum_le_sum (s := T) fun x _ => prob (e x) S sub
    simpa only [count_eq,card_filter,sum_const,smul_eq_mul] using eq
  have hv := Nat.zero_lt_of_lt big
  have pos : 0 < Fintype.card (C → V) := by rw [Fintype.card_fun]; positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  have h := Nat.mul_le_mul_left ((Fintype.card V).choose r) hi
  rw [mul_left_comm _ k] at h
  apply le_trans _ (le_trans (h.trans (Nat.mul_le_mul_left k lo)) _)
  · exact le_of_eq (by ac_rfl)
  · exact le_of_eq (by ac_rfl)

omit [Fintype W] [DecidableEq W] in
/-- Any simultaneous finite test yields a lower bound for the host limit.
The palette may include vertices outside every test. -/
theorem template (hr : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card) :
    (u : ℝ) ≤ T.card * density A r t := by
  by_contra! lt
  have pos : 0 < (u:ℝ) - T.card * density A r t := sub_pos.mpr lt
  obtain ⟨k,hk⟩ := exists_nat_gt ((u:ℝ)/((u:ℝ) - T.card * density A r t))
  have kp : 0 < k := by
    have := lt_of_le_of_lt (by positivity : 0 ≤ (u:ℝ)/((u:ℝ) - T.card * density A r t)) hk
    exact_mod_cast this
  let n := threshold (pad A i) (k * Fintype.card Y) + 1 + r
  have hn : r ≤ n := by unfold n; omega
  have hn' : threshold (pad A i) (k * Fintype.card Y) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; unfold n; omega
  have b := template_finite A F T e r t u i proper test _ (opt_sub A r t n) (opt_hit A r t hr ht n) k hn'
  have b' : ((k:ℝ)-1)*u*(n.choose r:ℝ) ≤
      k*(T.card:ℝ)*(opt A r t n).card := by
    rw [Fintype.card_fin] at b
    have h : ((k-1:ℕ):ℝ)*u*(n.choose r:ℝ) ≤
        k*(T.card:ℝ)*(opt A r t n).card := by exact_mod_cast b
    rwa [Nat.cast_sub kp,Nat.cast_one] at h
  have le : ((k:ℝ)-1)*u ≤ k*(T.card:ℝ)*density A r t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (ratio_le A r t n)
        (by positivity : 0 ≤ (k:ℝ)*T.card))
    have hpos := Nat.choose_pos hn
    rwa [ratio,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n.choose r:ℝ))]
  linarith [(div_lt_iff₀ pos).mp hk]

end
end Covers.Lower
