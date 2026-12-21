import Covering.TripleBound
import Covering.Triangle

/-! Finite triple obstructions for one-hit powers of the triangle. -/
open Finset Filter Topology
noncomputable section
namespace Covers.Product.Triangle
open Classical Lower

variable {d n m : ℕ}

lemma transversal_rank (A : Finset (Fin d × Fin 3))
    (ha : A ∈ family (factors G d)) : A.card = d*2 := by
  apply uniform_family (factors G d) _ A ha
  simpa using uniform_sum (factors G d) (fun _ => 2) (fun _ j => simple.2 j)

lemma transversal_block (A : Finset (Fin d × Fin 3)) (ha : A ∈ family (factors G d))
    (σ : (Fin d × Fin 3) ↪ Fin n) (i : Fin d) (s : Finset (Fin n))
    (image : ∀ x, x ∈ s ↔ ∃ j, σ (i,j) = x) :
    (s ∩ A.map σ).card = 2 := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp ha
  let f : Fin 3 ↪ Fin n := ⟨fun j => σ (i,j),fun a b h =>
    congrArg Prod.snd (σ.injective h)⟩
  have e : s ∩ (tag (factors G d) t).map σ = (G (t i)).map f := by
    ext x
    simp only [mem_inter,Finset.mem_map,image]
    constructor
    · rintro ⟨⟨j,rfl⟩,a,ha,h⟩
      have e := σ.injective h
      subst a
      change (i,j) ∈ lab (factors G d) id t at ha
      obtain ⟨k,_,hk⟩ := Multiset.mem_sum.mp ha
      obtain ⟨v,hv,h⟩ := Multiset.mem_map.mp hk
      change (k,v) = (i,j) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨_,hv,rfl⟩
    rintro ⟨j,hj,rfl⟩
    refine ⟨⟨j,rfl⟩,(i,j),?_,rfl⟩
    change (i,j) ∈ lab (factors G d) id t
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,Multiset.mem_map.mpr ⟨j,hj,rfl⟩⟩
  rw [e,card_map,simple.2]

lemma realized_tests (P : Multiset (Fin n) → Prop)
    (hit : ∀ σ : (Fin d × Fin 3) ↪ Fin n, accepted (family (factors G d)) 1 σ P) :
    solves univ (((univ : Finset (Fin n)).powersetCard (d*2)).filter fun A => P A.val) d := by
  intro f hf hd
  let ρ (i) := Fintype.equivOfCardEq (α := Fin 3) (β := ↥(f i)) (by
    rw [Fintype.card_fin, Fintype.card_coe,(mem_powersetCard.mp (hf i)).2])
  let σ : (Fin d × Fin 3) ↪ Fin n := {
    toFun := fun x => (ρ x.1 x.2).val
    inj' := by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      change (ρ i a).val = (ρ j b).val at h
      by_cases e : i = j
      · subst j
        exact Prod.ext rfl ((ρ i).injective (Subtype.ext h))
      exact (disjoint_left.mp (hd i j e) (ρ i a).property
        (h.symm ▸ (ρ j b).property)).elim }
  obtain ⟨A,hA⟩ := card_pos.mp (hit σ)
  obtain ⟨ha,hp⟩ := mem_filter.mp hA
  refine ⟨A.map σ,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_map,transversal_rank A ha]⟩,hp⟩,?_⟩
  intro i
  apply transversal_block A ha σ i
  intro x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := (ρ i).surjective ⟨x,hx⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  rintro ⟨j,rfl⟩
  exact (ρ i j).property

theorem transfer (hn : d*3 ≤ n) (h : lower n d m) (hm : 0 < m)
    (lt : m < n.choose (d*2)) :
    (m:ℝ)/((n.choose (d*2):ℝ)-1) ≤ powerDeficit G 2 d := by
  let F : Finset (Finset (Fin n)) := univ.powersetCard (d*2)
  have size : F.card = n.choose (d*2) := by
    simp [F, card_powersetCard]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
  haveI : Nonempty ((Fin d × Fin 3) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have z := local_gap (family (factors G d)) (t := 1)
    transversal_rank (card_pos.mpr (univ_nonempty.image _))
    (fun σ : (Fin d × Fin 3) ↪ Fin n => ⇑σ)
    (fun σ a _ => Multiset.Nodup.map σ.injective a.nodup) F e he
    (fun a ha => (mem_powersetCard.mp ha).2.trans (mem_powersetCard.mp he).2.symm)
    hm (fun P hit _ => h (by simp) (filter_subset ..) (realized_tests P hit))
  have h1 : (m:ℝ)+1 ≤ n.choose (d*2) := by exact_mod_cast lt
  have h2 : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [size] at z
  change _ ≤ density (family (factors G d)) (d*2) 1
  rw [div_le_iff₀ (by linarith)]
  rcases z with h|h
  · rw [h,one_mul]
    linarith
  exact h

theorem cube_lower : 7/83 ≤ powerDeficit G 2 3 := by
  have h := transfer (by decide) nine_seven (by decide) (by decide)
  convert h using 1
  norm_num [Nat.choose]

theorem fourth : 15/494 ≤ powerDeficit G 2 4 := by
  have h := transfer (by decide) twelve_fifteen (by decide) (by decide)
  convert h using 1
  norm_num [Nat.choose]

theorem fifth : 31/3002 ≤ powerDeficit G 2 5 := by
  have h := transfer (by decide) fifteen_thirtyone (by decide) (by decide)
  convert h using 1
  norm_num [Nat.choose]
end Covers.Product.Triangle

namespace Covers.Product.Triangle

theorem fifth_tail {d : ℕ} (hd : 5 ≤ d) :
    1/multiplier G 2 d ≤ 8975/22599 + 1/(3:ℝ)^(d+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    unfold multiplier
    rw [three]
    have b := fifth
    have h : 0 < powerDeficit G 2 5 := lt_of_lt_of_le (by norm_num) b
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith
  | succ d _ ih =>
    have b := reciprocal_step (powerDeficit_pos G simple.1 simple.2 d)
      (powerDeficit_pos G simple.1 simple.2 (d+1))
      (show (1:ℝ) < homNumber G by rw [three]; norm_num)
      (projection_step G simple.1 simple.2 d) d
    unfold multiplier at *
    rw [three] at ih b ⊢
    push_cast at *
    linarith

theorem transversal_limit {U : ℝ} (hU : ∀ d, multiplier G 2 d ≤ U) : 22599/8975 ≤ U := by
  have hu := (multiplier_pos G simple.1 simple.2 5).trans_le (hU 5)
  have h : Tendsto (fun d : ℕ => (8975:ℝ)/22599 + 1/(3:ℝ)^(d+1)) atTop (𝓝 (8975/22599)) := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 by norm_num)
    have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (hp.comp (tendsto_add_atTop_nat 1))
    simpa using ht.const_add (8975/22599)
  have l : 1/U ≤ 8975/22599 := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop 5] with d hd
    exact (one_div_le_one_div_of_le (multiplier_pos G simple.1 simple.2 d) (hU d)).trans
      (fifth_tail hd)
  rw [div_le_iff₀ hu] at l
  linarith
end Covers.Product.Triangle
