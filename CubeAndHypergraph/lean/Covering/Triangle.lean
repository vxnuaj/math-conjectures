import Covering.Deficit
import Covering.Missing

/-! Six vertices and two triangle factors. The complements of two
four-sets can always be put inside classes of a balanced bipartition. -/
open Finset Filter Topology
noncomputable section
namespace Covers.Product.Triangle
open Classical Lower

def G : Fin 3 → Finset (Fin 3) := ![{0,1},{0,2},{1,2}]
abbrev Six := Fin 2 × Fin 3
def side : Finset Six := {(0,0),(0,1),(0,2)}
def tests := (univ : Finset (Finset Six)).filter (fun x => x.card = 4)

theorem simple : Function.Injective G ∧ ∀ j, (G j).card = 2 := by
  unfold Function.Injective
  decide +kernel

theorem three : homNumber G = 3 := by
  obtain ⟨g,hg,hs⟩ := realizedOnVertices G
  have e : ∀ f : Fin 3 → Fin 3, (∀ j, ((G j).val.map f).Nodup) →
      (univ.image fun j => (G j).val.map f).card = 3 := by decide +kernel
  rw [e g hg] at hs
  exact le_antisymm ((hom_bound G _ g hg).trans_eq (e g hg)) hs

lemma count_tests : tests.card = 15 := by
  have h : tests = (univ : Finset Six).powersetCard 4 := by
    ext a
    simp [tests]
  rw [h,card_powersetCard,card_univ]
  norm_num [Six,Nat.choose]

lemma split (a b : Finset Six) (ha : a.card = 4) (hb : b.card = 4) :
    ∃ s : Finset Six, s.card = 3 ∧ (a ∩ s).card ≠ 2 ∧ (b ∩ s).card ≠ 2 := by
  by_cases hu : a ∪ b = univ
  · have sub : bᶜ ⊆ a := by
      intro i hi
      have h : i ∈ a ∪ b := hu.symm ▸ mem_univ i
      exact (mem_union.mp h).resolve_right (mem_compl.mp hi)
    have c : bᶜ.card = 2 := by rw [card_compl,hb]; norm_num [Six]
    obtain ⟨s,bs,sa,hs⟩ := exists_subsuperset_card_eq sub (n := 3) (by omega) (by omega)
    have e : b ∪ s = univ := eq_univ_of_forall fun x =>
      mem_union.mpr (or_iff_not_imp_left.mpr (fun h => bs (mem_compl.mpr h)))
    have n := card_union_add_card_inter b s
    rw [e,card_univ,show Fintype.card Six = 6 by simp [Six]] at n
    exact ⟨s,hs,by rw [inter_eq_right.mpr sa,hs]; decide,by omega⟩
  have lt := (card_lt_iff_ne_univ _).mpr hu
  rw [show Fintype.card Six = 6 by simp [Six]] at lt
  have n := card_union_add_card_inter a b
  obtain ⟨s,_,sub,hs⟩ := exists_subsuperset_card_eq (empty_subset (a ∩ b)) (n := 3)
    (by simp) (by omega)
  exact ⟨s,hs,by rw [inter_eq_right.mpr (sub.trans inter_subset_left),hs]; decide,
    by rw [inter_eq_right.mpr (sub.trans inter_subset_right),hs]; decide⟩

lemma side_two (a : Finset Six) (ha : a ∈ family (factors G 2)) :
    (a ∩ side).card = 2 ∧ a.card = 4 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  have h : ∀ t : Fin 2 → Fin 3, ((tag (factors G 2) t) ∩ side).card = 2 ∧
      (tag (factors G 2) t).card = 4 := by decide +kernel
  exact h x

theorem local_three (P : Multiset Six → Prop)
    (hit : ∀ σ : Equiv.Perm Six, accepted (family (factors G 2)) 1 σ P) :
    3 ≤ (tests.filter fun a => P a.val).card := by
  by_contra! h
  obtain ⟨S,sub,st,hS⟩ := exists_subsuperset_card_eq (filter_subset (fun a : Finset Six => P a.val) tests)
    (n := 2) (by omega) (by rw [count_tests]; decide)
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hS
  obtain ⟨s,hs,hx,hy⟩ := split x y (mem_filter.mp (st (mem_insert_self ..))).2
    (mem_filter.mp (st (mem_insert_of_mem (mem_singleton_self _)))).2
  obtain ⟨σ,hσ⟩ := permute side s (by rw [hs]; decide)
  have eq : side.map σ.toEmbedding = s := val_injective hσ
  obtain ⟨a,ha⟩ := card_pos.mp (hit σ)
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  obtain ⟨h₁,h₂⟩ := side_two a ha
  have c : (a.map σ.toEmbedding ∩ s).card = 2 := by rw [← eq,← map_inter,card_map,h₁]
  have w : a.map σ.toEmbedding ∈ tests := mem_filter.mpr ⟨mem_univ _,by rw [card_map,h₂]⟩
  have t := sub (mem_filter.mpr ⟨w,hp⟩)
  simp only [mem_insert,mem_singleton] at t
  rcases t with e|e
  · exact hx (by rwa [← e])
  · exact hy (by rwa [← e])

theorem square : 3/14 ≤ powerDeficit G 2 2 := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < tests.card by rw [count_tests]; decide)
  have p := local_gap (family (factors G 2)) (t := 1) (r := 2*2) (fun a ha => (side_two _ ha).2)
    (card_pos.mpr (univ_nonempty.image _)) (fun σ : Equiv.Perm Six => ⇑σ)
    (fun σ a _ => Multiset.Nodup.map σ.injective a.nodup) tests e he
    (fun a ha => (mem_filter.mp ha).2.trans (mem_filter.mp he).2.symm)
    (show 0 < 3 by decide) (fun P hit _ => local_three P hit)
  rw [count_tests] at p
  change (3:ℝ)/14 ≤ density (family (factors G 2)) (2*2) 1
  push_cast at p
  rcases p with h|h <;> linarith

lemma triangle_tail {d : ℕ} (hd : 2 ≤ d) :
    1/multiplier G 2 d ≤ 13/27 + 1/(3:ℝ)^(d+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    unfold multiplier
    rw [three]
    have b := square
    have h : 0 < powerDeficit G 2 2 := lt_of_lt_of_le (by norm_num) b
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

theorem triangle_limit {U : ℝ} (hU : ∀ d, multiplier G 2 d ≤ U) : 27/13 ≤ U := by
  have hu := (multiplier_pos G simple.1 simple.2 2).trans_le (hU 2)
  have h : Tendsto (fun d : ℕ => (13:ℝ)/27 + 1/(3:ℝ)^(d+1)) atTop (𝓝 (13/27)) := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 by norm_num)
    have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (hp.comp (tendsto_add_atTop_nat 1))
    simpa using ht.const_add (13/27)
  have l : 1/U ≤ 13/27 := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop 2] with d hd
    exact (one_div_le_one_div_of_le (multiplier_pos G simple.1 simple.2 d) (hU d)).trans
      (triangle_tail hd)
  rw [div_le_iff₀ hu] at l
  linarith
end Covers.Product.Triangle
