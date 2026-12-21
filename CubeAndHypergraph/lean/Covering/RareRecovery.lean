import Covering.Histogram

/-! Injectivity on a row needs only two more columns beyond those
already active in the subface. -/
open Finset Classical
noncomputable section
namespace Cube.Rare
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [DecidableEq V]
    [Binary V] {q l a h : ℕ} [NeZero q] {v : I → V} {x : I → Fin q}
    {D B : Finset I} {P Q : Cell I q}

def safe (v : I → V) (D B : Finset I) (h : ℕ) :=
  ∀ J ⊆ D, J.card ≤ h → Indep v (B ∪ J)

lemma live_eq (a : ℕ) (hp : P ∈ row D x l) :
    live (plain a P) = fixedSet a D x ∪ (D ∩ live (plain a P)) := by
  rw [fixedSet,← base_eq (row_plain a hp)]
  have h := stars_sub (row_plain a hp)
  ext i
  simp only [bottom,mem_sdiff,mem_union,mem_inter]
  have hi : i ∈ stars (plain a P) → i ∈ D := fun hi => h hi
  tauto

lemma live_card (a : ℕ) (hp : P ∈ row D x l) :
    (D ∩ live (plain a P)).card = level D (plain a P) + l := by
  have he := level_eq (row_plain a hp)
  have hc := bottom_card (plain a P)
  rw [(mem_row.mp (row_plain a hp)).1] at hc
  have hU := live_eq a hp
  have hdis : Disjoint (fixedSet a D x) (D ∩ live (plain a P)) :=
    disjoint_left.mpr fun _ hi hj =>
      (mem_compl.mp (mem_filter.mp hi).1) (mem_inter.mp hj).1
  have hx := congrArg Finset.card hU
  rw [card_union_of_disjoint hdis] at hx
  unfold fixedSet at hx
  omega

def robust (v : I → V) (D B : Finset I) :=
  ∀ J ⊆ D, J.card ≤ 2 → Indep v (B ∪ J)

omit [DecidableEq V] [Binary V] in
lemma robust_of_safe (hp : P ∈ row D x l)
    (hi : safe v D (fixedSet a D x) h)
    (hb : level D (plain a P) + l + 2 ≤ h ∨ D.card ≤ h) :
    robust v D (live (plain a P)) := by
  intro J hJ hc
  rw [live_eq a hp,union_assoc]
  have hh : D ∩ live (plain a P) ∪ J ⊆ D := union_subset inter_subset_left hJ
  apply hi _ hh
  rcases hb with hb | hb
  · apply (card_union_le ..).trans
    rw [live_card a hp]
    omega
  exact (card_le_card hh).trans hb

omit [NeZero q] [Fintype I] in
lemma robust.separates {i j : I} (hi : i ∈ D) (hj : j ∈ D) (hz : i ∉ B)
    (hr : robust v D B) (he : cos (sums v B) (v j) = cos (sums v B) (v i)) : i = j := by
  by_contra hn
  have h := hr {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [hn])
  have ins : insert j B ⊆ B ∪ {i,j} :=
    insert_subset (by simp) subset_union_left
  have hd : v j + v i ∈ sums v (insert j B) :=
    sums_mono (subset_insert ..) (Idle.cos_iff.mp he)
  have hs := sums_add (sums_single (v:=v) (mem_insert_self j B)) hd
  rw [← add_assoc,twice,zero_add] at hs
  exact h.outside (by simp) ins (by simp [hn,hz]) hs

lemma unique (hp : P ∈ row D x l) (hq : Q ∈ row D x l)
    (hr : robust v D (live (plain a P))) (he : hist a v P = hist a v Q) : P = Q := by
  let B := live (plain a P)
  have hc : Clean v D (plain a P) := by
    constructor
    · simpa using hr ∅ (empty_subset _) (by simp)
    intro i hi hz
    exact (hr {i} (by simp [hi]) (by simp)).outside (by simp) subset_union_left hz
  have ha : plain a P = plain a Q :=
    (hc.unique (row_plain a hp) (row_plain a hq) (congrArg Prod.fst he.symm)).symm
  funext i
  by_cases hi : i ∈ D
  · by_cases hz : i ∈ B
    · exact same_active ha hz
    let W := sums v B
    let U := cos W (v i)
    let R := fun A => bucket v W A (P i) U
    have eq : (R P).card = (R Q).card := by
      have h0 := congrArg Fin.val (congrFun (congrFun (congrArg Prod.snd he) (P i)) U)
      change (bucket v (sums v (live (plain a P))) P (P i) U).card =
        (bucket v (sums v (live (plain a Q))) Q (P i) U).card at h0
      rw [← ha] at h0
      exact h0
    have h1 : (R P ∩ D).card = (R Q ∩ D).card := by
      have h2 := card_sdiff_add_card_inter (R P) D
      have h3 := card_sdiff_add_card_inter (R Q) D
      have h4 : R P \ D = R Q \ D := outside hp hq _ _ _ _
      rw [h4] at h2
      omega
    have h2 : i ∈ R P ∩ D := mem_inter.mpr ⟨tick.mpr ⟨rfl,rfl⟩,hi⟩
    obtain ⟨j,hj⟩ := card_pos.mp ((card_pos.mpr ⟨i,h2⟩).trans_eq h1)
    obtain ⟨hQ,hj⟩ := mem_inter.mp hj
    obtain ⟨hs,he'⟩ := tick.mp hQ
    exact hs.symm.trans (congrArg Q (hr.separates hi hj hz he').symm)
  exact ((mem_row.mp hp).2 i hi).trans ((mem_row.mp hq).2 i hi).symm

end Cube.Rare
