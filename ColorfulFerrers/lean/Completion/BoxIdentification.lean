import Completion.Restriction
import Signed.Boxes
import Enumeration.Gamma

/-! Restricting to a subproduct, including removal of singleton axes,
preserves the interpretation of the binary shattering test. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Restriction
open Signed Stab

variable {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)

omit [Fintype I] in
/-- Boolean coordinates outside a prescribed set are irrelevant to a test
whose predicate depends only on the prescribed coordinates. -/
theorem dummy_axes (Q : BC s) :
    globalTest (fun u : Vec I => Q (fun i : s => u i.val)) ↔ globalTest Q := by
  let r : Vec I → Vec s := fun u i => u i.val
  have onto : Surjective r := by
    intro x
    refine ⟨fun i => if h : i ∈ s then x ⟨i,h⟩ else false, ?_⟩
    funext i
    exact dif_pos i.property
  have impl (A : Finset I) (B : Finset s) (h : ∀ i : s, i.val ∈ A ↔ i ∈ B) :
      (shattered A (Q ∘ r) → strong A (Q ∘ r)) ↔ (shattered B Q → strong B Q) := by
    have e (x y : Vec I) : r (joinBits A x y) = joinBits B (r x) (r y) := by
      funext i
      simp only [r,joinBits,h i]
    have a : shattered A (Q ∘ r) ↔ shattered B Q := by
      unfold shattered
      rw [onto.forall]
      apply forall_congr'; intro x
      rw [onto.exists]
      simp only [comp_apply,e]
    have b : strong A (Q ∘ r) ↔ strong B Q := by
      unfold strong
      rw [onto.exists]
      apply exists_congr; intro y
      rw [onto.forall]
      simp only [comp_apply,e]
    rw [a,b]
  constructor
  · intro g B
    exact (impl (B.image Subtype.val) B (by simp)).mp (g _)
  intro g A
  exact (impl A (univ.filter fun i : s => i.val ∈ A) (by simp)).mpr (g _)

variable {V : I → Type} (o : Point V) (L : ∀ i, Finset (V i)) (P : Rel V)

theorem failure_embed (x y : Point (SubLabel s L)) :
    failed univ P (embed o s L x) (embed o s L y) ↔
      failed univ (P ∘ embed o s L) x y := by
  have e (u : Vec I) :
      pick (embed o s L x) (embed o s L y) u =
        embed o s L (pick x y (fun i => u i.val)) := by
    funext i
    by_cases hi : i ∈ s
    · let j : s := ⟨i,hi⟩
      change (if u j.val then embed o s L y j.val else embed o s L x j.val) =
        embed o s L _ j.val
      rw [embed_on,embed_on,embed_on]
      simp only [pick,j]
      split <;> rfl
    simp only [pick,embed_off o s L _ hi,ite_self]
  rw [failed,failed,cube_iff,cube_iff]
  simp_rw [e]
  exact not_congr (dummy_axes s (fun z => (P ∘ embed o s L) (pick x y z)))

theorem test_embed (ho : inside L o) (hf : fixed o s L) :
    BoxTestOn L P ↔ Ample univ (P ∘ embed o s L) := by
  constructor
  · intro h
    refine of_boxes (fun x y => ?_)
    rw [← failure_embed s o L P]
    apply (box_ample_iff _ _ _).mp
    refine h _ (box_binary _ _) ?_
    intro i a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact embed_inside o s L ho x i
    rw [mem_singleton.mp ha]
    exact embed_inside o s L ho y i
  intro h C hc hi
  obtain ⟨u,v,rfl⟩ := exists_endpoints C hc
  obtain ⟨x,rfl⟩ := embed_onto o s L hf (x := u) (fun i => hi i (by simp [box]))
  obtain ⟨y,rfl⟩ := embed_onto o s L hf (x := v) (fun i => hi i (by simp [box]))
  rw [box_ample_iff,failure_embed s o L P,← box_ample_iff]
  exact (box_test_iff _).mpr h _ (box_binary _ _)

variable [∀ i, DecidableEq (V i)]

omit [DecidableEq I] [∀ i, DecidableEq (V i)] in
theorem free_fixed (ho : inside L o) (h : Binary L) : fixed o (free L) L := by
  intro i hi
  have he : (L i).card ≠ 2 := fun eq => hi (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have hu := (h i).2
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (ho i)) (by rw [card_singleton]; omega)
    |>.symm

theorem binary_iff (ho : inside L o) (h : Binary L) :
    BoxAmple L P ↔ Ample univ (P ∘ embed o (free L) L) :=
  (box_test_on_iff P L h).symm.trans (test_embed _ o L P ho (free_fixed o L ho h))

theorem failed_dimension (h : Binary L) (fail : ¬ BoxAmple L P) :
    2 ≤ (free L).card := by
  obtain ⟨x,y,rfl⟩ := exists_endpoints L h
  let B := box x y
  have ho : inside B x := fun i => by simp [B,box]
  by_contra! lt
  have small : (univ : Finset (free B)).card ≤ 1 := by
    rw [card_univ,Fintype.card_coe]
    exact Nat.le_of_lt_succ lt
  exact fail ((binary_iff x B P ho h).mpr (of_boxes fun u v => trivial_test small _ u v))

variable [∀ i, Fintype (V i)] (w : Law V)

omit [DecidableEq I] in
theorem free_odds (x y : Point V) (i : free (box x y))
    (a b : SubLabel (free (box x y)) (box x y) i) (hne : a ≠ b) :
    (subLaw _ (box x y) w).odds i a b = w.odds i.val (x i.val) (y i.val) := by
  have ha : a.val = x i.val ∨ a.val = y i.val := by
    simpa only [box,mem_insert,mem_singleton] using a.property
  have hb : b.val = x i.val ∨ b.val = y i.val := by
    simpa only [box,mem_insert,mem_singleton] using b.property
  have ne : a.val ≠ b.val := fun h => hne (Subtype.ext h)
  change w.odds i.val a.val b.val = _
  rcases ha with l|l <;> rcases hb with k|k
  · exact (ne (l.trans k.symm)).elim
  · rw [l,k]
  · rw [l,k,Law.odds,Law.odds,mul_comm (w.p _ (y _)),mul_comm (1-w.p _ (y _))]
  · exact (ne (l.trans k.symm)).elim

/-- In (3) the intermediate ratio is that of the actual free-axis
product. It is strict and retains the original, unnormalized masses. -/
theorem restricted_price (x y : Point V) (hp : 0 < Hbox w o univ P)
    (hb : ¬ BoxAmple (box x y) P) :
    let B := box x y
    let J := free B
    let q := subLaw J B w
    let z := base x J B (show inside B x from fun i => by simp [B,box])
    let Q := P ∘ embed x J B
    let r := minor q z univ Q / Hbox q z univ Q
    2 ≤ J.card ∧ 0 < Hbox q z univ Q ∧
      minor w o univ P / Hbox w o univ P ≤ r ∧
      r < 1 ∧ r ≤ 1 - ∏ i ∈ J, w.odds i (x i) (y i) := by
  intro B J q z Q r
  have ho : inside B x := fun i => by simp [B,box]
  have hB := box_binary x y
  obtain ⟨hr,le⟩ := box_restriction w x J B P ho (free_fixed x B ho hB) o hp
  have f : ¬Ample univ Q := (binary_iff x B P ho hB).not.mp hb
  have lt : r < 1 := by
    obtain ⟨h,e⟩ := kernel_classification q z Q
    exact (div_lt_one hr).mpr (lt_of_le_of_ne h (fun eq => (e.mp eq).elim hr.ne' f))
  refine ⟨failed_dimension B P hB hb,hr,le,lt,?_⟩
  letI : ∀ i : J, Nontrivial (SubLabel J B i) := by
    intro i
    apply Fintype.one_lt_card_iff_nontrivial.mp
    change 1 < Fintype.card ↥(B i.val)
    rw [Fintype.card_coe, (mem_filter.mp i.property).2]
    exact one_lt_two
  refine (Enumeration.gamma_gap q z Q hr lt).trans_eq ?_
  rw [← prod_coe_sort J (fun i => w.odds i (x i) (y i))]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  obtain ⟨a,b,n,e⟩ := Enumeration.gamma_attained q i
  exact e.trans (free_odds w x y i a b n)

end Ferrers.Restriction
