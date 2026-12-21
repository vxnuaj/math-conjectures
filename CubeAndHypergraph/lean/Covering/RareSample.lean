import Covering.RareTests

/-! Repairs are tested on a threshold number of distinct labels. Only
the requested levels are charged for marking. -/
open Finset Classical
noncomputable section
namespace Cube.Rare
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
    [DecidableEq V] [Binary V] [Fintype V] {q d a b l e k L s : ℕ} [NeZero q]
    {D : Finset I} {x : I → Fin q} {P : Cell I q} {g : Bool}
    {M u p : ℝ} {t : ℕ}

def band (I : Type) [Fintype I] [DecidableEq I] (q l a b L k : ℕ) [NeZero q] :=
  (layer I q l).filter fun P =>
    k < (bottom (plain a P)).card + L ∧ (bottom (plain a P)).card ≤ k+b

lemma in_band (hp : P ∈ row D x l) (hk : (fixedSet a D x).card ≤ k)
    (hv : k < (fixedSet a D x).card+L) (hb : level D (plain a P) ≤ b) :
    P ∈ band I q l a b L k := by
  have he := level_eq (row_plain a hp)
  unfold fixedSet at hk hv
  exact mem_filter.mpr ⟨row_layer _ _ _ hp,by omega,by omega⟩

lemma row_band (hd : D.card = d) (hk : (fixedSet a D x).card ≤ k)
    (hv : k < (fixedSet a D x).card+L) :
    row D x l ⊆ band I q l a d L k :=
  fun _ hp => in_band hp hk hv ((card_le_card inter_subset_left).trans_eq hd)

lemma size_bound (hp : P ∈ band I q l a b L k) :
    (live (plain a P)).card ≤ k+b+l := by
  rw [← bottom_card,stars_plain,mem_layer.mp (mem_filter.mp hp).1]
  exact Nat.add_le_add_right (mem_filter.mp hp).2.2 l

def width (q d L s : ℕ) := (L+s+digits q+digits q)*d

def funded (q d L s e t : ℕ) (M u p : ℝ) :=
  0 ≤ p ∧ 0 < u ∧ (t:ℝ) ≤ M ∧ Idle.allowance (width q d L s) e t u ≤ p*M

lemma by_set {X Y : Type} [DecidableEq X] [Fintype Y] [DecidableEq Y] {w : ℕ}
    (S A : Finset X) (f : X → Y) (H : X → Finset (Finset Y))
    (hp : 0 ≤ p) (hu : 0 < u)
    (hw : ∀ x ∈ S, (H x).card ≤ 2^w)
    (ht : ∀ x ∈ S, ∀ R ∈ H x, t ≤ R.card ∧ Idle.allowance w e t u ≤ p*R.card) :
    ∃ T ⊆ S, (T.card:ℝ) ≤ p*A.card + (1/(2:ℝ)^e)*S.card ∧
      ∃ z : Y → Bool, (∀ x ∈ S, x ∈ A → z (f x) = true → x ∈ T) ∧
        ∀ x ∈ S, x ∉ T → ∀ R ∈ H x, t ≤ (R.filter (fun y => z y)).card := by
  obtain ⟨T,hT,hc,h⟩ := Idle.sprinkle S f (fun x => x ∈ A) H hp hu hw ht
  rw [@filter_congr_decidable _ S (fun x => x ∈ A) (fun x => propDecidable (x ∈ A)) _] at hc
  exact ⟨T,hT,hc.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)) hp)
    le_rfl),h⟩

omit [Fintype V] [Binary V] in
lemma test_mem (F : Label V q → Prop) {A : Cell I q}
    (hd : D.card = d) (ha : A ∈ row D x l) (han : anchor a D A)
    (hi : Indep v (fixedSet a D x)) (he : M ≤ (testsOn v a b g F D x l).card) :
    testsOn v a b g F D x l ∈ packet v a b g F d l M A := by
  exact mem_packet.mpr ⟨D,x,hd,ha,han,by rwa [anchor_base han ha],rfl,he⟩

lemma count_marked {X Y : Type} [DecidableEq Y] [DecidableEq X] (f : X → Y) (z : Y → Bool)
    {A H T : Finset X} (hs : A ⊆ H) (hp : ∀ P ∈ A, z (f P) = true → P ∈ T) :
    ((A.image f).filter fun y => z y).card ≤ (T ∩ H).card := by
  apply card_le_card_of_surjOn f
  intro y hy
  obtain ⟨hY,hmk⟩ := mem_filter.mp hy
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hY
  exact ⟨P,mem_inter.mpr ⟨hp P hP hmk,hs hP⟩,rfl⟩

omit [Fintype V] [Binary V] in
lemma enough {F : Label V q → Prop} {T : Finset (Cell I q)} {z : LabelSet I V q → Bool}
    (hm : ∀ P ∈ band I q l a d L k,
      P ∈ (band I q l a b L k).filter (fun P => F (label v (plain a P))) →
      z (hist a v P) = true → P ∈ T)
    (ht : ∀ A ∈ band I q l a d L k, A ∉ T → ∀ R ∈ packet v a b g F d l M A,
      t ≤ (R.filter fun y => z y).card)
    (hd : D.card = d) (hk : (fixedSet a D x).card ≤ k) (hv : k < (fixedSet a D x).card+L)
    (hA : t ≤ (anchors a g D x l).card) (hi : Indep v (fixedSet a D x))
    (he : M ≤ (testsOn v a b g F D x l).card) :
    t ≤ (T ∩ Idle.hits g D x l).card := by
  have hr := row_band (l:=l) hd hk hv
  by_cases hall : anchors a g D x l ⊆ T
  · exact hA.trans (card_le_card (subset_inter hall (filter_subset ..)))
  obtain ⟨A,h0,ha⟩ := not_subset.mp hall
  obtain ⟨hp,han⟩ := mem_filter.mp h0
  have hp' := Idle.hits_row _ _ _ _ hp
  have hR := test_mem F hd hp' han hi he
  have hC : chosen v a b g F D x l ⊆ Idle.hits g D x l :=
    (filter_subset ..).trans (filter_subset ..)
  have hM (P) (hP : P ∈ chosen v a b g F D x l) (hz : z (hist a v P) = true) : P ∈ T := by
    obtain ⟨hs,hF⟩ := mem_filter.mp hP
    have hy := central_row hs
    exact hm P (hr hy) (mem_filter.mpr ⟨in_band hy hk hv (mem_filter.mp hs).2,hF⟩) hz
  exact (ht A (hr hp') ha _ hR).trans (count_marked (hist a v) z hC hM)

theorem sample (v : I → V) (F : Label V q → Prop) (a b l : ℕ) (g : Bool)
    (hV : Fintype.card V = 2^(k+s)) (h : funded q d L s e t M u p) :
    ∃ T ⊆ band I q l a d L k,
      (T.card:ℝ) ≤ p*((band I q l a b L k).filter (fun P => F (label v (plain a P)))).card +
        (1/(2:ℝ)^e)*(band I q l a d L k).card ∧
      ∀ (D : Finset I) (x : I → Fin q), D.card = d →
        (fixedSet a D x).card ≤ k → k < (fixedSet a D x).card+L →
        t ≤ (anchors a g D x l).card → Indep v (fixedSet a D x) →
        M ≤ (testsOn v a b g F D x l).card →
        t ≤ (T ∩ Idle.hits g D x l).card := by
  let S := band I q l a d L k
  let E := (band I q l a b L k).filter (fun P => F (label v (plain a P)))
  let H := packet v a b g F d l M
  have hw (A : Cell I q) (ha : A ∈ S) :
      (H A).card ≤ 2^width q d L s := by
    apply list_bound (R:=L+s+digits q) hV
    have he := (mem_filter.mp ha).2.1
    omega
  have ha (A) (_ : A ∈ S) (R) (hr : R ∈ H A) :
      t ≤ R.card ∧ Idle.allowance (width q d L s) e t u ≤ p*R.card := by
    obtain ⟨_,_,_,_,_,_,_,hc⟩ := mem_packet.mp hr
    exact ⟨Nat.cast_le.mp (h.2.2.1.trans hc),h.2.2.2.trans
      (mul_le_mul_of_nonneg_left hc h.1)⟩
  obtain ⟨T,hT,hc,z,hm,ht⟩ := by_set S E (hist a v) H h.1 h.2.1 hw ha
  refine ⟨T,hT,hc,?_⟩
  exact fun _ _ => enough hm ht

end Cube.Rare
