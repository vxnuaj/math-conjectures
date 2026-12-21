import Covering.FlatMinimum

/-! Enumeration of all tests by one origin and d generators. -/
open Finset
noncomputable section
namespace Polar

variable {d k t : ℕ}

def move (L : Finset (V d)) (u : V d) := L.image (fun x => x+u)
def grow (L : Finset (V d)) (u : V d) := L ∪ move L u
def AdditiveSet (L : Finset (V d)) : Prop := 0 ∈ L ∧ ∀ x ∈ L, ∀ y ∈ L, x+y ∈ L

variable {L : Finset (V d)} {x u : V d}

lemma move_size (L : Finset (V d)) (u : V d) : (move L u).card = L.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

lemma mt : x ∈ move L u ↔ x+u ∈ L := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rwa [undo]
  intro h
  exact mem_image.mpr ⟨_,h,undo ..⟩

lemma gm : x ∈ grow L u ↔ x ∈ L ∨ x+u ∈ L := by rw [grow,mem_union,mt]

lemma AdditiveSet.more (h : AdditiveSet L) (u : V d) : AdditiveSet (grow L u) := by
  refine ⟨gm.mpr (Or.inl h.1),?_⟩
  intro x hx z hz
  rw [gm] at hx hz ⊢
  rcases hx with hx|hx <;> rcases hz with hz|hz
  · exact Or.inl (h.2 _ hx _ hz)
  · exact Or.inr (by rw [add_assoc]; exact h.2 _ hx _ hz)
  · exact Or.inr (by rw [add_right_comm]; exact h.2 _ hx _ hz)
  left
  have := h.2 _ hx _ hz
  rwa [add_add_add_comm,twice,add_zero] at this

lemma AdditiveSet.doubles (h : AdditiveSet L) (hu : u ∉ L) :
    (grow L u).card = 2 * L.card := by
  have hd : Disjoint L (move L u) := by
    apply disjoint_left.mpr
    intro x hx hz
    have he := h.2 _ hx _ (mt.mp hz)
    rw [← add_assoc,twice,zero_add] at he
    exact hu he
  rw [grow,card_union_of_disjoint hd,move_size,two_mul]

def lists (d : ℕ) : ℕ → Finset (Finset (V d))
  | 0 => {{0}}
  | k+1 => (lists d k).biUnion (fun L => univ.image (grow L))

lemma list_bound (d k : ℕ) : (lists d k).card ≤ (Fintype.card (V d))^k := by
  induction k with
  | zero => simp [lists]
  | succ k ih =>
    rw [lists,pow_succ]
    apply card_biUnion_le.trans
    have he : (∑ _ ∈ lists d k, (univ : Finset (V d)).card) =
        (lists d k).card * Fintype.card (V d) := by simp
    exact (sum_le_sum fun _ _ => card_image_le).trans (he.le.trans (Nat.mul_le_mul_right _ ih))

lemma generate (h : AdditiveSet L) (hc : L.card = 2^d) (hk : k ≤ d) :
    ∃ T ∈ lists d k, T ⊆ L ∧ AdditiveSet T ∧ T.card = 2^k := by
  induction k with
  | zero => exact ⟨{0},by simp [lists],singleton_subset_iff.mpr h.1,by simp [AdditiveSet],by simp⟩
  | succ k ih =>
    obtain ⟨T,ht,hs,ha,hc'⟩ := ih (by omega)
    have hq : T.card < L.card := by rw [hc,hc']; exact Nat.pow_lt_pow_right (by decide) hk
    obtain ⟨u,hu,hn⟩ := ssubset_iff_of_subset hs |>.mp
      ⟨hs,fun he => hq.not_ge (card_le_card he)⟩
    refine ⟨grow T u,?_,?_,ha.more u,by rw [ha.doubles hn,hc',pow_succ']⟩
    · exact mem_biUnion.mpr ⟨_,ht,mem_image_of_mem _ (mem_univ u)⟩
    intro x hx
    rcases gm.mp hx with hh|hh
    · exact hs hh
    simpa [undo] using h.2 _ (hs hh) _ hu

lemma Flat.moved {A : Finset (V d)} (ha : Flat A) (hx : x ∈ A) :
    AdditiveSet (move A x) := by
  refine ⟨mt.mpr (by rwa [zero_add]),?_⟩
  intro a h1 b h2
  have he := ha.close _ (mt.mp h1) _ (mt.mp h2) _ hx
  rw [add_add_add_comm,twice,add_zero] at he
  exact mt.mpr he

open Classical in
def flats (d : ℕ) := (points d).powerset.filter Flat

@[simp] theorem mem_flats {A : Finset (V d)} : A ∈ flats d ↔ Flat A := by
  classical
  rw [flats,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.singular,h⟩⟩

theorem flat_count (d : ℕ) : (flats d).card ≤ 2^(2*d*(d+1)) := by
  let M := (lists d d).biUnion (fun T => univ.image (move T))
  have hs : flats d ⊆ M := by
    intro A hA
    have ha := mem_flats.mp hA
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [ha.card]; exact Nat.pow_pos (by decide))
    have hc := (move_size A x).trans ha.card
    obtain ⟨T,ht,hs,_,he⟩ := generate (ha.moved hx) hc le_rfl
    have eq : T = move A x := eq_of_subset_of_card_le hs ((he.trans hc.symm).ge)
    refine mem_biUnion.mpr ⟨T,ht,mem_image.mpr ⟨x,mem_univ _,?_⟩⟩
    ext y
    rw [eq,mt,mt,undo]
  have hm : M.card ≤ (Fintype.card (V d))^(d+1) := by
    rw [pow_succ]
    apply card_biUnion_le.trans
    have he : (∑ _ ∈ lists d d, (univ : Finset (V d)).card) =
        (lists d d).card * Fintype.card (V d) := by simp
    exact (sum_le_sum fun _ _ => card_image_le).trans (he.le.trans
      (Nat.mul_le_mul_right _ (list_bound d d)))
  refine (card_le_card hs).trans (hm.trans (le_of_eq ?_))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,pow_mul,pow_mul]
  rfl

lemma exists_flat (d : ℕ) : ∃ A : Finset (V d), Flat A := by
  induction d with
  | zero => exact ⟨{0},by simp,singleton_subset_iff.mpr in_points,by simp [Closed]⟩
  | succ _ ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨_,hA.lift⟩

theorem count {S : Finset (V d)} (hs : Cover S t) :
    (points d).card * t ≤ 2^d * S.card := by
  obtain ⟨A,ha⟩ := exists_flat d
  obtain ⟨T,ht,hc,h⟩ := transfer A id (fun _ hx => ha.singular hx) hs
  have hh := h A Subset.rfl ⟨A,by simp,ha⟩
  rw [inter_eq_left.mpr ht] at hh
  rw [ha.card] at hc
  exact (Nat.mul_le_mul_left _ hh).trans hc

end Polar
