import Covering.Reduction

/-! Averaging a cover against any list of singular points. The list
may have repeated entries and the tested subsets need only map onto flats. -/
open Finset
noncomputable section
namespace Polar
variable {d t : ℕ} {S : Finset (V d)}

lemma move_mem (h : V d) (x : V d) :
    x ∈ S.image (flip h) ↔ flip h x ∈ S := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rwa [(flip_sq h) a]
  intro hx
  exact mem_image.mpr ⟨_,hx,flip_sq h _⟩

lemma Cover.flip_image (hs : Cover S t) (h : V d) : Cover (S.image (flip h)) t := by
  constructor
  · intro x hx
    have e := hs.1 ((move_mem ..).mp hx)
    simpa [flip_q] using e
  intro A ha
  have he : S.image (flip h) ∩ A = (S ∩ A.image (flip h)).image (flip h) := by
    ext x
    rw [mem_inter,move_mem,move_mem,mem_inter,move_mem,(flip_sq h) x]
  rw [he,card_image_of_injective _ (flip_sq h).injective]
  exact hs.2 _ (ha.flip_image _)

lemma flip_sum {x : V d} (hx : x ∈ points d) (hs : S ⊆ points d) :
    (∑ h : V d, if flip h x ∈ S then 1 else 0 : ℕ) + (points d).card * (if x ∈ S then 1 else 0) =
      S.card + Fintype.card (V d) * (if x ∈ S then 1 else 0) := by
  let g (z : V d) := if z ∈ S then (1:ℕ) else 0
  have aux (z : V d) :
      g (flip (x+z) x) + (if z ∈ points d then g x else 0) = g z + g x := by
    by_cases hz : z ∈ points d
    · rw [if_pos hz,flip_move hx hz]
    have e : flip (x+z) x = x := by
      have h : q (x+z) ≠ B x (x+z) := by
        intro he
        have e : q z + B x z = 0 + B x z := by
          rw [q_add,point.mp hx,zero_add,swap_B x (x+z),B_add,B_self,swap_B z x] at he
          exact he
        exact hz (point.mpr (add_right_cancel e))
      exact if_neg h
    have hzs : z ∉ S := fun he => hz (hs he)
    simp [e,hz,g,hzs]
  have hsum := sum_congr (s₁ := (univ : Finset (V d))) rfl fun z _ => aux z
  have perm : Function.Involutive (fun z : V d => x+z) := fun z => by
    change x+(x+z) = z; rw [← add_assoc,twice,zero_add]
  have change : ∑ z, g (flip (x+z) x) = ∑ h, g (flip h x) :=
    Fintype.sum_bijective _ perm.bijective _ _ (fun _ => rfl)
  rw [sum_add_distrib,change,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,
    sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hsum
  have hg : ∑ z, g z = S.card := by simp [g,sum_ite_mem]
  rw [hg] at hsum
  exact hsum

variable {X : Type} [DecidableEq X]

def selected (U : Finset X) (f : X → V d) (S : Finset (V d)) := U.filter (fun x => f x ∈ S)

omit [DecidableEq X] in
theorem average (U : Finset X) (f : X → V d) (hf : ∀ x ∈ U, f x ∈ points d)
    (hs : Cover S t) :
    ∃ C : Finset (V d), Cover C t ∧ C.card = S.card ∧
      (points d).card * (selected U f C).card ≤ U.card * S.card := by
  classical
  let D := (points d).powerset.filter fun C => Cover C t ∧ C.card = S.card
  have hD : D.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,rfl⟩⟩
  obtain ⟨C,hC,hm⟩ := exists_min_image D (fun C => (selected U f C).card) hD
  obtain ⟨hc,he⟩ := (mem_filter.mp hC).2
  refine ⟨C,hc,he,?_⟩
  have bound (h : V d) : (selected U f C).card ≤ (selected U f (C.image (flip h))).card := by
    have h1 := hc.flip_image h
    exact hm _ (mem_filter.mpr ⟨mem_powerset.mpr h1.1,h1,
      (card_image_of_injective _ (flip_sq h).injective).trans he⟩)
  have h := sum_le_sum (s := (univ : Finset (V d))) (fun h _ => bound h)
  rw [sum_const,card_univ,smul_eq_mul] at h
  have hh := sum_congr (s₁ := U) rfl (fun x hx => flip_sum (hf x hx) hc.1)
  rw [sum_add_distrib,sum_comm,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,he] at hh
  simp only [selected,card_filter,move_mem] at h ⊢
  omega

theorem transfer (U : Finset X) (f : X → V d) (hf : ∀ x ∈ U, f x ∈ points d)
    (hs : Cover S t) :
    ∃ T ⊆ U, (points d).card * T.card ≤ U.card * S.card ∧
      ∀ A ⊆ U, (∃ B ⊆ A.image f, Flat B) → t ≤ (T ∩ A).card := by
  obtain ⟨C,hc,_,h⟩ := average U f hf hs
  refine ⟨_,filter_subset _ _,h,?_⟩
  rintro A ha ⟨B,hb,hf'⟩
  refine (hc.2 _ hf').trans (card_le_card_of_surjOn f ?_)
  intro x hx
  obtain ⟨hx,hh⟩ := mem_inter.mp hx
  obtain ⟨a,ha',rfl⟩ := mem_image.mp (hb hh)
  exact ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨ha ha',hx⟩,ha'⟩,rfl⟩

end Polar
