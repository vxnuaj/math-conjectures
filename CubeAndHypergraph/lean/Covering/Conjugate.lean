import Covering.FlatMinimum

/-! Affine isometries transport the standard section to every nonzero
direction. Their linear parts are the binary symplectic transvections. -/
open Finset
noncomputable section
namespace Polar
variable {d : ℕ}

lemma B_right (x a b : V d) : B x (a+b) = B x a + B x b := by
  rw [swap_B,B_add,swap_B a x,swap_B b x]

lemma dual {x : V d} (hx : x ≠ 0) : ∃ h, B x h = 1 := by
  have hz : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  obtain ⟨i,hi⟩ := hz
  have pick : ∀ a : Plane, a ≠ 0 → ∃ b : Plane, a.1*b.2 + a.2*b.1 = 1 := by decide +kernel
  obtain ⟨b,hb⟩ := pick _ hi
  refine ⟨fun j => if i = j then b else 0,?_⟩
  rw [B,sum_eq_single i]
  · simpa using hb
  · intro j _ he
    simp [Ne.symm he]
  simp

lemma bridge {a b : V d} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : V d, B a c = 1 ∧ B b c = 1 := by
  obtain ⟨u,h1⟩ := dual ha
  obtain ⟨v,h2⟩ := dual hb
  rcases casesF (B b u) with h3|h3
  · rcases casesF (B a v) with h4|h4
    · exact ⟨u+v,by rw [B_right,h1,h4,add_zero],by rw [B_right,h3,h2,zero_add]⟩
    exact ⟨v,h4,h2⟩
  exact ⟨u,h1,h3⟩

lemma step {a b : V d} (hab : B a b = 1) (x : V d) :
    flip (a+b) (x+a) = flip (a+b) x + b := by
  have h : B (x+a) (a+b) = B x (a+b)+1 := by
    rw [B_add,B_right a,B_self,zero_add,hab]
  have ne (u : F) : u+1 ≠ u := (by decide +kernel : ∀ u : F, u+1 ≠ u) u
  have off (u v : F) : u ≠ v → u = v+1 :=
    (by decide +kernel : ∀ u v : F, u ≠ v → u = v+1) u v
  unfold flip
  rw [h]
  by_cases he : q (a+b) = B x (a+b)
  · rw [if_neg (he ▸ Ne.symm (ne _) : q (a+b) ≠ B x (a+b) + 1),if_pos he,
      ← add_assoc x a b,undo]
  rw [if_pos (off _ _ he),if_neg he,← add_assoc,undo]

def axis (d : ℕ) : V (d+1) := join (1,0) 0
lemma axis_ne (d) : axis d ≠ 0 := by
  intro h
  have e := congrArg (fun v : V (d+1) => (v 0).1) h
  simp [axis] at e

lemma axis_q (x : V (d+1)) : q (x+axis d) = y x + q x := by
  rw [q_parts,q_parts x,y_add,drop_add,axis,y_join,drop_join,
    Pi.add_apply,head_join,Prod.fst_add,add_zero,add_zero]
  ring

lemma carry {a b : V d} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : V d → V d, Function.Bijective f ∧ (∀ x, q (f x) = q x) ∧
      (∀ x, f (x+a) = f x + b) ∧
      (∀ A : Finset (V d), Flat A → Flat (A.image f)) ∧
      ∀ (S : Finset (V d)) (t : ℕ), Cover S t → Cover (S.image f) t := by
  obtain ⟨c,h1,h2⟩ := bridge ha hb
  refine ⟨flip (c+b) ∘ flip (a+c),(flip_sq _).bijective.comp (flip_sq _).bijective,
    fun x => by simp [flip_q],fun x => ?_,fun A h => ?_,fun S t h => ?_⟩
  · simp only [Function.comp_apply,step h1,step ((swap_B c b).trans h2)]
  · rw [← image_image]
    exact (h.flip_image _).flip_image _
  rw [← image_image]
  exact (h.flip_image _).flip_image _

def compatible (S : Finset (V d)) (u : V d) :=
  S.filter fun x => q u = B x u

lemma comp_iff (x u : V d) : q u = B x u ↔ q (x+u) = q x := by
  rw [q_add]
  exact (by decide +kernel : ∀ a b c : F, a = b ↔ c+a+b = c) _ _ _

lemma transport {a : V (d+1)} {f : V (d+1) → V (d+1)}
    (hin : Function.Injective f) (hf : ∀ x, q (f x) = q x)
    (he : ∀ x, f (x+a) = f x + axis d) (S : Finset (V (d+1))) :
    slice (S.image f) 0 = (compatible S a).image f := by
  have iff (x : V (d+1)) : y (f x) = 0 ↔ q a = B x a := by
    rw [comp_iff,← hf (x+a),← hf x,he,axis_q,add_eq_right]
  ext x
  obtain ⟨x,rfl⟩ := (Finite.surjective_of_injective hin) x
  simp [mem_image,hin.eq_iff,iff,compatible]

theorem cut_min {S : Finset (V (d+1))} (hs : Cover S 1) (u : V (d+1)) :
    2^d ≤ (compatible S u).card := by
  by_cases hu : u = 0
  · have hh : compatible S 0 = S := by
      ext; simp [compatible,B]
    rw [hu,hh]
    have he := one_lower hs
    rw [pow_succ] at he
    omega
  obtain ⟨f,hi,hq,he,_,hc⟩ := carry hu (axis_ne d)
  have hm := one_lower (hc _ _ hs).down
  have h := hm.trans (card_image_le (s := slice (S.image f) 0) (f := drop))
  rwa [transport hi.injective hq he,card_image_of_injective _ hi.injective] at h

end Polar
