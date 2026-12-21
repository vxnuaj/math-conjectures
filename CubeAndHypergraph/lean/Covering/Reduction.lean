import Covering.PlaneCut
import Mathlib.Tactic.Linarith

/-! Restriction and inverse lifting for full affine flats of singular points. -/
open Finset
noncomputable section
namespace Polar
variable {d : ℕ}

def lift (S : Finset (V d)) : Finset (V (d+1)) :=
  ((univ : Finset F) ×ˢ S).image fun p => join (p.1,0) p.2

lemma lift_card (S : Finset (V d)) : (lift S).card = 2*S.card := by
  have inj : Function.Injective (fun p : F × V d => join (p.1,0) p.2) := by
    intro p q h
    have h1 := congrArg (fun x : V (d+1) => (x 0).1) h
    have h2 := congrArg drop h
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  rw [lift, card_image_of_injective _ inj,card_product,card_univ,ZMod.card]

@[simp] lemma mem_lift {x : V (d+1)} {S : Finset (V d)} :
    x ∈ lift S ↔ y x = 0 ∧ drop x ∈ S := by
  constructor
  · intro hx
    obtain ⟨⟨a,z⟩,hz,rfl⟩ := mem_image.mp hx
    exact ⟨y_join ..,by simpa using (mem_product.mp hz).2⟩
  rintro ⟨he,h⟩
  refine mem_image.mpr ⟨((x 0).1,drop x),mem_product.mpr ⟨mem_univ _,h⟩,?_⟩
  change join ((x 0).1,0) (drop x) = x
  unfold y at he
  rw [← he,Prod.mk.eta,join_drop]

lemma lift_sub {S : Finset (V d)} (hs : S ⊆ points d) : lift S ⊆ points (d+1) := by
  intro x hx
  obtain ⟨hy,hx⟩ := mem_lift.mp hx
  rw [point,q_parts,hy,mul_zero,zero_add]
  exact point.mp (hs hx)

theorem Flat.lift {A : Finset (V d)} (h : Flat A) : Flat (Polar.lift A) := by
  refine ⟨by rw [lift_card,h.card,pow_succ'],lift_sub h.singular,?_⟩
  intro x hx z hz w hw
  obtain ⟨ex,hx⟩ := mem_lift.mp hx
  obtain ⟨ez,hz⟩ := mem_lift.mp hz
  obtain ⟨ew,hw⟩ := mem_lift.mp hw
  exact mem_lift.mpr ⟨by simp [ex,ez,ew],h.close _ hx _ hz _ hw⟩

lemma one_inj {A : Finset (V (d+1))} (h : A ⊆ points (d+1)) :
    Set.InjOn (drop (d := d)) (slice A 1 : Set (V (d+1))) := by
  intro x hx z hz he
  obtain ⟨h1,e1⟩ := mem_slice.mp hx
  obtain ⟨h2,e2⟩ := mem_slice.mp hz
  have e := (point.mp (h h1)).trans (point.mp (h h2)).symm
  rw [q_parts,q_parts z,e1,e2,he,mul_one,mul_one] at e
  exact ext (Prod.ext (add_right_cancel e) (e1.trans e2.symm)) he

theorem Flat.reduce {A : Finset (V (d+1))} (ha : Flat A) :
    Flat (proj A 0) := by
  constructor
  · have h0 := (ha.iso.proj 0).bound
    have h1 := (ha.iso.proj 1).bound
    rw [proj,card_image_of_injOn (one_inj ha.singular)] at h1
    have e := partition A
    rw [ha.card,pow_succ] at e
    by_cases h : (slice A 1).Nonempty
    · obtain ⟨w,hw⟩ := h
      obtain ⟨hw1,ew⟩ := mem_slice.mp hw
      have he := ha.iso.proj_eq hw1 (show y w ≠ 0 by simp [ew])
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at e
    have := pair_bound A 0
    omega
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hv,hy⟩ := mem_slice.mp hv
    have h := point.mp (ha.singular hv)
    rw [q_parts,hy,mul_zero,zero_add] at h
    exact point.mpr h
  intro a ha' b hb c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  obtain ⟨ex,hx⟩ := mem_slice.mp hx
  obtain ⟨ez,hz⟩ := mem_slice.mp hz
  obtain ⟨ew,hw⟩ := mem_slice.mp hw
  exact mem_image.mpr ⟨x+z+w,mem_slice.mpr ⟨ha.close _ ex _ ez _ ew,
    by simp [hx,hz,hw]⟩,rfl⟩

theorem proj_lift (S : Finset (V d)) (A : Finset (V (d+1))) :
    proj (lift S ∩ A) 0 = S ∩ proj A 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨h,hz⟩ := mem_slice.mp hz
    obtain ⟨hs,ha⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨(mem_lift.mp hs).2,mem_image_of_mem _ (mem_slice.mpr ⟨ha,hz⟩)⟩
  intro hx
  obtain ⟨hs,hx⟩ := mem_inter.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hy⟩ := mem_slice.mp hz
  exact mem_image_of_mem _ (mem_slice.mpr ⟨mem_inter.mpr ⟨mem_lift.mpr ⟨hy,hs⟩,ha⟩,hy⟩)

lemma proj_card (A : Finset (V (d+1))) : (proj A 0).card ≤ A.card :=
  card_image_le.trans (card_filter_le ..)

def Cover (S : Finset (V d)) (t : ℕ) : Prop :=
  S ⊆ points d ∧ ∀ A : Finset (V d), Flat A → t ≤ (S ∩ A).card

theorem Cover.up {S : Finset (V d)} {t : ℕ} (h : Cover S t) :
    Cover (lift S) t := by
  refine ⟨lift_sub h.1,fun A ha => ?_⟩
  have he := h.2 _ ha.reduce
  rw [← proj_lift] at he
  exact he.trans (proj_card _)

lemma proj_points (d) : proj (points (d+1)) 0 = points d := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hv,hy⟩ := mem_slice.mp hv
    simpa [point,q_parts,hy] using hv
  intro hx
  exact mem_image.mpr ⟨join (0,0) x,mem_slice.mpr ⟨by simp [point.mp hx],y_join ..⟩,drop_join ..⟩

lemma slice_zero (d) : slice (points (d+1)) 0 = lift (points d) := by
  ext x
  rw [mem_slice,mem_lift,point,q_parts,point]
  by_cases hx : y x = 0 <;> simp [hx]

lemma slice_one (d) : (slice (points (d+1)) 1).card = 2^d * 2^d := by
  have he : proj (points (d+1)) 1 = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_image.mpr ⟨join (q x,1) x,mem_slice.mpr
      ⟨by simp [double],y_join ..⟩,drop_join ..⟩
  have h : (proj (points (d+1)) 1).card = (slice (points (d+1)) 1).card :=
    card_image_of_injOn (one_inj Subset.rfl)
  rw [← h,he,card_univ]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,mul_pow]

theorem size (d : ℕ) : 2 * (points d).card = 2^d * (2^d+1) := by
  induction d with
  | zero =>
    have h : points 0 = univ := eq_univ_of_forall fun _ => point.mpr (by simp [q])
    simp [h,V]
  | succ d ih =>
    rw [← partition (points (d+1)),slice_zero,lift_card,slice_one,pow_succ]
    rw [ih]; ring

end Polar
