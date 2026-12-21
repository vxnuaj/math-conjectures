import Covering.Polar
import Mathlib.Algebra.BigOperators.Fin

/-! The hyperplane section can be projected by deleting the first plane.
No coordinates of the affine flat are required to be independent. -/
open Finset
noncomputable section
namespace Polar

variable {d : ℕ}

def join (a : Plane) (x : V d) : V (d+1) := Fin.cons a x
def drop (x : V (d+1)) : V d := fun i => x i.succ
def y (x : V (d+1)) : F := (x 0).2

@[simp] theorem head_join (a : Plane) (x : V d) : join a x 0 = a := Fin.cons_zero ..
@[simp] theorem drop_join (a : Plane) (x : V d) : drop (join a x) = x := by
  funext i; simp [drop,join]
@[simp] theorem join_drop (x : V (d+1)) : join (x 0) (drop x) = x :=
  Fin.cons_self_tail x
@[simp] theorem y_join (a : Plane) (x : V d) : y (join a x) = a.2 := by simp [y]
theorem join_add (a b : Plane) (x z : V d) :
    join a x + join b z = join (a+b) (x+z) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [join]

@[simp] theorem drop_add (x z : V (d+1)) : drop (x+z) = drop x + drop z := rfl
@[simp] theorem y_add (x z : V (d+1)) : y (x+z) = y x + y z := rfl
lemma q_parts (x : V (d+1)) : q x = (x 0).1*y x + q (drop x) := Fin.sum_univ_succ _
@[simp] theorem q_join (a : Plane) (x : V d) : q (join a x) = a.1*a.2 + q x := by
  rw [q_parts]; simp

lemma ext {x z : V (d+1)} (h : x 0 = z 0) (h' : drop x = drop z) : x = z := by
  calc
    x = join (x 0) (drop x) := (join_drop x).symm
    _ = z := by rw [h,h',join_drop]

def slice (A : Finset (V (d+1))) (b : F) := A.filter fun x => y x = b
def proj (A : Finset (V (d+1))) (b : F) := (slice A b).image drop

variable {A : Finset (V (d+1))} {x z w : V (d+1)} {b : F}
@[simp] lemma mem_slice : x ∈ slice A b ↔ x ∈ A ∧ y x = b := mem_filter

lemma partition (A : Finset (V (d+1))) : (slice A 0).card + (slice A 1).card = A.card := by
  have e : slice A 1 = A.filter (fun x => ¬ y x = 0) := by
    ext x
    rcases casesF (y x) with h|h <;> simp [h]
  rw [e]
  exact card_filter_add_card_filter_not _

lemma pair_bound (A : Finset (V (d+1))) (b) :
    (slice A b).card ≤ 2 * (proj A b).card := by
  rw [← ZMod.card 2,← card_univ,← card_product]
  apply card_le_card_of_injOn (fun v : V (d+1) => ((v 0).1,drop v))
  · exact fun _ hv => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hv⟩
  intro x hx z hz h
  have hf : (x 0).1 = (z 0).1 := congrArg (fun a : F × V d => a.1) h
  exact ext (Prod.ext hf
    ((mem_slice.mp hx).2.trans (mem_slice.mp hz).2.symm)) (congrArg (fun a : F × V d => a.2) h)

/-- The quadratic form is affine on all triangles in this set. -/
def Iso (S : Finset (V d)) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ w ∈ S, q (x+z+w) = q x + q z + q w

lemma Flat.iso (ha : Flat A) : Iso A := by
  intro x hx z hz w hw
  rw [point.mp (ha.singular (ha.close x hx z hz w hw)),point.mp (ha.singular hx),
    point.mp (ha.singular hz),point.mp (ha.singular hw),zero_add,zero_add]

lemma Iso.proj (h : Iso A) (b : F) : Iso (Polar.proj A b) := by
  intro x hx z hz w hw
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  obtain ⟨h1,e1⟩ := mem_slice.mp hx'
  obtain ⟨h2,e2⟩ := mem_slice.mp hz'
  obtain ⟨h3,e3⟩ := mem_slice.mp hw'
  have he := h x h1 z h2 w h3
  rw [q_parts,q_parts x,q_parts z,q_parts w,y_add,y_add,e1,e2,e3,double,zero_add,
    drop_add,drop_add,Pi.add_apply,Pi.add_apply,Prod.fst_add,Prod.fst_add] at he
  apply add_left_cancel (a := ((x 0).1+(z 0).1+(w 0).1)*b)
  rw [he]
  ring

lemma Iso.unique (h : Iso A) (hx : x ∈ slice A b) (hz : z ∈ slice A b)
    (he : drop x = drop z) (hw : w ∈ A) (hb : y w ≠ b) : x = z := by
  obtain ⟨h1,e1⟩ := mem_slice.mp hx
  obtain ⟨h2,e2⟩ := mem_slice.mp hz
  have hh := h x h1 z h2 w hw
  rw [q_parts,q_parts x,q_parts z,q_parts w,y_add,y_add,e1,e2,double,zero_add,
    drop_add,drop_add,he,twice,zero_add,Pi.add_apply,Pi.add_apply,Prod.fst_add,Prod.fst_add] at hh
  have ee : ∀ a c f i j u v : F, v ≠ u →
      (a+c+f)*v+j = a*u+i+(c*u+i)+(f*v+j) → a = c := by decide +kernel
  exact ext (Prod.ext (ee _ _ _ _ _ _ _ hb hh) (e1.trans e2.symm)) he

lemma Iso.proj_eq (h : Iso A) (hw : w ∈ A) (hb : y w ≠ b) :
    (Polar.proj A b).card = (slice A b).card :=
  card_image_of_injOn (fun _ hv _ hz he => h.unique hv hz he hw hb)

theorem Iso.bound {n : ℕ} {S : Finset (V n)} (h : Iso S) : S.card ≤ 2^n := by
  induction n with
  | zero =>
    simpa [V,Fintype.card_fun] using card_le_univ S
  | succ d ih =>
    have h0 := ih (h.proj 0)
    have h1 := ih (h.proj 1)
    rw [← partition S,pow_succ]
    by_cases hc : (slice S 0).Nonempty
    · by_cases he : (slice S 1).Nonempty
      · obtain ⟨x,hx⟩ := hc
        obtain ⟨z,hz⟩ := he
        obtain ⟨h1',ez⟩ := mem_slice.mp hz
        obtain ⟨h0',ex⟩ := mem_slice.mp hx
        rw [h.proj_eq h1' (show y z ≠ 0 by simp [ez])] at h0
        rw [h.proj_eq h0' (show y x ≠ 1 by simp [ex])] at h1
        omega
      rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      have := pair_bound S 0
      omega
    rw [not_nonempty_iff_eq_empty.mp hc,card_empty]
    have := pair_bound S 1
    omega

end Polar
