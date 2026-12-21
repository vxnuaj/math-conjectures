/- Expand arc identities into units, in opposite orders at the two ends. -/
import Msverify.ExternalInputs.Planar.Lift.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
namespace Msverify.Planar
open Finset Color
variable {V A I : Type*} {u v : A → V} {t : I → V} {s : V}
  {d : I → ℤ} {f : A → ℤ} {o : A ⊕ A → ℕ}

/-- A linearization of each local rotation. A's first copy gives the
outgoing dart, the second its mate. No data from the flow are involved. -/
structure Rotation [Fintype A] [DecidableEq V] (u v : A → V) (o : A ⊕ A → ℕ) : Prop where
  distinct : ∀ ⦃x y⦄, Sum.elim u v x = Sum.elim u v y → o x = o y → x = y
  plane : Plane (Sum.elim u v) o Sum.swap

abbrev Units {X : Type*} (f : X → ℤ) := Σ a, Fin (f a).toNat
abbrev Slots (f : A → ℤ) (d : I → ℤ) := Units f ⊕ Units f ⊕ Units d

namespace Lane

def loc (u v : A → V) (t : I → V) : Slots f d → V :=
  Sum.elim (fun a => u a.1) (Sum.elim (fun a => v a.1) (fun i => t i.1))

def mate : Slots f d → Slots f d
  | .inl a => .inr (.inl a)
  | .inr (.inl a) => .inl a
  | .inr (.inr i) => .inr (.inr i)

def proj : Slots f d → Option (A ⊕ A)
  | .inl a => some (.inl a.1)
  | .inr (.inl a) => some (.inr a.1)
  | .inr (.inr _) => none

def arc : Slots f d → Option A
  | .inl a => some a.1
  | _ => none

def input : Slots f d → Prop
  | .inr (.inl _) => True
  | _ => False

instance : DecidablePred (input (f := f) (d := d))
  | .inl _ => isFalse id
  | .inr (.inl _) => isTrue trivial
  | .inr (.inr _) => isFalse id

variable [Fintype A] [Fintype I]

def base (o : A ⊕ A → ℕ) (x : Slots f d) : ℕ :=
  (proj x).elim (univ.sup o + 1) o

noncomputable def offset : Slots f d → ℕ
  | .inl a => a.2.val
  | .inr (.inl a) => (f a.1).toNat - 1 - a.2.val
  | .inr (.inr i) => (Fintype.equivFin (Units d) i).val

noncomputable def order (o : A ⊕ A → ℕ) (x : Slots f d) : ℕ :=
  base o x * (univ.sup (offset (f := f) (d := d)) + 1) + offset x

variable {x y : Slots f d}

theorem lower (h : base o x < base o y) : order o x < order o y := by
  let B := univ.sup (offset (f := f) (d := d)) + 1
  have hb : offset x < B := Nat.lt_succ_of_le (le_sup (f := offset) (mem_univ x))
  calc
    _ < base o x * B + B := Nat.add_lt_add_left hb _
    _ = (base o x + 1) * B := (Nat.succ_mul _ _).symm
    _ ≤ base o y * B := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem base_mono (h : order o x ≤ order o y) : base o x ≤ base o y :=
  le_of_not_gt fun hn => h.not_gt (lower hn)

theorem tie (h : base o x = base o y) : order o x < order o y ↔ offset x < offset y := by
  simp only [order,h,add_lt_add_iff_left]

omit [Fintype I] in
theorem base_eq {a : A ⊕ A} (h : proj x = some a) : base o x = o a := by
  simp [base,h]

omit [Fintype I] in
theorem base_stop (h : proj x = none) : base o x = univ.sup o + 1 := by
  simp [base,h]

omit [Fintype I] in
theorem base_sep {a : A ⊕ A} (h : proj x = some a) (h' : proj y = none) :
    base o x < base o y := by
  rw [base_eq h,base_stop h']
  exact Nat.lt_succ_of_le (le_sup (mem_univ _))

omit [Fintype A] [Fintype I] in
theorem stop_iff (z : Slots f d) : mate z = z ↔ proj z = none := by
  rcases z with a|a|i <;> simp [mate,proj]

omit [Fintype A] [Fintype I] in
theorem same {a : A ⊕ A} (h : proj x = some a) :
    loc u v t x = Sum.elim u v a := by
  rcases x with e|e|i <;> simp [proj] at h
  · rw [← h]; rfl
  rw [← h]; rfl

omit [Fintype A] [Fintype I] in
theorem invol : Function.Involutive (mate (f := f) (d := d)) := by
  rintro (a|a|i) <;> rfl

omit [Fintype A] [Fintype I] in
theorem paired {a : A ⊕ A} (h : proj x = some a) : proj (mate x) = some a.swap := by
  rcases x with e|e|i <;> simp [proj] at h
  · rw [← h]; rfl
  rw [← h]; rfl

omit [Fintype A] in
theorem separate (h : proj x = proj y) (he : offset x = offset y) : x = y := by
  rcases x with ⟨e,i⟩|⟨e,i⟩|a <;> rcases y with ⟨b,j⟩|⟨b,j⟩|c <;> simp [proj] at h
  · subst b
    rw [show i = j from Fin.ext he]
  · subst b
    simp only [offset] at he
    rw [show i = j from Fin.ext (by omega)]
  have := (Fintype.equivFin (Units d)).injective (show
    (Fintype.equivFin (Units d)) a = (Fintype.equivFin (Units d)) c from Fin.ext he)
  rw [this]

omit [Fintype A] in
theorem reverse {a : A ⊕ A} (ha : proj x = some a) (hb : proj y = some a)
    (hlt : offset x < offset y) : offset (mate y) < offset (mate x) := by
  have h := ha.trans hb.symm
  rcases x with ⟨e,i⟩|⟨e,i⟩|a <;> rcases y with ⟨b,j⟩|⟨b,j⟩|c <;> simp [proj] at h ha
  · subst b
    simp only [mate,offset] at hlt ⊢
    omega
  subst b
  simp only [mate,offset] at hlt ⊢
  omega

variable [DecidableEq V]

omit [Fintype I] in
theorem proj_eq (R : Rotation u v o) (hl : loc u v t x = loc u v t y)
    (he : base o x = base o y) : proj x = proj y := by
  cases h : proj x with
  | none =>
    cases h' : proj y with
    | none => rfl
    | some b => exact ((base_sep h' h (o := o)).ne he.symm).elim
  | some a =>
    cases h' : proj y with
    | none => exact ((base_sep h h' (o := o)).ne he).elim
    | some b =>
      have hloc := (same h).symm.trans (hl.trans (same h'))
      rw [base_eq h,base_eq h'] at he
      rw [R.distinct hloc he]

theorem lift (R : Rotation u v o) (t : I → V) (f : A → ℤ) (d : I → ℤ) :
    Lift (Sum.elim u v) o Sum.swap (loc u v t (f := f) (d := d)) (order o) mate proj := by
  refine ⟨by rintro (a|a) <;> rfl,by rintro (a|a) <;> simp,R.distinct,invol,?_,
    fun {_} h => (stop_iff _).mpr h, fun {_ _} h => same h, fun {_ _} h => paired h,?_,?_⟩
  · intro x y hl he
    have hb := le_antisymm (base_mono he.le) (base_mono he.ge)
    apply separate (proj_eq R hl hb)
    simp only [order,hb,add_right_inj] at he
    exact he
  · intro x y a b ha hb _ h
    apply lower
    rwa [base_eq ha,base_eq hb]
  intro x y a ha hb hlt
  rw [tie ((base_eq ha).trans (base_eq hb).symm)] at hlt
  rw [tie ((base_eq (paired hb)).trans (base_eq (paired ha)).symm)]
  exact reverse ha hb hlt

theorem constant (R : Rotation u v o) (h : proj x = proj y) {z : Slots f d}
    (hl : loc u v t x = loc u v t z)
    (hbet : Between (order o x) (order o y) (order o z)) :
    proj x = proj z := by
  apply proj_eq R hl
  have hb : base o x = base o y := by simp [base,h]
  unfold Between at hbet
  rcases le_total (order o x) (order o y) with hx|hx
  · rw [min_eq_left hx,max_eq_right hx] at hbet
    exact le_antisymm (base_mono hbet.1.le) ((base_mono hbet.2.le).trans_eq hb.symm)
  rw [min_eq_right hx,max_eq_left hx] at hbet
  exact le_antisymm (hb.trans_le (base_mono hbet.1.le)) (base_mono hbet.2.le)


omit [Fintype A] [Fintype I] [DecidableEq V] in
theorem arc_iff (e : A) : arc x = some e ↔ proj x = some (.inl e) := by
  rcases x with a|a|i <;> simp [arc,proj]

theorem arc_block (R : Rotation u v o) (t : I → V) (e : A) :
    Block (loc u v t (f := f) (d := d)) (order o) (u e) (fun z => arc z = some e) := by
  intro a b z ha hb hz hbet
  rw [arc_iff] at ha hb ⊢
  have hl : loc u v t a = u e := same ha
  have he := constant R (ha.trans hb.symm) (hl.trans hz.symm) hbet
  exact he.symm.trans ha

theorem stop_block (R : Rotation u v o) (t : I → V) (w : V) :
    Block (loc u v t (f := f) (d := d)) (order o) w
      (fun z => loc u v t z = w ∧ mate z = z) := by
  intro a b z ha hb hz hbet
  have hn := (stop_iff _).mp ha.2
  have he := constant R (hn.trans ((stop_iff _).mp hb.2).symm) (ha.1.trans hz.symm) hbet
  exact ⟨hz,(stop_iff _).mpr (he.symm.trans hn)⟩


end Lane
end Msverify.Planar

