import AssignmentEntropy
import Subadditive
noncomputable section
open Finset Real
namespace Mass.Dummy
open Info
variable {J β : Type} [Fintype J] [Fintype β] {p : J → β → ℝ} {S : J → Finset β}

def mass (p : J → β → ℝ) (a : β) := ∑ j, p j a

def target (p : J → β → ℝ) (a : β) := ⌈mass p a⌉₊

def gap (p : J → β → ℝ) (a : β) := (target p a:ℝ) - mass p a

def extra (p : J → β → ℝ) := ∑ a, target p a - Fintype.card J

def dummy (p : J → β → ℝ) (a : β) := gap p a / (extra p:ℝ)

omit [Fintype β] in
theorem massPos (hp : ∀ j, OnSet (S j) (p j)) (a : β) : 0 ≤ mass p a :=
  sum_nonneg fun j _ => (hp j).nn _

theorem massSum (hp : ∀ j, OnSet (S j) (p j)) :
    ∑ a, mass p a = (Fintype.card J:ℝ) := by
  rw [show (∑ a, mass p a) = ∑ j, ∑ a, p j a from sum_comm]
  simp_rw [show ∀ j, ∑ a, p j a = 1 from fun j =>
    (lawOn (hp j) (fun a ha => False.elim (ha (mem_univ _)))).norm]
  simp

omit [Fintype β] in
theorem gapNN (p : J → β → ℝ) (a : β) : 0 ≤ gap p a :=
  sub_nonneg.mpr (Nat.le_ceil _)

theorem gapSum (hp : ∀ j, OnSet (S j) (p j)) :
    ∑ a, gap p a = (extra p:ℝ) := by
  have lb : Fintype.card J ≤ ∑ a, target p a := by
    have e := (massSum hp).ge.trans (sum_le_sum (s := univ) (fun a _ => Nat.le_ceil (mass p a)))
    unfold target
    exact_mod_cast e
  rw [extra,Nat.cast_sub lb,Nat.cast_sum,← massSum hp,← sum_sub_distrib]
  rfl

theorem extraSmall [Nonempty β] (hp : ∀ j, OnSet (S j) (p j)) :
    extra p < Fintype.card β := by
  have lt (a : β) (_ : a ∈ univ) : gap p a < 1 :=
    sub_lt_iff_lt_add'.mpr (Nat.ceil_lt_add_one (massPos hp a))
  have m := sum_lt_sum_of_nonempty univ_nonempty lt
  rw [gapSum hp,sum_const,card_univ,nsmul_eq_mul,mul_one] at m
  exact_mod_cast m

theorem fill (hp : ∀ j, OnSet (S j) (p j)) (a : β) :
    (extra p:ℝ)*dummy p a = gap p a := by
  by_cases e : extra p = 0
  · have b := (single_le_sum (s := univ) (fun a _ => gapNN p a) (mem_univ a)).trans_eq (gapSum hp)
    rw [e,Nat.cast_zero] at b ⊢
    exact (zero_mul _).trans (le_antisymm b (gapNN p a)).symm
  unfold dummy
  field_simp

theorem dummyLaw (hp : ∀ j, OnSet (S j) (p j)) (i : Fin (extra p)) :
    OnSet univ (dummy p) := by
  have pos : 0 < extra p := Fin.pos i
  refine ⟨fun a => div_nonneg (gapNN p _) (by positivity),by simp,?_⟩
  unfold dummy
  rw [← sum_div,gapSum hp,div_self (by positivity)]

abbrev Slots (p : J → β → ℝ) := J ⊕ Fin (extra p)

def domain (S : J → Finset β) (p : J → β → ℝ) : Slots p → Finset β :=
  Sum.elim S (fun _ => univ)

def laws (p : J → β → ℝ) : Slots p → β → ℝ :=
  Sum.elim p (fun _ => dummy p)

theorem augmented (hp : ∀ j, OnSet (S j) (p j)) (i : Slots p) :
    OnSet (domain S p i) (laws p i) := by
  cases i with
  | inl j => exact hp j
  | inr j => exact dummyLaw hp j

theorem total (hp : ∀ j, OnSet (S j) (p j)) (a : β) :
    mass (laws p) a = (target p a:ℝ) := by
  rw [mass,Fintype.sum_sum_type]
  simp only [laws,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    fill hp,gap,mass]
  ring
end Mass.Dummy
