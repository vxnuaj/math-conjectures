import Covering.Discount
import Mathlib.Algebra.Polynomial.BigOperators

/-! Realizing integer polynomial differences up to the common factor
2 - 2^z. Padding adds N singleton columns of every letter. -/
open Finset Real
noncomputable section
namespace Covers.Product.Column
open Classical Tilt

def value (P : Polynomial ℤ) (x : ℝ) := P.eval₂ (Int.castRingHom ℝ) x

lemma continuous_value (P : Polynomial ℤ) : Continuous (value P) := by
  unfold value
  simp_rw [Polynomial.eval₂_eq_sum_range]
  fun_prop

variable {C : Type} [DecidableEq C] [Fintype C] (P : C → Polynomial ℤ)

def domain := univ.biUnion fun c => (P c).support
def offset (k : ℕ) := ∑ c, |(P c).coeff k|
def copies (c : C) (k : ℕ) := ((P c).coeff k + offset P k).toNat
abbrev Index (N : ℕ) := (Σ c : C, Σ k : domain P, Fin (copies P c k)) ⊕ C × Fin N

variable (N : ℕ)
def degree : Index P N → ℕ := Sum.elim (fun j => j.2.1.val) (fun _ => 0)
def letter : Index P N → C := Sum.elim (fun j => j.1) Prod.fst

omit [DecidableEq C] in
lemma copies_eq (c : C) (k : ℕ) :
    (copies P c k : ℝ) = ((P c).coeff k : ℝ) + offset P k := by
  have h : |(P c).coeff k| ≤ offset P k :=
    single_le_sum (f := fun c => |(P c).coeff k|) (fun _ _ => abs_nonneg _) (mem_univ c)
  have hx := Int.toNat_of_nonneg (show 0 ≤ (P c).coeff k + offset P k from
    by linarith [neg_le_abs ((P c).coeff k)])
  unfold copies
  exact_mod_cast hx

omit [DecidableEq C] in
lemma eval_domain (c : C) (x : ℝ) :
    value (P c) x = ∑ k : domain P, ((P c).coeff k : ℝ) * x ^ k.val := by
  erw [value,Polynomial.eval₂_eq_sum,Polynomial.sum_def,
    sum_finset_coe (fun k => ((P c).coeff k : ℝ) * x^k)]
  simp only [Int.coe_castRingHom]
  apply sum_subset
  · exact fun k hk => mem_biUnion.mpr ⟨c,mem_univ _,hk⟩
  intro k _ hk
  simp [Polynomial.notMem_support_iff.mp hk]

lemma series_eq (c : C) (x : ℝ) :
    series (degree P N) (letter P N) c x =
      value (P c) x + (∑ k : domain P, (offset P k.val : ℝ) * x ^ k.val) + N := by
  rw [series,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,eval_domain]
  simp only [letter,degree,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · rw [sum_eq_single c]
    · simp only [Fintype.sum_sigma,if_true,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,copies_eq,add_mul,sum_add_distrib]
    · intro a _ h
      simp [h]
    · simp
  · rw [sum_eq_single c] <;> simp_all


structure Code (P : C → Polynomial ℤ) (N : ℕ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  e : I → ℕ
  L : I → C
  diff : ∀ c d x, series e L c x - series e L d x = value (P c) x - value (P d) x
  pad : C → Fin N → I
  distinct : ∀ c, Function.Injective (pad c)
  zero : ∀ c i, e (pad c i) = 0
  mark : ∀ c i, L (pad c i) = c

attribute [instance] Code.fin Code.dec

def encode : Code P N where
  I := Index P N
  e := degree P N
  L := letter P N
  diff := by intro c d x; rw [series_eq,series_eq]; ring
  pad c i := .inr (c,i)
  distinct := by intro c i j h; simpa using h
  zero := by intros; rfl
  mark := by intros; rfl

namespace Code
variable {P N} (D : Code P N)

def system := graph D.e D.L
def paint (c : C) := color D.e c

theorem realization (c d : C) (z : ℝ) :
    Z (logMultiplicity D.system (D.paint c)) z -
    Z (logMultiplicity D.system (D.paint d)) z =
      (2-X z) * (value (P d) (X z) - value (P c) (X z)) := by
  rw [system,paint,paint,difference,D.diff]

def witness (c : C) (i : Fin N) : Edge D.e C :=
  .inl (first D.e (D.pad c i),false)

omit [Fintype C] in
lemma witness_inj (c : C) : Function.Injective (D.witness c) := by
  intro i j h
  apply D.distinct c
  simpa [witness,(first_inj _).eq_iff] using h

lemma witness_log (c d : C) (i : Fin N) :
    logMultiplicity D.system (D.paint c) (D.witness d i) =
      if d = c then log 2 else 0 := by
  change log (counts D.system (D.paint c) (D.witness d i)) = _
  rw [system,paint,witness,key_card]
  by_cases h : d = c <;> simp [first,D.zero,D.mark,h]

end Code
end Covers.Product.Column
