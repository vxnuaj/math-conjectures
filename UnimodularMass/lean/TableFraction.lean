import CorrectedMasks
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}
variable {A : Finset (Labels h m)} {p : Labels h m → ℝ}
variable {D : Labels h m → Grid h m ℝ}

def low (z : Param (h*m)) : Vec (h*m) := fun r => ⌊z r⌋
def high (z : Param (h*m)) : Vec (h*m) := fun r => ⌈z r⌉
def around (z : Param (h*m)) := Icc (low z) (high z)

def fraction (z : Param (h*m)) (M : Grid h m ℝ) : Param (h*m) :=
  fun r => (⌊z r⌋:ℝ) + flatten M r

theorem fractionCell (z : Param (h*m)) (M : Grid h m ℝ) (i : Fin h) (j : Fin m) :
    fraction z M (cell i j) = (⌊z (cell i j)⌋:ℝ) + M j i := by rw [fraction,flatCell]

theorem fractionalMean (hp : OnSet A p) (d : Controlled z b A p D E) (r : Fin (h*m)) :
    ∑ x ∈ A, fraction z (D x) r*p x = z r := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective r
  change ∑ x ∈ A, fraction z (D x) (cell i j)*p x = _
  simp_rw [fractionCell,add_mul,sum_add_distrib,← mul_sum,hp.norm,mul_one]
  have e := d.means j i
  rw [Repair.mean,sum_congr rfl (fun x (_ : x ∈ A) => mul_comm (p x) _)] at e
  rw [e,add_sub_cancel]
  rfl

theorem fractionalBound (hp : OnSet A p) (d : Controlled z b A p D E)
    {x} (hx : x ∈ A) (nx : p x ≠ 0) (i : Fin h) (j : Fin m) :
    (⌊z (cell i j)⌋:ℝ) ≤ fraction z (D x) (cell i j) ∧
      fraction z (D x) (cell i j) ≤ (⌈z (cell i j)⌉:ℝ) := by
  rw [fractionCell]
  refine ⟨le_add_of_nonneg_right (d.box.1 x j i),?_⟩
  rcases (show ⌊z (cell i j)⌋ ≤ ⌈z (cell i j)⌉ from Int.floor_le_ceil _).eq_or_lt with e|e
  · have zero : z (cell i j) = (⌊z (cell i j)⌋:ℝ) :=
      le_antisymm (by rw [e]; exact Int.le_ceil _) (Int.floor_le _)
    have m : p x * D x j i ≤ z (cell i j) - ⌊z (cell i j)⌋ :=
      (single_le_sum (s := A) (fun y _ => mul_nonneg (hp.nn y) (d.box.1 y j i)) hx).trans_eq
        (d.means j i)
    have le := nonpos_of_mul_nonpos_right (m.trans (sub_nonpos.mpr zero.le)) ((hp.nn x).lt_of_ne nx.symm)
    rw [e]
    exact add_le_of_nonpos_right le
  · have c : (⌊z (cell i j)⌋:ℝ) + 1 ≤ ⌈z (cell i j)⌉ := by exact_mod_cast e
    exact (add_le_add_right (show D x j i ≤ 1 from d.box.2 x j i) _).trans c

theorem fractionalBox (hp : OnSet A p) (d : Controlled z b A p D E)
    {x} (hx : x ∈ A) (nx : p x ≠ 0) :
    fraction z (D x) ∈ boxFiber (marginMatrix h m) (low z) (high z) b := by
  have bounds (r : Fin (h*m)) :
      (low z r:ℝ) ≤ fraction z (D x) r ∧ fraction z (D x) r ≤ (high z r:ℝ) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective r
    exact fractionalBound hp d hx nx i j
  refine ⟨⟨fun r => (bounds r).1,fun r => (bounds r).2⟩,?_⟩
  change liftA (marginMatrix h m) *ᵥ fraction z (D x) = liftV b
  ext r
  rw [mulVec,dotProduct,sumCells]
  cases r using Fin.addCases with
  | left i =>
    have a := d.rows x i
    unfold Repair.row at a
    simp [liftA,liftV,rowEntry,ite_mul,fractionCell,sum_add_distrib,a]
  | right j =>
    rw [sum_comm]
    have a := d.cols x j
    unfold Repair.col columnTarget at a
    simp [liftA,liftV,colEntry,ite_mul,fractionCell,sum_add_distrib,a]

theorem sample (hp : OnSet A p) (d : Controlled z b A p D E)
    {x} (hx : x ∈ A) (nx : p x ≠ 0) :
    ∃ r, OnSet (around z) r ∧ (∀ y, marginMatrix h m *ᵥ y ≠ b → r y = 0) ∧
      bary (around z) r = fraction z (D x) := by
  obtain ⟨r,hr,hb,e,_⟩ := decomposition (boxOfTU (marginTU h m)) (fractionalBox hp d hx nx)
  exact ⟨r,hr,hb,e⟩
end Mass.Tables
