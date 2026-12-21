import MaskError
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}
variable {A : Finset (Labels h m)} {p : Labels h m → ℝ}

def columnTarget (z : Param (h*m)) (b : Vec (h+m)) (j : Fin m) : ℝ :=
  b (Fin.natAdd h j) - ∑ i : Fin h, (⌊z (cell i j)⌋:ℝ)

theorem maskMean (hc : Cuts S w) (av : prefixMeans S w z)
    (hp : Matching z S w A p L) (j : Fin m) (i : Fin h) :
    Repair.mean A p mask j i = z (cell i j) - ⌊z (cell i j)⌋ := by
  rw [← labelMean hc av]
  have q := sumLaw hp.law (slots hc z j) (hp.matchAt j) (fun a => (bit a i:ℝ))
  exact q.symm.trans (sum_congr rfl fun a _ => mul_comm _ _)

theorem maskColumns (hz : z ∈ boxFiber (marginMatrix h m) l u b)
    (hc : Cuts S w) (hp : Matching z S w A p L)
    (x) (hx : x ∈ A) (n : p x ≠ 0) (j : Fin m) :
    Repair.col (mask x) j = columnTarget z b j := by
  have eq := congrArg (Int.cast : ℤ → ℝ) (colExact hz hc (optionsOn hp hx n j))
  simp only [restore,columns,Int.cast_sum,Int.cast_add,Int.cast_natCast,sum_add_distrib] at eq
  rw [columnTarget,← eq,add_sub_cancel_left]
  rfl

def load (h m : ℕ) := Assignment.cost (2^h) (m+2^h)
def changes (h : ℕ) : ℝ := 2*h*((h:ℝ)-1)*((2:ℝ)^h-1)

theorem labelCard (h : ℕ) : Fintype.card (Label h) = 2^h := by simp [Label]

theorem initial (mp : 0 < m) (z : Param (h*m)) (hc : Cuts S w) :
    ∃ A p, Matching z S w A p (load h m) ∧
      Repair.error A p (Repair.goal A p mask) mask ≤ (h:ℝ)*((2:ℝ)^h-1) := by
  obtain ⟨A,p,hp,eq,e,dev⟩ := Dummy.discard (by simpa using mp) (slots hc z)
  rw [labelCard,Fintype.card_fin] at e
  have data : Matching z S w A p (load h m) := ⟨hp,eq,e⟩
  refine ⟨A,p,data,incidenceError hc data fun x hx => (dev x hx).trans ?_⟩
  have a := Dummy.extraSmall (slots hc z)
  rw [labelCard] at a
  have c : (Dummy.extra (probs z S w) : ℝ) + 1 ≤ (2:ℝ)^h := by exact_mod_cast a
  linarith

structure Controlled (z : Param (h*m)) (b : Vec (h+m)) (A : Finset (Labels h m))
    (p : Labels h m → ℝ) (D : Labels h m → Grid h m ℝ) (E : ℝ) : Prop where
  box : D ∈ Set.Icc 0 1
  cols : ∀ x j, Repair.col (D x) j = columnTarget z b j
  means : ∀ j i, Repair.mean A p D j i = z (cell i j) - ⌊z (cell i j)⌋
  rows : ∀ x i, Repair.row (D x) i =
    (b (Fin.castAdd m i):ℝ) - ∑ j : Fin m, (⌊z (cell i j)⌋:ℝ)
  cost : Repair.cost A p mask D ≤ E

abbrev Correct (z : Param (h*m)) (b : Vec (h+m)) (A : Finset (Labels h m))
    (p : Labels h m → ℝ) (D : Labels h m → Grid h m ℝ) :=
  Controlled z b A p D (changes h)

theorem correctFrom (hh : 0 < h) (hz : z ∈ boxFiber (marginMatrix h m) l u b)
    (hc : Cuts S w) (av : prefixMeans S w z) (hp : Matching z S w A p L)
    (dev : Repair.error A p (Repair.goal A p mask) mask ≤ E) :
    ∃ D, Controlled z b A p D (2*((h:ℝ)-1)*E) := by
  obtain ⟨D,box,c,mn,r,dist⟩ := Repair.repair (fun _ _ => hp.law.nn _) hp.law.norm
    (fun x _ _ => maskBounds x) (maskColumns hz hc hp)
  refine ⟨D,box,c,?_,?_,?_⟩
  · rw [mn]
    exact maskMean hc av hp
  · intro x i
    rw [r,Repair.goalEq,Repair.row]
    simp_rw [maskMean hc av hp,sum_sub_distrib,realRow hz]
  refine dist.trans ((mul_le_mul_of_nonneg_left dev ?_).trans (le_of_eq ?_))
  · rw [Repair.scale,Fintype.card_fin]
    have t : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    linarith
  rw [Repair.scale,Fintype.card_fin]

theorem corrected (hh : 0 < h) (mp : 0 < m) (hz : z ∈ boxFiber (marginMatrix h m) l u b)
    (hc : Cuts S w) (av : prefixMeans S w z) :
    ∃ A p D, Matching z S w A p (load h m) ∧ Correct z b A p D := by
  obtain ⟨A,p,hp,dev⟩ := initial mp z hc
  obtain ⟨D,d⟩ := correctFrom hh hz hc av hp dev
  refine ⟨A,p,D,hp,?_⟩
  unfold Correct
  rw [show changes h = 2*((h:ℝ)-1)*((h:ℝ)*((2:ℝ)^h-1)) by unfold changes; ring]
  exact d
end Mass.Tables
