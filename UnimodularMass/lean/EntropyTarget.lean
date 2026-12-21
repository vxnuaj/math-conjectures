import Theorem

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass
variable {n r : ℕ}

/-- Total probability on a specified finite set. All masses outside vanish. -/
structure OnSet {ι : Type} (s : Finset ι) (p : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  off : ∀ i, i ∉ s → p i = 0
  norm : ∑ i ∈ s, p i = 1

def Hfin {ι : Type} (s : Finset ι) (p : ι → ℝ) := ∑ i ∈ s, -p i * log (p i)

def pushed (A : Mat r n) (B : Finset (Vec n)) (p : Vec n → ℝ) (a : Vec r) :=
  ∑ x ∈ fiber A B a, p x

def Hcond (A : Mat r n) (B : Finset (Vec n)) (p : Vec n → ℝ) :=
  Hfin B p - Hfin (B.image A.mulVec) (pushed A B p)

def centralDim (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  Module.finrank ℝ (vectorSpan ℝ (boxFiber A l u b))

def meanOutput (A : Mat r n) (B : Finset (Vec n)) (p : Vec n → ℝ) (b : Vec r) : Prop :=
  ∀ j, ∑ x ∈ B, ((A *ᵥ x) j : ℝ) * p x = (b j : ℝ)

def boxOrder (B : Finset (Vec n)) (p q : Vec n → ℝ) : Prop :=
  ∀ (i : Fin n) (f : ℝ → ℝ), ConvexOn ℝ Set.univ f →
  ∑ x ∈ B, f (x i) * q x ≤ ∑ x ∈ B, f (x i) * p x

def balanceAt (A : Mat r n) (B : Finset (Vec n)) (b : Vec r)
    (p : Vec n → ℝ) (loss : ℝ) : Prop :=
  ∃ q, OnSet B q ∧ (∀ x, A *ᵥ x ≠ b → q x = 0) ∧
    boxOrder B p q ∧ Hcond A B p - loss ≤ Hfin B q

def rankCost (A : Mat r n) : ℝ := (liftA A).rank * log (2 * √constant)
def dimCost (A : Mat r n) (l u : Vec n) (b : Vec r) : ℝ :=
  centralDim A l u b * log (√(2*π*exp 1/3))

def DependentClaim : Prop :=
  ∀ (r n : ℕ) (A : Mat r n), A.IsTotallyUnimodular →
  ∀ (l u : Vec n) (b : Vec r) (p : Vec n → ℝ), OnSet (Icc l u) p →
    meanOutput A (Icc l u) p b →
    balanceAt A (Icc l u) b p (min (rankCost A) (dimCost A l u b))

theorem combineLosses {A : Mat r n} {B : Finset (Vec n)} {b : Vec r}
    {p : Vec n → ℝ} {a c : ℝ} (ha : balanceAt A B b p a) (hc : balanceAt A B b p c) :
    balanceAt A B b p (min a c) := by
  rcases min_choice a c with h|h <;> rwa [h]

theorem balanceMeans {B : Finset (Vec n)} {p q : Vec n → ℝ} (h : boxOrder B p q)
    (i : Fin n) : ∑ x ∈ B, (x i : ℝ) * q x = ∑ x ∈ B, (x i : ℝ) * p x := by
  have e := h i id (convexOn_id convex_univ)
  have g := h i (-id) (concaveOn_id convex_univ).neg
  simp only [Pi.neg_apply,id_eq,neg_mul,sum_neg_distrib,neg_le_neg_iff] at g
  exact le_antisymm e g

end Mass
