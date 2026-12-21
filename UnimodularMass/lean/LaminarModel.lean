import LaminarCuts
/-! An integral particular solution and a representation of the integer
kernel by signed sums over a laminar family. The word at each point
is recovered from the point itself, so it can be used as an observation. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Laminar
open Hierarchy
variable {n r : ℕ} {A : Mat r n}
variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
variable {tag : I → K} {x : Vec n} {b : Vec r} {y : I → ℤ}

def neutral (tag : I → K) (y : I → ℤ) := ∀ k, read y (byLabel tag k) = 0

def orient {R : Type} [Neg R] (d : Bool) (x : R) : R := if d then -x else x

def moves (s : Fin n → Finset I) (d : Fin n → Bool) (y : I → ℤ) : Vec n :=
  fun i => orient (d i) (read y (s i))

structure Model (A : Mat r n) (tag : I → K) where
  back : Mat n r
  sets : Fin n → Finset I
  flip : Fin n → Bool
  lam : nested sets
  inner : ∀ y, neutral tag y → A *ᵥ moves sets flip y = 0
  inj : ∀ y, neutral tag y → ∀ z, neutral tag z → moves sets flip y = moves sets flip z → y = z
  full : ∀ x, ∃ y, neutral tag y ∧ x = back *ᵥ (A *ᵥ x) + moves sets flip y

namespace Model
variable (M : Model A tag)

def word (x : Vec n) := (M.full x).choose

def decode (b : Vec r) (y : I → ℤ) := M.back *ᵥ b + moves M.sets M.flip y

omit [DecidableEq I] [Fintype K] in
theorem zero (x : Vec n) : neutral tag (M.word x) := (M.full x).choose_spec.1

omit [DecidableEq I] [Fintype K] in
theorem recover (x : Vec n) : M.decode (A *ᵥ x) (M.word x) = x := (M.full x).choose_spec.2.symm

omit [DecidableEq I] in
theorem entire (x : Vec n) : read (M.word x) univ = 0 := by
  rw [show read _ _ = ∑ k, read (M.word x) (byLabel tag k) from
    (sum_fiberwise univ tag (M.word x)).symm]
  exact sum_eq_zero fun k _ => M.zero x k

omit [DecidableEq I] [Fintype K] in
theorem retract (x : Vec n) : A *ᵥ (M.back *ᵥ (A *ᵥ x)) = A *ᵥ x := by
  have e := congrArg A.mulVec (M.recover x)
  rwa [decode,mulVec_add,M.inner _ (M.zero _),add_zero] at e

omit [DecidableEq I] [Fintype K] in
theorem realize (hb : A *ᵥ (M.back *ᵥ b) = b) (hy : neutral tag y) :
    A *ᵥ M.decode b y = b ∧ M.word (M.decode b y) = y := by
  have e : A *ᵥ M.decode b y = b := by
    rw [decode,mulVec_add,M.inner _ hy,add_zero,hb]
  refine ⟨e,M.inj _ (M.zero _) _ hy ?_⟩
  have g := M.recover (M.decode b y)
  rw [e] at g
  exact add_left_cancel (a := M.back *ᵥ b) g

omit [DecidableEq I] [Fintype K] in
theorem separatesOn (B : Finset (Vec n)) : separates B A.mulVec M.word := by
  intro x _ z _ e h
  exact (M.recover x).symm.trans (by rw [e,h,M.recover])

end Model
end Mass.Laminar
