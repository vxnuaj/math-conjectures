import ForkDual
/-! Exact means eliminate every extra upper state at an integral node. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ} {q : Finset I → ℝ}

omit [Fintype I] in
theorem decodeInj (z : I → ℝ) : Function.Injective (decode z) := by
  intro X Y e
  ext i
  have a := congrFun e i
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp_all [decode,bit]

theorem leafMean (hq : OnSet (assigned tag z d F) q)
    (e : ∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i) (i : I) :
    ∑ X ∈ assigned tag z d F, q X * (decode z X i:ℝ) = z i := by
  have a := sumLaw hq (bernLaw z i) (e i) (fun b => (b:ℝ))
  simp only [decode,Int.cast_add,mul_add,sum_add_distrib,← sum_mul,hq.norm,one_mul,← a]
  simp [two,bern,frac]

theorem nodeMean (hq : OnSet (assigned tag z d F) q)
    (e : ∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i) (A : Finset I) :
    ∑ X ∈ assigned tag z d F, q X * (read (decode z X) A:ℝ) = value z A := by
  simp only [read,Int.cast_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => leafMean hq e i

theorem forceNear {α : Type} {B : Finset α} {p : α → ℝ} {f : α → ℤ} {u : ℝ}
    (hp : OnSet B p) (m : ∑ i ∈ B, p i * (f i:ℝ) = u)
    (h : ∀ i ∈ B, f i - ⌊u⌋ ∈ two) : Near B p f u := by
  refine ⟨m,?_⟩
  intro i hi nz
  have a := bounds.mp (h i hi)
  by_cases g : ⌊u⌋ < ⌈u⌉
  · omega
  have e : (⌊u⌋:ℝ) = u := le_antisymm (Int.floor_le _) ((Int.le_ceil _).trans
    (Int.cast_le.mpr (le_of_not_gt g)))
  have z : ∑ j ∈ B, p j * ((f j:ℝ) - ⌊u⌋) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,m,hp.norm,one_mul,e,sub_self]
  have s := (sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hp.nn j)
    (sub_nonneg.mpr (Int.cast_le.mpr (sub_nonneg.mp (bounds.mp (h j hj)).1))))).mp z i hi
  have u' := Int.cast_injective (sub_eq_zero.mp (mul_eq_zero.mp s |>.resolve_left nz))
  have k : ⌊u⌋ ≤ ⌈u⌉ := Int.cast_le.mp ((Int.floor_le _).trans (Int.le_ceil _))
  omega

theorem nodeNear (hq : OnSet (assigned tag z d F) q)
    (e : ∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i)
    (hA : A ∈ nodes univ F) :
    Near (assigned tag z d F) q (fun X => read (decode z X) A) (value z A) :=
  forceNear hq (nodeMean hq e A) fun _ hX => (mem_paths.mp (mem_filter.mp hX).1).2.2 A hA

end Mass.Hierarchy
