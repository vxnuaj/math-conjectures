import EditExpectation
import JoinLaw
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

theorem within {y : Vec (h*m)} (hz : z ∈ boxFiber (marginMatrix h m) l u b)
    (hy : y ∈ around z) : y ∈ Icc l u :=
  inBoxOfNear hz.1 fun i => ⟨(mem_Icc.mp hy).1 i,(mem_Icc.mp hy).2 i⟩

theorem pairStep {x y : Vec (h*m)} (hx : x ∈ around z) (hy : y ∈ around z) (i) :
    -1 ≤ (x-y) i ∧ (x-y) i ≤ 1 := by
  have x1 : ⌊z i⌋ ≤ x i := (mem_Icc.mp hx).1 i
  have x2 : x i ≤ ⌈z i⌉ := (mem_Icc.mp hx).2 i
  have y1 : ⌊z i⌋ ≤ y i := (mem_Icc.mp hy).1 i
  have y2 : y i ≤ ⌈z i⌉ := (mem_Icc.mp hy).2 i
  rw [Pi.sub_apply]
  have := Int.ceil_le_floor_add_one (z i)
  omega

theorem assembleAt (hz : z ∈ boxFiber (marginMatrix h m) l u b) (hc : Cuts S w)
    (hp : Matching z S w A p L) (d : Controlled z b A p D E) :
    ∃ q, Leaf (outcomes l u b) q z S w L E := by
  have rc (x) (hx : x ∈ A) (n : p x ≠ 0) := sample hp.law d hx n
  choose! r hr marg eq using rc
  let U := outcomes l u b
  let q := joinLaw A p (table z) (around z) r
  have close (x) (hx : x ∈ A) (n : p x ≠ 0) : table z x ∈ around z :=
    mem_Icc.mpr ⟨fun i => (colNear hc (optionsOn hp hx n) i).1,
      fun i => (colNear hc (optionsOn hp hx n) i).2⟩
  have h : Joins A p (table z) (around z) r U := by
    refine ⟨hp.law,hr,fun x hx nx y hy ny => ?_⟩
    exact mem_product.mpr ⟨within hz (close x hx nx),
      mem_filter.mpr ⟨within hz hy,Classical.byContradiction fun e => ny (marg x hx nx y e)⟩⟩
  refine ⟨q,h.result,preliminary hc hp h.result h.first,?_,?_,⟨?_,?_⟩,
    preliminaryEntropy hc hp h.result h.first⟩
  · funext i
    have e := h.sum (fun y => (y.2 i:ℝ))
    rw [expected,sum_congr rfl (fun x (_ : x ∈ outcomes l u b) => mul_comm (q x) _)]
    refine e.trans (Eq.trans ?_ (fractionalMean hp.law d i))
    apply sum_congr rfl
    intro x hx
    by_cases nx : p x = 0
    · simp [nx]
    rw [mul_comm]
    exact congrArg (· * p x) (congrFun (eq x hx nx) i)
  · intro y _ ny i
    obtain ⟨x,_,_,t,ht,_,rfl⟩ := h.piece ny
    exact ⟨(mem_Icc.mp ht).1 i,(mem_Icc.mp ht).2 i⟩
  · intro y _ ny
    obtain ⟨x,hx,nx,t,ht,_,rfl⟩ := h.piece ny
    exact pairStep (close x hx nx) ht
  · refine (h.sum changed).le.trans (le_trans (le_of_eq ?_) d.cost)
    apply sum_congr rfl
    intro x hx
    by_cases nx : p x = 0
    · simp [nx]
    have box : D x ∈ Set.Icc 0 1 := ⟨d.box.1 x,d.box.2 x⟩
    exact congrArg (p x * ·) (expectedChanges z box (hr x hx nx) (eq x hx nx))

theorem assemble (hz : z ∈ boxFiber (marginMatrix h m) l u b) (hc : Cuts S w)
    (hp : Matching z S w A p L) (d : Correct z b A p D) :
    ∃ q, Leaf (outcomes l u b) q z S w L (changes h) :=
  assembleAt hz hc hp d

theorem heightProcedure (hh : 0 < h) (mp : 0 < m) :
    Procedure h m (load h m) (changes h) := by
  intro l u b z hz S w hc av
  obtain ⟨A,p,D,hp,d⟩ := corrected hh mp hz hc av
  exact assemble hz hc hp d
end Mass.Tables
