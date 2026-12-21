import LaminarMeans
/-! A signed integral shift commutes with nearest rounding. Apply it at a
terminal quantile history, before averaging over the histories. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Laminar
open Hierarchy
variable {n r : ℕ} {A : Mat r n}
variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
variable {tag : I → K} {x : Vec n} {b : Vec r} {y : I → ℤ}
open Info
variable {B : Finset (Vec n)} {p : Vec n → ℝ}

theorem shiftNear {z : ℝ} {a : ℤ} (e : ⌊z⌋ ≤ a ∧ a ≤ ⌈z⌉) (c : ℤ) (d : Bool) :
    ⌊(c:ℝ) + orient d z⌋ ≤ c + orient d a ∧ c + orient d a ≤ ⌈(c:ℝ) + orient d z⌉ := by
  cases d
  · simp only [orient,Bool.false_eq_true,if_false]
    rw [add_comm (c:ℝ),Int.floor_add_intCast,Int.ceil_add_intCast]; omega
  simpa [orient,sub_eq_add_neg] using Tables.Selected.complement e c

variable {F : Finset (Fork I)} {l u : Vec n} {Q : Vec n → ℝ}
namespace Model
variable (M : Model A tag)
omit [Fintype K]

theorem decodeNear (hm : meanOutput A B p b)
    (sub : ∀ i, M.sets i = ∅ ∨ M.sets i ∈ nodes univ F)
    (a : Legal tag 0 (avg B p M.word) F y) (i : Fin n) :
    ⌊bary B p i⌋ ≤ M.decode b y i ∧ M.decode b y i ≤ ⌈bary B p i⌉ := by
  rw [M.average hm]
  apply shiftNear
  rcases sub i with e|e
  · simp [e,value,Hierarchy.read]
  exact a.2 _ e

theorem allWords (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b)
    (sub : ∀ i, M.sets i = ∅ ∨ M.sets i ∈ nodes univ F) :
    covers (fiber A (Icc l u) b) M.word tag 0 (avg (Icc l u) p M.word) F := by
  intro y a
  obtain ⟨h,e⟩ := M.realize (M.target hm) a.1
  refine ⟨_,mem_filter.mpr ⟨?_,h⟩,e⟩
  have v := (baryMem hp hm).1
  exact mem_Icc.mpr ⟨fun i => (Int.le_floor.mpr (v.1 i)).trans (M.decodeNear hm sub a i).1,
    fun i => (M.decodeNear hm sub a i).2.trans (Int.ceil_le.mpr (v.2 i))⟩

theorem edges (h : meanOutput A B p b)
    (sub : ∀ i, M.sets i = ∅ ∨ M.sets i ∈ nodes univ F)
    (q : Matches (fiber A B b) Q M.word tag 0 (avg B p M.word) F) (i : Fin n) :
    Near (fiber A B b) Q (fun x => x i) (Block.mean B p (fun x => x i)) := by
  have e (x) (hx : x ∈ fiber A B b) : x i = M.decode b (M.word x) i := by
    rw [← (mem_filter.mp hx).2,M.recover]
  change Near _ _ _ (coordMean B p i)
  rw [meanCoord]
  constructor
  · have near : Near (fiber A B b) Q (fun x => read (M.word x) (M.sets i))
        (value (avg B p M.word) (M.sets i)) := by
      rcases sub i with m|m
      · rw [m]
        constructor <;> simp [Hierarchy.read,value]
      exact q.near _ m
    have mv : Block.mean (fiber A B b) Q (fun x => moves M.sets M.flip (M.word x) i) =
        orient (M.flip i) (value (avg B p M.word) (M.sets i)) :=
      (avgOrient _ _ _ _).trans (congrArg (orient (M.flip i)) near.mean)
    rw [M.average h,← mv,Block.mean,sum_congr (s₁ := fiber A B b) rfl
      (fun x hx => congrArg (fun k : ℤ => Q x * (k:ℝ)) (e x hx))]
    simp only [decode,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,← sum_mul,q.law.norm,one_mul]
  intro x hx nx
  rw [e x hx]
  exact M.decodeNear h sub (q.support x hx nx) i

end Model
end Mass.Laminar
