import SelectedTransport
/-! Degenerate dimensions, then all rectangular tables. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
open Info
variable {h m : ℕ}
variable {α β : Type} [DecidableEq β] {B : Finset α} {p : α → ℝ} {f : α → β} {μ : β → ℝ}
  {X : α → Vec (h*m)} {l u : Vec (h*m)} {b : Vec (h+m)}

theorem thinUnique (e : h ≤ 1 ∨ m = 0) {K : Type} [AddCommMonoid K]
    {x y : Fin (h*m) → K}
    (a : ∀ j : Fin m, ∑ i : Fin h, x (cell i j) = ∑ i : Fin h, y (cell i j)) : x = y := by
  apply gridExt
  intro i j
  have mp := j.isLt
  have s (k : Fin h) : k = i := Fin.ext (by omega)
  have g := a j
  rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => (ne (s k)).elim),
    sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => (ne (s k)).elim)] at g
  exact g

theorem factorEmpty : Bits.factor 0 = 1 := by norm_num [Bits.factor,Bits.peak,Bits.mass]
theorem factorSingle : Bits.factor 1 = 1 := by norm_num [Bits.factor,Bits.peak,Bits.mass]

theorem treeExact (e : h ≤ 2 ∨ m ≤ 1) : treeLoss h m = 0 ∧ treeFactor h m = 1 := by
  suffices a : treeLoss h m = 0 from ⟨a,by rw [← treeExp,a,exp_zero]⟩
  rcases e with h|h
  · simp [treeLoss,Nat.sub_eq_zero_of_le h]
  interval_cases m <;> simp [treeLoss,factorEmpty,factorSingle]

theorem thinTransport (e : h ≤ 1 ∨ m = 0) (fx : fixes B f X)
    (inj : Hierarchy.separates B f X) (hp : Block.Valid B p f μ)
    (hm : expected B p X ∈ boxFiber (marginMatrix h m) l u b) :
    Counting.transport B f X (fiber (marginMatrix h m) (Icc l u) b) p (treeLoss h m) := by
  have d : fixed p f id := by
    intro x hx y hy eq
    have mem (x) (h : p x ≠ 0) : x ∈ B := by_contra fun a => h (hp.law.off _ a)
    apply inj x (mem x hx) y (mem y hy) eq
    apply thinUnique e
    intro j
    rw [← colSum,← colSum,fx x (mem x hx) y (mem y hy) eq]
  obtain ⟨y,hy⟩ := Mass.feasible (marginTU h m) hm
  have sy := (liftBox y).mpr hy
  have eq : expected B p X = liftV y := thinUnique e fun j =>
    (realCol hm j).trans (realCol sy j).symm
  have hq := Block.pointLaw hy
  refine ⟨_,hq,?_,?_⟩
  · have a (i) : Near (fiber (marginMatrix h m) (Icc l u) b) (Block.point y)
        (fun x => x i) (Block.mean B p (fun x => X x i)) := by
      change Near _ _ _ (expected B p X i)
      rw [eq]
      constructor
      · simp [Block.point,ite_mul,hy,liftV]
      intro x _ n
      by_cases k : y = x
      · subst x; simp [liftV]
      exact (n (if_neg k)).elim
    have o := Hierarchy.nearOrder (D := univ) (u := fun i x => X x i) (v := fun i y => y i)
      hp.law hq (fun i _ => a i)
    exact fun i => o i (mem_univ _)
  change Block.cond B p f - _ ≤ _
  rw [Block.defined hp.law d,(treeExact (h := h) (m := m) (by omega)).1,Block.pointEntropy,
    sub_zero]

theorem treeTransport (fx : fixes B f X) (inj : Hierarchy.separates B f X)
    (hp : Block.Valid B p f μ)
    (hm : ∀ r, Block.Valid B r f μ → expected B r X ∈ boxFiber (marginMatrix h m) l u b) :
    Counting.transport B f X (fiber (marginMatrix h m) (Icc l u) b) p (treeLoss h m) := by
  by_cases e : h ≤ 1 ∨ m = 0
  · exact thinTransport e fx inj hp (hm p hp)
  cases h with
  | zero => omega
  | succ h => exact Selected.fromTree (by omega) (by omega) fx inj hp hm

theorem treeBalance {p : Vec (h*m) → ℝ} (hp : OnSet (Icc l u) p)
    (hm : meanOutput (marginMatrix h m) (Icc l u) p b) :
    balanceAt (marginMatrix h m) (Icc l u) b p (treeLoss h m) := by
  apply fromTransport
  apply treeTransport (fun _ _ _ _ e => e) (fun _ _ _ _ _ e => e) (μ := push _ p _)
    ⟨hp,rfl⟩
  intro r hr
  have e : expected (Icc l u) r (fun x => x) = bary (Icc l u) r :=
    funext fun i => sum_congr rfl fun x _ => mul_comm _ _
  rw [e]
  exact baryMem hr.law (sameMean hm hr.demand)

end Mass.Tables
