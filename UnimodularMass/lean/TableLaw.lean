import TableEdits
import LawMaps
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info

def outcomes (l u : Vec (h*m)) (b : Vec (h+m)) :=
  Icc l u ×ˢ fiber (marginMatrix h m) (Icc l u) b

def prefixes (j : Fin m) (x : Vec (h*m)) := pre (columns x j)

def expected {α : Type} {n : ℕ} (B : Finset α) (p : α → ℝ) (X : α → Vec n) : Param n :=
  fun i => ∑ x ∈ B, p x * (X x i:ℝ)

def prefixMeans (S : Finset ℝ) (w : ℝ → ℝ) (z : Param (h*m)) :=
  ∀ j : Fin m, ∀ i, ∑ s ∈ S, w s * (bump s (pre (columns z j) i):ℝ) = pre (columns z j) i

/-- A preliminary table with the specified column laws and a final
table whose conditional cell means and nearest-integer support are exact. -/
structure Leaf (U : Finset (Pair (h*m))) (q : Pair (h*m) → ℝ)
    (z : Param (h*m)) (S : Finset ℝ) (w : ℝ → ℝ) (L E : ℝ) : Prop where
  law : OnSet U q
  cols : ∀ j : Fin m, push U q (fun x => columns x.1 j) = push S w (roundColumn (columns z j))
  means : expected U q Prod.snd = z
  near : ∀ x ∈ U, q x ≠ 0 → ∀ i, ⌊z i⌋ ≤ x.2 i ∧ x.2 i ≤ ⌈z i⌉
  edits : Budget U q E
  ent : (∑ j : Fin m, H U q (fun x => columns x.1 j)) ≤ H U q Prod.fst + L

def Procedure (h m : ℕ) (L E : ℝ) : Prop :=
  ∀ {l u : Vec (h*m)} {b : Vec (h+m)} {z : Param (h*m)},
    z ∈ boxFiber (marginMatrix h m) l u b → ∀ {S w}, Cuts S w → prefixMeans S w z →
    ∃ q, Leaf (outcomes l u b) q z S w L E

variable {α β : Type} [DecidableEq β] {B : Finset α} {X : α → Vec (h*m)}
  {p : α → ℝ} {S : Finset ℝ} {w : ℝ → ℝ} {q : Pair (h*m) → ℝ}
  {z : Param (h*m)} {U : Finset (Pair (h*m))} {L E : ℝ}

theorem preMean (B : Finset α) (p : α → ℝ) (X : α → Vec (h*m))
    (j : Fin m) (i : Fin (h+1)) :
    Block.mean B p (fun x => prefixes j (X x) i) = pre (columns (expected B p X) j) i := by
  simp only [Block.mean,prefixes,pre,columns,expected,Int.cast_sum,apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_zero,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases e : l.val < i.val <;> simp [e]

theorem leafPrefixes (hf : Cuts S w) (hq : Leaf U q z S w L E) (j : Fin m) :
    push U q (prefixes j ∘ Prod.fst) = push S w (fun s i => bump s (pre (columns z j) i)) := by
  change push U q (pre ∘ (fun x => columns x.1 j)) = _
  rw [pushSame hq.law (hq.cols j) pre]
  exact pushCongr fun s hs _ => roundedPrefix _ (hf.range s hs)

theorem prefixEnt (hq : OnSet U q) (j : Fin m) :
    H U q (prefixes j ∘ Prod.fst) = H U q (fun x => columns x.1 j) :=
  entEqOfPartition hq fun _ _ _ _ _ _ => preInj.eq_iff

def obey (B : Finset α) (X : α → Vec (h*m)) (U : Finset (Pair (h*m))) (E : ℝ)
    (p : α → ℝ) (q : Pair (h*m) → ℝ) : Prop :=
  Budget U q E ∧ ∀ i (g : ℝ → ℝ), ConvexOn ℝ Set.univ g →
    ∑ x ∈ U, g (x.2 i) * q x ≤ ∑ x ∈ B, g (X x i) * p x

theorem leafObey (hp : OnSet B p) (hq : Leaf U q (expected B p X) S w L E) :
    obey B X U E p q := by
  refine ⟨hq.edits,fun i g hg => ?_⟩
  obtain ⟨t,c,lo,hi⟩ := integerLower hg ⌊expected B p X i⌋
  have e (x) (hx : x ∈ U) : g (x.2 i)*q x = q x*(t*x.2 i+c) := by
    by_cases n : q x = 0
    · simp [n]
    have m := hq.near x hx n i
    rw [hi _ m.1 (m.2.trans (Int.ceil_le_floor_add_one _)),mul_comm]
  rw [sum_congr rfl e]
  have eq : (∑ x ∈ U, q x*(t*x.2 i+c)) = ∑ x ∈ B, p x*(t*X x i+c) := by
    have a := congrFun hq.means i
    unfold expected at a
    simp only [mul_add,sum_add_distrib,← sum_mul,hq.law.norm,hp.norm]
    simp_rw [mul_left_comm _ t,← mul_sum,a]
  rw [eq]
  exact sum_le_sum fun x _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (lo _) (hp.nn _)
end Mass.Tables
