/- Induction over all interfaces and passage from arbitrary routings. -/
import Msverify.EstablishedBounds.UnboundedLocal

namespace Msverify.Unbounded
open EstablishedBounds

variable {n : ℕ}

theorem forced_price {y : Arc n → ℤ}
    (hh : ∀ w, div (tail n) (head n) y w = intMultiflowBalance none sink (qty (D n)) w)
    (chunks : ∀ a, Chunk (D n) (y a))
    (box : ∀ a, ref n a - D n ≤ y a ∧ y a ≤ ref n a + D n) :
    y (.inl 22) = D n := by
  obtain ⟨p,m,t⟩ := (balance _ _).mpr hh
  rcases start (minD n) p
      ⟨fun e => chunks (.inl e), fun e => box (.inl e)⟩ with paid|bad
  · exact paid
  have all (j : Fin (n+1)) : prev y j = forced (D n) := by
    induction j using Fin.induction with
    | zero => rw [prev_zero,bad]
    | succ i ih =>
      have r := m i
      rw [ih] at r
      rw [prev_succ]
      exact step (minD n) (range_gap i) r
        ⟨fun e => chunks (.inr (.inl (i,e))), fun e => box (.inr (.inl (i,e)))⟩
  rw [all] at t
  exact (finish (minD n) t
    ⟨fun e => chunks (.inr (.inr e)), fun e => box (.inr (.inr e))⟩).elim

def whole (p : Routes n) : Arc n → ℤ := intRoutingLoad _ _ (qty (D n)) p

theorem cast_whole (p : Routes n) (a : Arc n) : (whole p a : ℝ) = load p a :=
  cast_intRoutingLoad _ _ _ p a

theorem whole_balance (p : Routes n) (w : Node n) :
    div (tail n) (head n) (whole p) w = intMultiflowBalance none sink (qty (D n)) w := by
  apply Int.cast_injective (α:=ℝ)
  rw [← div_intCast,cast_balance]
  simp_rw [cast_whole]
  exact div_routingLoad _ _ _ p w

theorem chunk_of_path (p : Routes n) (a : Arc n) : Chunk (D n) (whole p a) := by
  have hd := minD n
  simp only [whole,intRoutingLoad,Fin.sum_univ_four]
  rcases (p 0).flow_eq_zero_or_one a with e0|e0 <;>
    rcases (p 1).flow_eq_zero_or_one a with e1|e1 <;>
    rcases (p 2).flow_eq_zero_or_one a with e2|e2 <;>
    rcases (p 3).flow_eq_zero_or_one a with e3|e3 <;>
    simp [qty,e0,e1,e2,e3] <;> constructor <;> omega

theorem full_price (p : Routes n)
    (good : ∀ a, |load p a - x n a| ≤ C1.largest (demand n)) :
    cost price (load p) = (n:ℝ) + 21 := by
  have bound (a) : ref n a - D n ≤ whole p a ∧ whole p a ≤ ref n a + D n := by
    have h := good a
    rw [largest,← cast_whole,x,abs_le] at h
    have h' : (ref n a : ℝ) - D n ≤ whole p a ∧ (whole p a : ℝ) ≤ ref n a + D n :=
      by constructor <;> linarith
    exact_mod_cast h'
  rw [paid,← cast_whole,forced_price (whole_balance p) (chunk_of_path p) bound,D]
  push_cast
  rfl

end Msverify.Unbounded
