import BinaryGrids
noncomputable section
open Finset Real
namespace Mass.Tables.Binary
open Stable Assignment
variable {h m : ℕ} {y b : Vec (h+m)} {w : W h m} {z : Fin h → ℝ}

def positive (w : W h m) := ∀ r, 0 < w r 0 ∧ 0 < w r 1

theorem sites (hw : positive (h := h) (m := m) w) :
    ∀ r, Site (w r) ((0 : Vec (h*m)) r) ((1 : Vec (h*m)) r) := by
  intro r
  change Site (w r) 0 1
  refine ⟨fun i l u => ?_,fun i l u => by omega⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact (hw r).1
  exact (hw r).2

theorem colPos (hw : positive (h := h) (m := m) w) (j : Fin m) :
    ∀ i a, 0 < colW w j i a := by
  intro i a
  cases a
  · exact (hw _).1
  exact (hw _).2

theorem wtPos (hw : positive (h := h) (m := m) w) (x : Rows h m) : 0 < weightAll w x :=
  prod_pos fun j _ => prod_pos fun i _ => colPos hw j i _

theorem allStable (hw : positive (h := h) (m := m) w) (hy : point (h := h) (m := m) y) :
    stable (family (h := h) (m := m) y) d (weightAll w) := by
  intro z hz
  simp only [weightAll,Complex.ofReal_prod]
  unfold family d
  rw [product (words y) (fun _ => e) (fun j x => (↑(weight (colW w j) x):ℂ))]
  exact prod_ne_zero_iff.mpr fun j _ => layerStable (colPos hw j) (inhabited hy j) z hz

theorem evaluate (w : W h m) (y : Vec (h+m)) (z : Fin h → ℝ) :
    form (family (h := h) (m := m) y) d (weightAll w) z =
      ∏ j : Fin m, value (colW w j) z (y (Fin.natAdd h j)) :=
  product (words y) (fun _ => e) (fun j => weight (colW w j)) z

theorem valPos (hw : positive (h := h) (m := m) w) (hy : point (h := h) (m := m) y)
    (hz : ∀ i, 0 < z i) (j : Fin m) :
    0 < value (colW w j) z (y (Fin.natAdd h j)) :=
  (valueSite (colPos hw j) hz).pos _ (onCol hy j).1 (onCol hy j).2

theorem inputBound (hw : positive (h := h) (m := m) w) (hy : point (h := h) (m := m) y)
    (hz : ∀ i, 0 < z i) :
    log (count (marginMatrix h m) 0 1 w y) + log (powers (row y) z) ≤
      ∑ j : Fin m, log (value (colW w j) z (y (Fin.natAdd h j))) := by
  have a : 0 < powers (row (m := m) y) z := prod_pos fun i _ => pow_pos (hz i) _
  have c := Counting.countPos (sites hw) hy
  rw [← log_mul c.ne' a.ne',← log_prod (fun j _ => (valPos hw hy hz j).ne'),← evaluate]
  apply log_le_log (mul_pos c a)
  rw [identify w hy,sum_mul,form]
  refine le_trans (b := ∑ x ∈ family (h := h) (m := m) y with d x = row y,
      weightAll w x * powers (d x) z) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
    mul_nonneg (wtPos hw x).le (prod_nonneg fun i _ => pow_nonneg (hz i).le _)

variable {Y : Finset (Vec (h+m))} {p : Vec (h+m) → ℝ}

theorem rowAvg (ne : ∀ y ∈ Y, point (h := h) (m := m) y)
    (hb : point (h := h) (m := m) b)
    (mean : ∀ r, ∑ y ∈ Y, (y r:ℝ) * p y = (b r:ℝ)) (hz : ∀ i, 0 < z i) :
    ∑ y ∈ Y, log (powers (row (m := m) y) z) * p y = log (powers (row (m := m) b) z) := by
  have eq (y) (hy : point (h := h) (m := m) y) (i : Fin h) :
      (row (m := m) y i:ℝ) = (y (Fin.castAdd m i):ℝ) := by exact_mod_cast onRow hy i
  simp only [logPowers hz,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [eq _ hb,← mean,sum_mul]
  exact sum_congr rfl fun y hy => by rw [eq y (ne y hy),mul_right_comm]

theorem centralCap (hw : positive (h := h) (m := m) w)
    (pos : ∀ y ∈ Y, 0 < p y) (norm : ∑ y ∈ Y, p y = 1)
    (mean : ∀ r, ∑ y ∈ Y, (y r:ℝ) * p y = (b r:ℝ))
    (ne : ∀ y ∈ Y, point (h := h) (m := m) y) (hb : point (h := h) (m := m) b) :
    cap (family (h := h) (m := m) b) d (weightAll w) (row b)
      (exp (∑ y ∈ Y, log (count (marginMatrix h m) 0 1 w y) * p y)) := by
  intro z hz
  have a : 0 < powers (row (m := m) b) z := prod_pos fun i _ => pow_pos (hz i) _
  rw [evaluate,← log_le_log_iff (mul_pos (exp_pos _) a) (prod_pos fun j _ => valPos hw hb hz j),
    log_mul (exp_pos _).ne' a.ne',log_exp,log_prod (fun j _ => (valPos hw hb hz j).ne'),
    ← rowAvg ne hb mean hz,← sum_add_distrib]
  have e := sum_le_sum (s := Y) (fun y hy => mul_le_mul_of_nonneg_right
    (inputBound hw (ne y hy) hz) (pos y hy).le)
  simp only [add_mul,sum_mul] at e
  rw [sum_comm (s := Y) (t := univ)] at e
  refine e.trans (sum_le_sum fun j _ => ?_)
  exact concaveMean (t := fun y => y (Fin.natAdd h j)) pos norm (mean _)
    (fun y hy => onCol (ne y hy) j) (onCol hb j) (valueSite (colPos hw j) hz)
end Mass.Tables.Binary
