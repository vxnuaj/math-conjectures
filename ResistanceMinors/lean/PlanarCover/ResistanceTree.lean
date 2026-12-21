module
public import PlanarCover.ResistanceWalk

/-! Diameter and hitting estimates for the bundled trees used in the
walk converse. The internal vertices need not belong to the tree of hubs. -/
@[expose] public section
noncomputable section
namespace Cover.Heap
open Finset Sum Law Voltage

variable {b k : ℕ}

lemma tree_sc (hk : 0 < k) : SimpleConnected (N b k) :=
  ⟨Links.loopless _ _,Links.symm _ _,connected hk⟩

lemma tree_card (hb : 0 < b) : 1 < Fintype.card (V b k) := by rw [size]; omega

lemma bundle_drop (i : Fin b) (j : Fin k) :
    resistance (N b k) (inl (child (i,j))) (inl (par (i,j))) ≤ 2/(k:ℝ) := by
  have hk : 0 < k := j.pos
  have ne : (inl (child (i,j)) : V b k) ≠ inl (par (i,j)) := by
    simpa using distinct (i,j)
  have e := lower_capacity (G := N b k) ne (K := k) (by
    intro f h r
    unfold E N
    rw [Links.sum_inc _ _ distinct (fun x y => (f x - f y)^2), Fintype.sum_prod_type]
    refine le_trans ?_ (single_le_sum (f := fun p : Fin b => ∑ j : Fin k,
      ((f (inl (child (p,j)))-f (inr (p,j)))^2+(f (inl (par (p,j)))-f (inr (p,j)))^2+
      ((f (inr (p,j))-f (inl (child (p,j))))^2 + (f (inr (p,j))-f (inl (par (p,j))))^2)))
      (by intros; exact sum_nonneg (by intros; positivity)) (mem_univ i))
    calc
      _ = ∑ _ : Fin k, (1:ℚ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun u _ => ?_
        have a : f (inl (child (i,u))) = 1 := h
        have t : f (inl (par (i,u))) = 0 := r
        rw [a,t]
        linarith only [sq_nonneg (2*f (inr (i,u))-1)])
  push_cast at e
  rw [resistance,← one_div,div_le_iff₀ (capacity_pos (tree_sc hk) ne)]
  field_simp
  linarith only [e]

lemma hub_bound (hb : 0 < b) (hk : 0 < k) (h : ℕ) (u : Hub b) (hu : u.val < 2^h) :
    resistance (N b k) (inl u) (inl 0) ≤ 2*(h:ℝ)/k := by
  induction h generalizing u with
  | zero =>
    rw [pow_zero] at hu
    have : u = 0 := Fin.ext (by change u.val = 0; omega)
    simp [this,resistance_self]
  | succ h ih =>
    by_cases r : u = 0
    · rw [r,resistance_self]; positivity
    have up : u.val ≠ 0 := fun t => r (Fin.ext t)
    let e : Link b k := (⟨u.val-1,by omega⟩,⟨0,hk⟩)
    have a : child e = u := Fin.ext (by simp [child,e];omega)
    have t : (par e).val < 2^h := by
      rw [pow_succ] at hu
      simp only [par,e]
      omega
    refine (resistance_triangle (tree_sc hk) (tree_card hb) _ (inl (par e)) _).trans ?_
    have d := bundle_drop e.1 e.2
    change resistance (N b k) (inl (child e)) (inl (par e)) ≤ _ at d
    rw [a] at d
    refine (add_le_add d (ih _ t)).trans ?_
    push_cast
    apply le_of_eq
    ring

lemma tree_radius (hb : 0 < b) (hk : 0 < k) (h : ℕ) (p : b < 2^h) (x : V b k) :
    resistance (N b k) x (inl 0) ≤ 1 + 2*(h:ℝ)/k := by
  cases x with
  | inl u => linarith only [hub_bound hb hk h u (by omega)]
  | inr e =>
    refine (resistance_triangle (tree_sc hk) (tree_card hb) _ (inl (child e)) _).trans
      (add_le_add ?_ (hub_bound hb hk h _ (by omega)))
    rw [symmetric_R (tree_sc hk) (tree_card hb)]
    refine (resistance_le_distance (tree_sc hk) (by simp)).trans ?_
    have x : distance (N b k) (inl (child e)) (inr e) ≤ 1 :=
      (Slabs.within (tree_sc hk)).mp
        (absorb _ 0 (center _ _ _) (show inl (child e) ∈ N b k (inr e) from mem_insert_self ..))
    exact_mod_cast x

theorem tree_diameter (hb : 0 < b) (hk : 0 < k) (h : ℕ) (p : b < 2^h) (x y : V b k) :
    resistance (N b k) x y ≤ 2 + 4*(h:ℝ)/k := by
  refine (resistance_triangle (tree_sc hk) (tree_card hb) _ (inl 0) _).trans ?_
  rw [symmetric_R (tree_sc hk) (tree_card hb) y (inl 0)]
  refine (add_le_add (tree_radius hb hk h p x) (tree_radius hb hk h p y)).trans (le_of_eq ?_)
  ring

lemma tree_vol : vol (N b k) = 4 * (b:ℝ) * k := by
  have e := volume_eq (b := b) (k := k)
  unfold volume at e
  unfold vol
  exact_mod_cast e

theorem tree_hit (hb : 0 < b) (hk : 0 < k) (h : ℕ) (p : b < 2^h) (x y : V b k) :
    H (N b k) y x ≤ 8*(2*(h:ℝ)+k)*b := by
  have e := commute_all (tree_sc hk) (tree_card hb) x y
  rw [tree_vol] at e
  have u := mul_le_mul_of_nonneg_left (tree_diameter hb hk h p x y)
    (by positivity : 0 ≤ 4*(b:ℝ)*k)
  have t : 4*(b:ℝ)*k*(2+4*(h:ℝ)/k) = 8*(2*(h:ℝ)+k)*b := by field_simp; ring
  linarith only [e,u,H_nn (tree_sc hk) x y,t]

theorem tree_cover (hb : 0 < b) (hk : 0 < k) (h p : ℕ) (d : b < 2^h)
    (n : b+1+b*k ≤ 2^p) (x : V b k) :
    Summable (tailProb (N b k) x) ∧
      expected (N b k) x ≤ 64*(2*(h:ℝ)+k)*b*(p+1) := by
  apply expectation
  intro t
  exact_mod_cast finite_bound hb hk h p d n t x

end Cover.Heap
end
