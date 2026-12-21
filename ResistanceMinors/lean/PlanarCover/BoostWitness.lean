module
public import PlanarCover.BoostLayers
public import PlanarCover.OrderLimit
/-! The leading obstruction in the excluded-minor problem
strictly exceeds the one at fixed graph order. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands
open Finset Strip
variable {u k : ℕ}

theorem boosted (h : 4 ≤ u) (le : 2*(2*u)^3+2 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : W → Finset W),
      SimpleConnected H ∧ Excludes H (k+1) ∧ InFamily H k ∧
      ∃ x y, x ≠ y ∧ 2*u+3 ≤ distance H x y ∧ (2*(u:ℝ))^3/3 ≤ capacity H x y := by
  classical
  let j := 2*u+2
  let r := rank (j+1) (wide u)
  let V := Pts (j+1) (wide u)
  have hi (x : V) : r x ≤ j+1 := Nat.le_of_lt_succ x.1.isLt
  have lo (i : ℕ) (l : i ≤ j+1) : (part r i).Nonempty :=
    card_pos.mp ((wide_pos h i).trans_eq (width (j+1) (wide u) i l).symm)
  obtain ⟨a,ha⟩ := card_eq_one.mp
    ((width (j+1) (wide u) 0 (by omega)).trans (wide_out u).1)
  obtain ⟨b,hb⟩ := card_eq_one.mp
    ((width (j+1) (wide u) (j+1) le_rfl).trans (wide_out u).2)
  have sc : SimpleConnected (joins r) := simple r lo hi a ha
  have ra : r a = 0 := (member r 0 a).mp (by rw [ha]; exact mem_singleton_self _)
  have rb : r b = j+1 := (member r (j+1) b).mp (by rw [hb]; exact mem_singleton_self _)
  have jp : 1 < j := by unfold j; omega
  obtain ⟨edges,cost⟩ := end_edges jp ha hb
  have size : Fintype.card V ≤ k := (wide_order u).trans_le le
  have lip (x y) (t : y ∈ joins r x) : r x ≤ r y+1 := by rw [linked] at t;omega
  let K : ℚ := (2*(u:ℚ))^3/3
  let t := 4*(2*u)
  have test (f : V → ℚ) (fa : f a = 1) (fb : f b = 0) :
      2*K ≤ E (joins r) f +
        2*(c t-1)*(∑ x ∈ shoulders r j, (f x-f (pole r a b x))^2) := by
    rw [cost f]
    have l := priced_series hi (c_pos t) (by omega) (width (j+1) (wide u))
      (fun i _ => wide_pos h i) ha hb f K
    rw [fa,fb] at l
    have v := mul_le_mul_of_nonneg_left (wide_sum h) (sq_nonneg K)
    have p : 0 < u := by omega
    have eq : K^2*(3/(2*(u:ℚ))^3) = K := by unfold K; field_simp
    rw [eq] at v
    unfold j t at *
    linarith only [l,v]
  obtain ⟨W,fw,dc,H,z,w,inF,x,y,i,q,m⟩ :=
    strengthen sc lip (by omega : 2 ≤ k) size t _ _ edges a b ra (by omega) K test
  rw [rb] at q
  unfold K at m
  push_cast at m
  exact ⟨W,fw,dc,H,z,w,inF,x,y,i,q,m⟩

theorem boosted_bound (h : 4 ≤ u) (le : 2*(2*u)^3+2 ≤ k) :
    (2*(u:ℝ)+3)*(2*(u:ℝ))^3/3 ≤ optimum k := by
  obtain ⟨W,fw,dc,H,z,w,_,x,y,i,q,m⟩ := boosted h le
  have pos := capacity_pos z i
  have v := attained (by omega : 0 < k) H z w x y i
  rw [resistance,← div_eq_mul_inv,le_div_iff₀ pos] at v
  have d : 2*(u:ℝ)+3 ≤ distance H x y := by exact_mod_cast q
  linarith only [v,mul_le_mul_of_nonneg_right d pos.le,
    mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*(u:ℝ)+3)]

end Cover.Voltage.Bands
end
