module
public import PlanarCover.ResistanceFacts
/-! Hitting times in the paper have the starting vertex first.
In H the arguments are target, then start. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Voltage
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

lemma commute_all (sc : SimpleConnected G) (n : 1 < Fintype.card V) (u v : V) :
    H G v u + H G u v = vol G * resistance G u v := by
  by_cases i : u = v
  · subst v; simp [H_zero sc,resistance_self]
  exact commute sc n i

def psi (G : V → Finset V) (v : V) := (∑ x, resistance G v x * (G x).card)/2

def kemenyMean (G : V → Finset V) := (∑ v, skew G v * (G v).card) / vol G

theorem skew_psi (sc : SimpleConnected G) (n : 1 < Fintype.card V) (v : V) :
    skew G v = 2*psi G v - kemenyMean G := by
  have p := vol_pos sc n
  have e := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun u _ => congrArg (· * ((G u).card:ℝ)) (commute_all sc n v u))
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,← kemeny sc n] at e
  unfold skew psi kemenyMean
  field_simp
  linarith only [e]

theorem tetali (sc : SimpleConnected G) (n : 1 < Fintype.card V) (u v : V) :
    H G v u = (vol G / 2)*resistance G u v + psi G v - psi G u := by
  linarith only [commute_all sc n u v,direction sc n v u,skew_psi sc n u,skew_psi sc n v]

theorem sum_psi (sc : SimpleConnected G) (n : 1 < Fintype.card V) (u : V) :
    ∑ v, psi G v * (G v).card = ∑ v, H G v u * (G v).card := by
  have e := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => congrArg (· * ((G v).card:ℝ)) (skew_psi sc n v))
  have i : kemenyMean G * vol G = ∑ v, skew G v * (G v).card :=
    div_mul_cancel₀ _ (vol_pos sc n).ne'
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at e
  rw [← kemeny sc n u]
  change kemenyMean G * (∑ v, ((G v).card:ℝ)) = _ at i
  linarith only [e,i]

theorem hit_triangle (sc : SimpleConnected G) (x y z : V) :
    H G z x ≤ H G y x + H G z y := by
  let f := fun u => H G y u + H G z y - H G z u
  have t : 0 ≤ f y := by simp [f,H_zero sc]
  have h := min_lap sc (v := y) t
  apply sub_nonneg.mp
  apply h
  intro u bad
  have uy : u ≠ y := by rintro rfl;exact bad.not_ge t
  have uz : u ≠ z := by
    rintro rfl
    unfold f at bad
    rw [H_zero sc] at bad
    linarith only [bad,H_nn sc y u,H_nn sc u y]
  have e : lap G f u = lap G (H G y) u - lap G (H G z) u := by
    simp only [lap,f,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [e,off sc uy,off sc uz,sub_self]

theorem resistance_triangle (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x y z : V) :
    resistance G x z ≤ resistance G x y + resistance G y z := by
  apply le_of_mul_le_mul_left _ (vol_pos sc n)
  rw [mul_add,← commute_all sc n,← commute_all sc n,← commute_all sc n]
  linarith only [hit_triangle sc x y z,hit_triangle sc z y x]

end Cover.Law
end
