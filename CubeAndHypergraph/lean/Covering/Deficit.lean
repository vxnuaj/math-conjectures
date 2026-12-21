import Covering.Projection
import Covering.IntegerGap

/-! The one-hit deficits of consecutive powers. -/
open Finset Filter Topology
noncomputable section
namespace Covers.Product
open Classical Lower
variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J] (G : J → Finset W)

def first (d : ℕ) : (Fin (d+1) × W) ↪ W ⊕ (Fin d × W) where
  toFun x := Fin.cases (Sum.inl x.2) (fun i => Sum.inr (i,x.2)) x.1
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp

omit [Fintype W] [Nonempty J] in
lemma first_split (d : ℕ) :
    splits (family (factors G (d+1))) G (family (factors G d)) (first d) := by
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  let z := fun i : Fin d => t i.succ
  refine ⟨t 0,tag (factors G d) z, mem_image_of_mem _ (mem_univ _),?_⟩
  rw [tag_map,lab,Fin.sum_univ_succ, combine,tag_map,lab]
  congr 1

variable (inj : Function.Injective G) {r : ℕ} (rank : ∀ j, (G j).card = r)
include inj rank
theorem power_projection {d t u : ℕ}
    (ht : t ≤ Fintype.card J^(d+1)) (hu : u ≤ Fintype.card J^d)
    (high : (u-1)*Fintype.card J < t) :
    delta (factors G d) (d*r) u ≤
      unionCost (homNumber G) (delta (factors G (d+1)) ((d+1)*r) t) := by
  have size (k) : (family (factors G k)).card = Fintype.card J^k := by
    rw [family_size (factors G k) (fun _ => inj), Fintype.card_fun,Fintype.card_fin]
  have R (k) : uniform (factors G k) (k*r) := by
    simpa using uniform_sum (factors G k) (fun _ => r) (fun _ j => rank j)
  exact projection _ G _ _ (first_split G d) (uniform_family _ (R _))
    (by rw [size]; exact ht) rank (uniform_family _ (R _)) (by rw [size]; exact hu) high

def powerDeficit (r d : ℕ) := delta (factors G d) (d*r) 1
def multiplier (r d : ℕ) := (homNumber G:ℝ)^d * powerDeficit G r d

lemma powerDeficit_pos (d : ℕ) : 0 < powerDeficit G r d := by
  have R : uniform (factors G d) (d*r) := by
    simpa using uniform_sum (factors G d) (fun _ => r) (fun _ j => rank j)
  exact delta_pos (factors G d) (fun _ => inj) R Nat.zero_lt_one Fintype.card_pos

theorem projection_step (d : ℕ) :
    powerDeficit G r d ≤ (homNumber G:ℝ) * powerDeficit G r (d+1) -
      ((homNumber G:ℝ)-1)*(powerDeficit G r (d+1))^2 :=
  power_projection G inj rank (t := 1) (u := 1) (Nat.pow_pos Fintype.card_pos)
    (Nat.pow_pos Fintype.card_pos) (by simp)

theorem strict_multiplier (h : 1 < homNumber G) : StrictMono (multiplier G r) := by
  apply strictMono_nat_of_lt_succ
  intro d
  have H : (1:ℝ) < homNumber G := by exact_mod_cast h
  have hd := powerDeficit_pos G inj rank (d+1)
  have hs := (projection_step G inj rank d).trans_lt
    (sub_lt_self _ (mul_pos (sub_pos.mpr H) (pow_pos hd _)))
  unfold multiplier
  rw [pow_succ,mul_assoc]
  exact mul_lt_mul_of_pos_left hs (by positivity)

lemma deficit_zero : powerDeficit G r 0 = 1 := by
  have R : uniform (factors G 0) (0*r) := by
    simpa using uniform_sum (factors G 0) (fun _ => r) (fun _ j => rank j)
  have b := (eff_mem (factors G 0) (t := 1) (fun _ => inj) R Nat.zero_lt_one Fintype.card_pos).2
  have pp := powerDeficit_pos G inj rank 0
  unfold powerDeficit at pp
  rw [efficiency,div_le_iff₀ pp,one_mul,Fintype.card_fun,
    Fintype.card_fin,pow_zero,Nat.cast_one,div_one] at b
  exact le_antisymm (density_one ..) b

lemma multiplier_pos (d : ℕ) : 0 < multiplier G r d :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (hom_pos G)) _) (powerDeficit_pos G inj rank d)

theorem first_cost (h : 1 < homNumber G) :
    1/(multiplier G r 1) ≤ 1-1/(homNumber G:ℝ) := by
  have H : (2:ℝ) ≤ homNumber G := by exact_mod_cast h
  have b := projection_step G inj rank 0
  rw [deficit_zero G inj rank] at b
  have hi : 1 ≤ ((homNumber G:ℝ)-1)*powerDeficit G r 1 := by
    by_contra! bad
    have p := powerDeficit_pos G inj rank 1
    have q : powerDeficit G r 1 < 1 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr q) (sub_pos.mpr bad)]
  have pp := powerDeficit_pos G inj rank 1
  rw [multiplier,pow_one]
  field_simp
  linarith

omit inj rank in
lemma reciprocal_step {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 1 < a)
    (h : x ≤ a*y - (a-1)*y^2) (d : ℕ) :
    1/(a^(d+1)*y) ≤ 1/(a^d*x) - 1/a^(d+1) + 1/a^(d+2) := by
  have c : 1/(a*y) ≤ 1/x - 1/a + 1/a^2 := by
    have p : x ≤ a*y := h.trans (sub_le_self _ (by have := sub_pos.mpr ha; positivity))
    have b := mul_le_mul_of_nonneg_left p (mul_nonneg (sub_nonneg.mpr ha.le) hy.le)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ a by linarith)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 1/a^d)) _)
  · exact le_of_eq (by rw [pow_succ]; ring)
  · exact le_of_eq (by rw [pow_succ,pow_add]; ring)

/-- A telescoped improvement to the one-hit lower constant. -/
theorem reciprocal_bound (h : 1 < homNumber G) {d : ℕ} (hd : 1 ≤ d) :
    1/multiplier G r d ≤ 1-1/(homNumber G:ℝ)-1/(homNumber G:ℝ)^2 +
      1/(homNumber G:ℝ)^(d+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    rw [sub_add_cancel]
    exact first_cost G inj rank h
  | succ d _ ih =>
    have he := reciprocal_step (powerDeficit_pos G inj rank d) (powerDeficit_pos G inj rank (d+1))
      (by exact_mod_cast h : (1:ℝ) < homNumber G) (projection_step G inj rank d) d
    unfold multiplier at *
    linarith

theorem bound_limit (h : 1 < homNumber G) {U : ℝ} (hu : ∀ d, multiplier G r d ≤ U) :
    1/U ≤ 1-1/(homNumber G:ℝ)-1/(homNumber G:ℝ)^2 := by
  let c := 1-1/(homNumber G:ℝ)-1/(homNumber G:ℝ)^2
  have he : Tendsto (fun d : ℕ => c+1/(homNumber G:ℝ)^(d+1)) atTop (𝓝 c) := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast h : (1:ℝ) < homNumber G)
    have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (hp.comp (tendsto_add_atTop_nat 1))
    simpa using ht.const_add c
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact (one_div_le_one_div_of_le (multiplier_pos G inj rank d) (hu d)).trans
    (reciprocal_bound G inj rank h hd)
end Covers.Product
