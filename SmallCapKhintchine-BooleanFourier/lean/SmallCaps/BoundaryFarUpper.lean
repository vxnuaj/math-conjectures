import SmallCaps.BoundaryFarLower

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem odd_boundary_upper (ht : Tendsto sₙ F atTop)
    (hh : ∀ᶠ i in F, yₙ i^2=sₙ i^10) (hc : 0 < c) :
    ∀ᶠ i in F, boundary true (yₙ i) ≤ (1+c)*(oddCost*sₙ i^4) := by
  have hb := oddRoot_pos
  have hl := round_floor ht hb
  have hu := toll_lim ht hl 1
  have hm := lever_lim ht hl
  have hx := (hu.const_mul (2/3)).add
    ((((hm.pow 2).const_mul 8).inv₀ (by positivity)))
  have hv : 2/3*((1:ℕ)*oddRoot^4)+(8*(oddRoot^3)^2)⁻¹=oddCost := by
    rw [oddCost]
    push_cast
    field_simp
    linarith only [oddRoot_pow]
  rw [hv] at hx
  have hz : oddCost < (1+c)*oddCost := by linarith only [mul_pos hc oddCost_pos]
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hh,floor_large ht hb 2,
    hx.eventually (gt_mem_nhds hz)] with i hs he hk hq
  have hp := boundary_spike hk true (yₙ i)
  simp only [if_true,he] at hp
  have hn : 0 < leverage ⌊oddRoot*sₙ i⌋₊ := by linarith only [(lever_bounds hk).2]
  apply hp.trans
  rw [← mul_assoc (1+c),← div_le_iff₀ (by positivity)]
  apply le_trans _ hq.le
  simp only [toll,Nat.cast_one,one_mul]
  exact le_of_eq (by field_simp)

theorem negative_boundary_upper (ht : Tendsto sₙ F atTop) (hc : 0 < c) :
    ∀ᶠ i in F, boundary false (-(sₙ i^8)) ≤ (1+c)*(evenCost*sₙ i^5) := by
  have hb := evenRoot_pos
  have hl := round_floor ht hb
  have hu := toll_lim ht hl 2
  have hm := lever_lim ht hl
  have hx := ((hu.div_atTop ht).const_mul (4/3)).add
    (((hu.pow 2).add_const 1).div (hm.const_mul 2) (by positivity))
  have hv : 4/3*0+(((2:ℕ)*evenRoot^4)^2+1)/(2*evenRoot^3)=evenCost := by
    rw [evenCost]
    push_cast
    field_simp
    linarith only [evenRoot_pow]
  rw [hv] at hx
  have hz : evenCost < (1+c)*evenCost := by linarith only [mul_pos hc evenCost_pos]
  filter_upwards [ht.eventually (eventually_gt_atTop 0),floor_large ht hb 2,
    hx.eventually (gt_mem_nhds hz)] with i hs hk hq
  have hp := boundary_pair hk false (-(sₙ i^8))
  simp only [Bool.false_eq_true,if_false,sub_neg_eq_add] at hp
  rw [abs_of_nonneg (by positivity : 0 ≤ (2*charge ⌊evenRoot*sₙ i⌋₊)^2+sₙ i^8)] at hp
  have hn : 0 < leverage ⌊evenRoot*sₙ i⌋₊ := by linarith only [(lever_bounds hk).2]
  apply hp.trans
  rw [← mul_assoc (1+c),← div_le_iff₀ (by positivity)]
  apply le_trans _ hq.le
  simp only [Pi.div_apply,toll,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

theorem positive_boundary_upper (ht : Tendsto sₙ F atTop) (hc : 0 < c) :
    ∀ᶠ i in F, boundary false (sₙ i^8) ≤ (1+c)*(4/3*sₙ i^4) := by
  have hl := ((tendsto_pow_atTop (by decide : 3≠0)).comp ht).eventually
    (eventually_ge_atTop ((2*twinRoot+1)*6/(c*(4/3))))
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (even_ripple zero_lt_one),
    hl] with i hs he hh
  have hb := twinRoot_pos
  rw [Function.comp_apply,div_le_iff₀ (by positivity)] at hh
  linarith only [he.2,mul_le_mul_of_nonneg_right hh hs.le,
    mul_le_mul_of_nonneg_left (residue_le (sₙ i^4))
      (show 0 ≤ (2*twinRoot+1)*sₙ i by positivity)]

end SmallCaps.Grid

