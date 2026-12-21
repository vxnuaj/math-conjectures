import Covering.RareCost

/-! Finite sparse-demand bounds for unrestricted and injective
fillings. The shift length scales with the central height b. -/
noncomputable section
namespace Cube.Rare
variable {I : Type} [DecidableEq I] [Fintype I]
    {q d b a l t r : ℕ} [NeZero q] {g : Bool}

theorem bound (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (ht : 0 < t) (hu : t ≤ d^3) (ha : a < q) (ha' : 2 ≤ a) (hb : g=true → b=0)
    (hs : supply I q d a b l t g (goal r q d l) (fallback r q d l)) :
    Idle.affords I q d l t g ((1+9*err r)*cost r q d b t / number q d l) := by
  have he := err_pos hr
  have hu' := err_low hr
  have hr' : 0 < r := by omega
  have hn := row_pos hd hr hl hq
  have hL : 0 < spanLen r b := by unfold spanLen; positivity
  apply (assemble hL ha ha' hb ht hs (can_short hr hd hq hl hu b)
    (can_long hr hd hq hl hu b)).mono
  have h : ((b+2:ℕ):ℝ) / spanLen r b = err r := by
    rw [spanLen,Nat.cast_mul,err]
    field_simp
  have hh : (b:ℝ) / spanLen r b ≤ err r := by
    rw [← h]
    gcongr; omega
  have hc := cost_nonneg r q d b t
  have hp : 0 ≤ pShort r q d l b t * number q d l := by unfold pShort; positivity
  rw [le_div_iff₀ hn,price,h,add_mul,add_mul,mul_assoc (1+_),mul_assoc (1+err r)]
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add_right hh 1) hp)
    (mul_le_mul_of_nonneg_left (long_cost hr hd hq hl b t) (by positivity)))
    (repair_cost hr hd q l b t)).trans
  rw [pShort,div_mul_cancel₀ _ hn.ne',← mul_assoc,← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hc

theorem ordinary (I : Type) [DecidableEq I] [Fintype I]
    (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 4 ≤ q) (hl : l ≤ 1)
    (ht : 0 < t) (hu : t ≤ d^3) :
    affordable I q d l t ((1+9*err r)*cost r q d (2*r*d/q) t / number q d l) :=
  (bound hr hd (by omega) hl ht hu (by omega) (le_refl 2) (by simp)
    (plain_stock I hr hd hq hl hu)).forget

theorem injective (I : Type) [DecidableEq I] [Fintype I]
    (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : d^3 ≤ q) (hl : l ≤ 1)
    (ht : 0 < t) (hu : t ≤ d^3) :
    Idle.affords I q d l t true ((1+9*err r)*cost r q d 0 t / number q d l) := by
  have : 4*d ≤ q := le_trans (by rw [pow_succ]; nlinarith) hq
  exact bound hr hd (by omega) hl ht hu (by omega) (by omega) (by simp)
    (coded_stock I hr hd hq hl hu)

end Cube.Rare
