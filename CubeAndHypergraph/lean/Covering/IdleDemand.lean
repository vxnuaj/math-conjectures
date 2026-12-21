import Covering.IdleWidth

/-! The short sample uses all admissible fillings. The long sample
uses only fillings for which every free position is active. -/
open Finset Classical
noncomputable section
namespace Cube.Idle

variable {q d l r t : ℕ} [NeZero q] {g : Bool}

def primary (q d l t r : ℕ) := (1+3*err r)*target r d t / number q d l
def secondary (q d l t r : ℕ) := (1+err r)*d*target r d t / cap q d l

omit [NeZero q] in
lemma supply_condition (hr : 64 ≤ r) (hg : g = true → r*d^2 ≤ q) :
    g = true → 4*d ≤ q := by
  intro h
  apply le_trans _ (hg h)
  exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) _)

omit [NeZero q] in
lemma cap_pos (hq : 16 ≤ q) (hl : l ≤ d) : 0 < cap q d l := by
  unfold cap number
  have h : 0 < q/4 := by omega
  exact Nat.mul_pos (Nat.choose_pos hl) (by positivity)

theorem first (I : Type) [Fintype I] [DecidableEq I]
    (hr : 64 ≤ r) (hd : r ≤ d) (hz : digits q ≤ d)
    (hl : l ≤ d) (hg : g = true → r*d^2 ≤ q) (ht : t ≤ cap q d l) :
    demand I q d l t (width q d (r*d) (5*d)) (reserve q d) g false
      (err r) (primary q d l t r) := by
  have he := err_pos hr
  have heu := err_low hr
  have hX : 0 ≤ target r d t := by unfold target; positivity
  have hn : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hl)
  have hp : 0 ≤ primary q d l t r := by unfold primary; positivity
  refine ⟨hp,he,?_⟩
  intro D x hD
  have ha := idle_count (l:=l) (D:=D) (by rw [hD]; exact supply_condition hr hg) x
  rw [hD] at ha
  refine ⟨ht.trans ha,(ht.trans ha).trans (card_le_card ?_),?_⟩
  · exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,by simp⟩
  have hc := all_count g D x l
  rw [hD] at hc
  have hm : (1-err r)*number q d l ≤ ((requests g false D x l).card:ℝ) := by
    apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr hc)
    rw [number,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (portion hr hg) (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hp)
  have hw := width_pay hr (a:=1) le_rfl (show 
    width q d (r*d) (5*d) + reserve q d ≤ 2*r*d^2*1 by simpa using small_width hr hd hz) t
  apply hw.trans
  rw [primary,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hn.ne',Nat.cast_one,mul_one]
  exact (mul_le_mul_of_nonneg_right (show 1+err r ≤ (1+3*err r)*(1-err r)
    from by nlinarith) hX).trans_eq (by ring)

theorem second (I : Type) [Fintype I] [DecidableEq I]
    (hr : 64 ≤ r) (hd : r ≤ d) (hq : 16 ≤ q) (hz : digits q ≤ d)
    (hl : l ≤ d) (hg : g = true → r*d^2 ≤ q) (ht : t ≤ cap q d l) :
    demand I q d l t (width q d (r*d) (reserve q d)) (reserve q d) g true
      (err r) (secondary q d l t r) := by
  have he := err_pos hr
  have hp : 0 ≤ secondary q d l t r := by unfold secondary target; positivity
  refine ⟨hp,he,?_⟩
  intro D x hD
  have hg' : g = true → 4*D.card ≤ q := by rw [hD]; exact supply_condition hr hg
  have ha := idle_count (l:=l) hg' x
  have hb := busy_count (l:=l) hq hg' x
  rw [hD] at ha hb
  refine ⟨ht.trans ha,ht.trans hb,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr hb) hp)
  rw [secondary,div_mul_cancel₀ _ (Nat.cast_pos.mpr (cap_pos hq hl)).ne']
  exact width_pay hr (by omega) (large_width hr hd hz) _

end Cube.Idle
