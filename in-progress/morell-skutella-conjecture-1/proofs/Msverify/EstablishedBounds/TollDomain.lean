/- Project each admissible local flow onto base loads, retaining both slopes. -/
import Msverify.EstablishedBounds.TollBlock

namespace Msverify.Toll
open Finset

def Starts (f : Fin 3 → Wire → ℤ) : Prop :=
  ∀ i (z : Place), z.val < 47 → div u v (f i) z = if z = 0 then 1 else 0

def conserved (y : Wire → ℤ) : Prop :=
  ∀ z : Place, z.val < 47 → net y z = if z = 0 then 136 else 0

variable {f : Fin 3 → Wire → ℤ} {k j : ℕ}

theorem internal (h : Starts f) : conserved (amount 0 f) := by
  intro z hz
  rw [← net_eq]
  have he : div u v (amount 0 f) z = ∑ i, w 0 i * div u v (f i) z := by
    simp only [div,amount,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
    congr 1 <;> exact sum_comm
  rw [he]
  simp_rw [fun i => h i z hz]
  rw [Fin.sum_univ_three]
  split <;> norm_num [w]
  decide

theorem output {y : Wire → ℤ} (h : conserved y) :
    y 70 + (y 26 + y 31 + y 56) + y 73 = 136 := by
  have divs (z : Place) : div u v y z =
      (if z = 0 then 136 else 0) - (if z = 47 then y 70 else 0) -
      (if z = 48 then y 26 + y 31 + y 56 else 0) -
      (if z = 49 then y 73 else 0) := by
    rw [net_eq]
    by_cases hz : z.val < 47
    · have hn : ∀ z : Place, z.val < 47 → z ≠ 47 ∧ z ≠ 48 ∧ z ≠ 49 := by decide
      obtain ⟨a,b,c⟩ := hn z hz
      rw [h _ hz,if_neg a,if_neg b,if_neg c]
      simp
    have cases : z = 47 ∨ z = 48 ∨ z = 49 := (by decide : ∀ z : Place, ¬z.val < 47 → z = 47 ∨ z = 48 ∨ z = 49) z hz
    rcases cases with rfl|rfl|rfl
    · rw [net,show atNode 47 = (∅,{70}) by decide]
      simp +decide
    · rw [net,show atNode 48 = (∅,{26,31,56}) by decide]
      simp +decide
      ring
    rw [net,show atNode 49 = (∅,{73}) by decide]
    simp +decide
  have total := sum_div_eq_zero u v y
  simp_rw [divs] at total
  simp [Finset.sum_sub_distrib] at total
  linarith

def mask (a b c : Bool) : Fin 3 → Unit → ℤ :=
  fun i _ => if (![a,b,c] i) then 1 else 0

def accepts (e : Wire) (y r : ℤ) : Prop :=
  (y - base e ≤ 49 ∨ r - more e < 1 ∨ r - prior e < 1) ∧
  (base e - y ≤ 49 ∨ more e - r < 1 ∨ prior e - r < 1)

instance (e y r) : Decidable (accepts e y r) := by unfold accepts; infer_instance

theorem allow (h : within (k+j) (x k j) f) (e : Wire) :
    accepts e (amount 0 f e) (number f e) := by
  have q := h e
  rw [expand,x,abs_le] at q
  push_cast at q
  have hk : 0 ≤ (k:ℤ) := by omega
  have hj : 0 ≤ (j:ℤ) := by omega
  unfold accepts
  constructor <;> by_contra! bad <;> nlinarith

theorem range_on (bits : bit f) (h : within (k+j) (x k j) f) (e : Wire)
    {T : List ℤ}
    (check : ∀ a b c : Bool, accepts e (amount 0 (mask a b c) ()) (number (mask a b c) ()) →
       amount 0 (mask a b c) () ∈ T) : amount 0 f e ∈ T := by
  have hm : ∃ a b c, ∀ i, mask a b c i () = f i e := by
    refine ⟨decide (f 0 e = 1),decide (f 1 e = 1),decide (f 2 e = 1),?_⟩
    intro i
    fin_cases i <;> simp [mask] <;> grind [bit]
  obtain ⟨a,b,c,m⟩ := hm
  have ha : amount 0 (mask a b c) () = amount 0 f e := by simp [amount,m]
  have hr : number (mask a b c) () = number f e := by simp [number,m]
  specialize check a b c
  rw [ha,hr] at check
  exact check (allow h _)

abbrev values : List ℤ := [0,38,49,87,98,136]
theorem choices (hb : bit f) (e : Wire) : amount 0 f e ∈ values := by
  rw [amount,Fin.sum_univ_three]
  rcases hb 0 e with h|h <;> rcases hb 1 e with i|i <;> rcases hb 2 e with l|l <;>
    simp [values,w,h,i,l]

theorem small_sum (hb : bit f) (h : within (k+j) (x k j) f) (a b : Wire)
    (ha : ∀ i j l : Bool, accepts a (amount 0 (mask i j l) ()) (number (mask i j l) ()) →
       amount 0 (mask i j l) () ∈ [0,38,49,87])
    (hb' : ∀ i j l : Bool, accepts b (amount 0 (mask i j l) ()) (number (mask i j l) ()) →
       amount 0 (mask i j l) () ∈ [0,38,49,87]) :
    amount 0 f a + amount 0 f b ∈ [0,38,49,76,87,98,125,136,147,174] := by
  have x := range_on hb h a ha
  have z := range_on hb h b hb'
  simp at x z ⊢
  omega

theorem exits_if (hb : bit f) (h : within (k+j) (x k j) f) (s : Starts f)
    (used : f 2 70 = 1) :
    amount 0 f 70 = 38 ∧ amount 0 f 73 = 98 ∧
      amount 0 f 26 = 0 ∧ amount 0 f 31 = 0 ∧ amount 0 f 56 = 0 := by
  have a := output (internal s)
  have b : amount 0 f 70 ∈ [38,87,136] := by
    rw [amount,Fin.sum_univ_three,used]
    rcases hb 0 70 with h|h <;> rcases hb 1 70 with i|i <;> simp [w,h,i]
  have c : amount 0 f 73 ∈ [87,98,136] := range_on hb h 73 (by decide +kernel)
  have d := choices hb 26
  have e := choices hb 31
  have g := choices hb 56
  simp [values] at b c d e g
  by_contra! bad
  omega

end Msverify.Toll
