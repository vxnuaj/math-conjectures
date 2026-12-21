import SmallCaps.Transfer
import SmallCaps.OddEndpoint
import SmallCaps.GridDir
import SmallCaps.SwitchCaps

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

theorem threeU : u 3 = 1/2 := by norm_num [u, Nat.choose]

theorem threeV : V 3 = 3/4 := by
  rw [V_formula,threeU];norm_num

theorem oneU : u 1 = 1 := by norm_num [u]

theorem outside_identity (d : Vec n) (i : Fin n) :
    normSq d=|d i|^2 + tail d {i}^2 := by
  rw [normSq,← ({i} : Finset (Fin n)).sum_add_sum_compl,sum_singleton,
    tail,sq_sqrt (by positivity),sq_abs]

theorem split_one (d : Vec n) (i : Fin n) :
    moment d=E (fun x => max |d i| |lin (part {i}ᶜ d) x|) := by
  let w := part {i}ᶜ d
  have ha (x : Cube n) : lin d x = d i*X x i + lin w x := by
    rw [lin,← ({i} : Finset (Fin n)).sum_add_sum_compl,sum_singleton]
    exact congrArg (_+·) (lin_part _ _ x).symm
  have hb (x : Cube n) : lin w (flip i x)=lin w x := by
    have hh := flip_lin w i x
    rw [show w i=0 by simp [w,part],mul_zero,zero_mul] at hh
    exact (sub_eq_zero.mp hh).symm
  have hc (x : Cube n) : |lin d x|+|lin d (flip i x)| =
      2*max |d i| |lin w x| := by
    rw [ha,ha,X_flip,hb]
    rcases show X x i = 1 ∨ X x i = -1 by unfold X;split <;> simp with h|h
    all_goals
      rw [h]
      simp only [abs_eq_max_neg,max_def]
      split_ifs <;> linarith
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
  rw [moment,E_pair i]
  simp only [hc,E_mul]
  rfl

theorem one_probe_bound (hf : bounded f) (i : Fin n) (ht : 0 ≤ t)
    (hr : 0 < tail (coeff f) {i}) :
    ∃ w : Vec n, normSq w=1 ∧
     tail (coeff f) {i}+t*|coeff f i| ≤ E (fun x => max t |lin w x|) := by
  let w := part {i}ᶜ (probe (coeff f) {i} t)
  have hn : normSq w = 1 := by
    rw [show w=part {i}ᶜ (probe (coeff f) {i} t) from rfl,tail_sq,tail,sq_sqrt (by positivity)]
    have he : (∑ k ∈ ({i} : Finset (Fin n))ᶜ, probe (coeff f) {i} t k ^ 2) =
        (∑ k ∈ ({i} : Finset (Fin n))ᶜ, coeff f k ^ 2) / tail (coeff f) {i} ^ 2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      rw [probe, if_neg (mem_compl.mp hk),div_pow]
    rw [he,div_eq_iff (sq_pos_of_pos hr).ne',one_mul,tail,sq_sqrt (by positivity)]
  have ha : |probe (coeff f) {i} t i|=t := by
    rw [probe,if_pos (mem_singleton_self _),abs_mul,abs_of_nonneg ht]
    unfold sg
    split <;> simp
  have h := probe_le {i} t hf
  rw [split_one _ i,ha,mass,sum_singleton] at h
  exact ⟨w,hn,h⟩

theorem square_probe (hf : bounded f) (i : Fin n) :
    tail (coeff f) {i}^2 ≤ 1-|coeff f i| := by
  let r := tail (coeff f) {i}
  have hn : 0 ≤ r := by unfold r tail; positivity
  rcases hn.eq_or_lt with h|h
  · have hh : |coeff f i| ≤ 1 := by
      rw [coeff]
      apply le_trans (b:=E fun _ : Cube n => (1:ℝ)) _ (E_const _ _).le
      rw [E,E,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
        rw [abs_mul,show |X x i|=1 by unfold X; split <;> norm_num,mul_one]
        exact hf x)
    change r^2 ≤ _
    rw [← h,zero_pow (by decide)]
    linarith
  obtain ⟨w,hw,hp⟩ := one_probe_bound hf i (show 0 ≤ 1/(2*r) by positivity) h
  have hy : E (fun x => max (1/(2*r)) |lin w x|) ≤
      E (fun x => 1/(2*r) + (r/2)*lin w x^2) := by
    apply E_le
    intro x
    apply max_le (le_add_of_nonneg_right (by positivity))
    field_simp
    linarith only [sq_nonneg (1-r*|lin w x|),congrArg (fun z => r^2*z) (sq_abs (lin w x))]
  rw [E_add,E_const,E_mul,Grid.mean_square,hw] at hy
  have ht : r + 1/(2*r)*|coeff f i| ≤ 1/(2*r)+r/2*1 := hp.trans hy
  field_simp at ht
  change r^2 ≤ _
  linarith

theorem quartic_probe (hf : bounded f) (i : Fin n) (hr : 0 < tail (coeff f) {i}) :
    tail (coeff f) {i} ≤ 3*(1-|coeff f i|)+3/256 := by
  obtain ⟨w,hw,hp⟩ := one_probe_bound hf i (by norm_num : (0:ℝ) ≤ 3) hr
  have hy : E (fun x => max 3 |lin w x|) ≤
      E (fun x => 3 + (1/256)*lin w x^4) := by
    apply E_le
    intro x
    apply max_le (le_add_of_nonneg_right (by positivity))
    have he : |lin w x|^4=lin w x^4 := by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]
    linarith only [he,mul_nonneg (sq_nonneg (|lin w x|-4))
      (show 0 ≤ |lin w x|^2+8*|lin w x|+48 by positivity)]
  rw [E_add,E_const,E_mul] at hy
  have h := Grid.mean_four w
  rw [hw] at h
  linarith only [h,hy,hp]

theorem weight_local (hf : bounded f) (hb : 1/2 ≤ b) (hc : cap (coeff f) b) :
    W f ≤ b^2+1-b := by
  by_cases ha : cap (coeff f) (1/2)
  · rw [← threeU] at ha
    have h := (odd_weight (by decide : Odd 3) hf ha).1
    rw [threeV] at h
    linarith only [h,sq_nonneg (b-1/2)]
  unfold cap at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  rw [W,outside_identity _ i]
  linarith only [square_probe hf i,mul_nonneg (sub_nonneg.mpr (hc i))
    (show 0 ≤ b+|coeff f i|-1 by linarith)]


theorem locate (hf : bounded f) (hw : 19/20 ≤ W f) :
    ∃ i : Fin n, 47/50 < |coeff f i| ∧ 263/60*tail (coeff f) {i} ≤ |coeff f i| := by
  have he : ¬cap (coeff f) (47/50) := by
    intro hc
    linarith only [hw,weight_local hf (by norm_num) hc]
  unfold cap at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  refine ⟨i,hi,?_⟩
  rcases lt_or_ge 0 (tail (coeff f) {i}) with hh|hh
  · linarith only [hi,quartic_probe hf i hh]
  linarith only [hi,hh]

theorem strict_seven_small (hf : bounded f) (hc : cap (coeff f) (3/4)) :
    W f < 53/64 := by
  linarith only [weight_local hf (by norm_num) hc]

theorem support_cap (d : Vec n) (i : Fin n) (f : Cube n → ℝ) :
    E (fun x => f x*lin d x) ≤
      |d i| * |coeff f i| + tail d {i}*tail (coeff f) {i} := by
  rw [support_identity,← ({i} : Finset (Fin n)).sum_add_sum_compl,sum_singleton]
  apply add_le_add (by rw [← abs_mul];exact le_abs_self _)
  apply le_of_sq_le_sq _ (by unfold tail; positivity)
  unfold tail
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem support_sq (hd : normSq d = 1) (f : Cube n → ℝ) :
    E (fun x => f x*lin d x)^2 ≤ W f := by
  rw [support_identity]
  have hh := sum_mul_sq_le_sq_mul_sq univ d (coeff f)
  change _ ≤ normSq d * W f at hh
  rwa [hd,one_mul] at hh

end SmallCaps.Large

