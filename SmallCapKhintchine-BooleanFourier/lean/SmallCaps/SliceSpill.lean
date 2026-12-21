import SmallCaps.SliceMean

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

open Switch

def spill (t b y : ℝ) := 2*max (sg b*y - t*|b|) 0

theorem spill_majorize (hx : |x| ≤ 1) (t b y : ℝ) :
    (sg b-x)*y-t*(|b| * |x-sg b|) ≤ spill t b y := by
  have h : sg b-x = |x-sg b| * sg b := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    unfold sg
    split
    · rw [abs_of_nonpos (sub_nonpos.mpr h₂)]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; ring
  rw [h,spill]
  have hl : |x-sg b| ≤ 2 := (abs_sub _ _).trans (by linarith only [hx,sg_bound b])
  linarith only [mul_le_mul_of_nonneg_right hl (le_max_right (sg b*y-t*|b|) 0),
    mul_le_mul_of_nonneg_left (le_max_left (sg b*y-t*|b|) 0) (abs_nonneg (x-sg b))]

theorem spill_far (ht : 1 ≤ t) (hb : 3 ≤ |b|) (y : ℝ) :
    spill t b y ≤ exp (-(6*t^2))*(exp (2*t*y)+exp (-(2*t)*y)) := by
  have hp : 0 < t := by linarith
  have hy : sg b*y ≤ |y| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (sg_bound b))
  unfold spill
  rcases le_total (sg b*y-t*|b|) 0 with h|h
  · rw [max_eq_right h,mul_zero]; positivity
  rw [max_eq_left h]
  have h₁ : sg b*y-t*|b| ≤ |y|-3*t := by
    linarith only [hy,mul_le_mul_of_nonneg_left hb hp.le]
  have h₂ : 2*(sg b*y-t*|b|) ≤ exp (-(6*t^2)+2*t*|y|) := by
    linarith only [mul_le_mul ht h₁ h hp.le,add_one_le_exp (-(6*t^2)+2*t*|y|)]
  apply h₂.trans
  rw [exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 y with hh|hh
  · rw [abs_of_nonneg hh]; exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hh,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem spill_point (ht : 1 ≤ t) (hb : |b|=1 ∨ 3 ≤ |b|) (y : ℝ) :
    spill t b y ≤
      2*((if b=1 then max (y-t) 0 else 0)+(if b=-1 then max (-y-t) 0 else 0))+
      exp (-(6*t^2))*(exp (2*t*y)+exp (-(2*t)*y)) := by
  rcases hb with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with he|he <;>
      norm_num [spill,sg,he]
  exact le_add_of_nonneg_of_le (by positivity) (spill_far ht h y)

theorem opposite (s : Finset (Fin n)) (d : Vec n) (t : ℝ) :
    E (fun x => if plain s x = -1 then max (-lin d x-t) 0 else 0) =
      slab s 1 1 (forward d t) := by
  let p := reflect (fun _ : Fin n => -1)
  have h₁ (x : Cube n) : lin d (p x) = -lin d x := by
    simp [p,lin,X_reflect,sg,sum_neg_distrib]
  have h₂ (x : Cube n) : plain s (p x) = -plain s x := by simp [plain,p,X_reflect,sg,sum_neg_distrib]
  unfold slab E
  rw [← Equiv.sum_comp p]
  simp [h₁,h₂,forward]

theorem spill_sum (ho : Odd s.card) (hu : normSq d = 1) (ht : 1 ≤ t) :
    E (fun x => spill t (plain s x) (lin d x)) ≤
      4*slab s 1 1 (forward d t)+2*exp (-4*t^2) := by
  have hp (x : Cube n) : |plain s x|=1 ∨ 3 ≤ |plain s x| := by
    rw [plain_block]; exact block_far ho _ _
  have h := E_le fun x => spill_point ht (hp x) (lin d x)
  rw [E_add,E_mul,E_add,opposite,E_mul,E_add] at h
  have h₁ := cube_exponential d (2*t)
  have h₂ := cube_exponential d (-(2*t))
  rw [hu,mul_one] at h₁
  rw [hu,mul_one,neg_sq] at h₂
  have he := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos (-(6*t^2))).le
  rw [mul_add,mul_add,← exp_add,show -(6*t^2)+(2*t)^2/2 = -4*t^2 by ring] at he
  simp only [slab,one_mul,forward] at h ⊢
  linarith only [h,he]

end SmallCaps.Slice

