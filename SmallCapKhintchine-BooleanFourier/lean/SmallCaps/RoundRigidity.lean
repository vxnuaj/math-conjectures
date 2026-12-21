import SmallCaps.RoundProduct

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

theorem Tight.entries (H : Tight d p) (i : Fin n) : |d i| =0 ∨ |d i| =1/4 := by
  have he := H.rigid.2.1
  have h : (1:ℝ) ≤ |cos (|d i| * (4*π))| := by
    have ht : |twice d| ≤ |cos (|d i| * (4*π))| := by
      simpa only [twice,prod_singleton] using cos_subset d {i} (4*π)
    simpa [he] using ht
  by_contra! hn
  have hl : 0 < |d i| * (4*π) := by
    have hh := (abs_nonneg (d i)).lt_of_ne hn.1.symm
    positivity
  have hu : |d i| * (4*π) < π := by
    linarith only [mul_lt_mul_of_pos_right ((H.low i).lt_of_ne hn.2) pi_pos]
  apply h.not_gt
  rw [abs_lt]
  constructor
  · simpa using cos_lt_cos_of_nonneg_of_le_pi hl.le le_rfl hu
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.le hl

theorem energy_split (x : ℝ) :
    price x = x^2+1-2*max (1/2) |x| := by
  unfold price
  rcases le_total (1/2) |x| with h|h
  · rw [max_eq_right h,min_eq_right (by linarith only [sq_abs x,h])]
    linarith only [sq_abs x]
  rw [max_eq_left h,min_eq_left (by linarith only [sq_abs x,h])]
  ring

def rem (f : Cube n → ℝ) (i : Fin n) := part {i}ᶜ (coeff f)

theorem rem_cap (hf : bounded f) (i : Fin n) (hi : |coeff f i| ≤ 1) :
    cap (rem f i) (1-|coeff f i|) := by
  intro j
  by_cases h : j=i
  · simp [rem,part,h,hi]
  simpa [rem,part,h] using other_coeff hf h

theorem rem_mass (f : Cube n → ℝ) (i : Fin n) :
    W f = |coeff f i|^2+normSq (rem f i) := by rw [rem,tail_sq,W,outside_identity _ i]

def test (f : Cube n → ℝ) (i : Fin n) (b z : ℝ) : Vec n :=
  fun j => if j=i then b*sg (coeff f i) else z*coeff f j

theorem test_value (f : Cube n → ℝ) (i : Fin n) (b z : ℝ) :
    E (fun x => f x * lin (test f i b z) x) =
      b* |coeff f i| +z*normSq (rem f i) := by
  rw [support_identity,← ({i} : Finset (Fin n)).sum_add_sum_compl,sum_singleton]
  simp only [test,if_true,mul_assoc,sg_mul]
  rw [rem,tail_sq,tail,sq_sqrt (by positivity),mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [if_neg (show ¬j=i from fun h => mem_compl.mp hj (by simp [h]))]
  ring

theorem test_moment (f : Cube n → ℝ) (i : Fin n) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    moment (test f i b z)=E fun x => max b (z* |lin (rem f i) x|) := by
  rw [split_one _ i]
  have hi : |test f i b z i| = b := by
    simp only [test,if_true,abs_mul,abs_of_nonneg hb]
    unfold sg
    split <;> simp
  simp_rw [hi]
  congr 1
  funext x
  rw [rem,lin_part,lin_part,← abs_of_nonneg hz,← abs_mul,mul_sum]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [abs_of_nonneg hz,test,if_neg (show ¬j=i from fun h => mem_compl.mp hj (by simp [h]))]
  ring

theorem test_bound (hf : bounded f) (i : Fin n) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    b* |coeff f i| +z*normSq (rem f i) ≤ E fun x => max b (z* |lin (rem f i) x|) := by
  rw [← test_moment f i hb hz,← test_value,support_identity]
  exact support_le _ hf

theorem cost_bound (hf : bounded f) (i : Fin n) :
    lossY (rem f i) ≤ 1-|coeff f i|-normSq (rem f i) := by
  have hh := test_bound hf i (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
  simp only [one_mul] at hh
  unfold lossY
  simp_rw [energy_split,E_sub,E_add,E_mul,E_const,Grid.mean_square]
  linarith only [hh]

theorem ratio_bound (hf : bounded f) (hi : 3/4 ≤ |coeff f i|) :
    normSq (rem f i) ≤ 3*(1-|coeff f i|)/4 := by
  let p := 1-|coeff f i|
  have hp : 0 ≤ p := (sq_nonneg _).trans (square_probe hf i)
  have hc : cap (rem f i) p := rem_cap hf i (sub_nonneg.mp hp)
  have hl : p ≤ 1/4 := by unfold p;linarith
  have he : lossY (rem f i) ≤ p-normSq (rem f i) := cost_bound hf i
  by_contra! h
  change 3*p/4 < _ at h
  rcases hp.eq_or_lt with hz|hz
  · have hh := square_probe hf i
    rw [rem,tail_sq] at h
    unfold p at *
    linarith
  have ht : Tight (rem f i) p :=
    ⟨hz,fun j => (hc j).trans hl,he,h.le,by linarith only [hl,h,he]⟩
  linarith only [hl,h,he,ht.rigid.2.2]

end SmallCaps.Large

