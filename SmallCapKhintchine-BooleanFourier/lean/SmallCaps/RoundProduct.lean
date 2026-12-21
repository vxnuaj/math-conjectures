import SmallCaps.RoundFrequency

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

theorem triple_am (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  linarith only [mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*(a+b)+c by positivity),
    mul_nonneg hc (sq_nonneg (a-b))]

theorem triple_cost (hp : 0 ≤ p) (hl : p ≤ 1/27) (hh : p ≤ a*b*c)
    (ha : 0 ≤ 1-2*a^2) (hb : 0 ≤ 1-2*b^2) (hc : 0 ≤ 1-2*c^2) :
    (1-2*a^2)*(1-2*b^2)*(1-2*c^2) ≤ 1-14*p := by
  have hs : 9*p ≤ a^2+b^2+c^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    linarith only [triple_am (sq_nonneg a) (sq_nonneg b) (sq_nonneg c),
      pow_le_pow_left₀ hp hh 2,mul_le_mul_of_nonneg_left hl (sq_nonneg p)]
  have ht : 0 ≤ 1-2*a^2+(1-2*b^2)+(1-2*c^2) := by linarith
  have hu : 1-2*a^2+(1-2*b^2)+(1-2*c^2) ≤ 3*(1-6*p) := by linarith only [hs]
  linarith only [triple_am ha hb hc,pow_le_pow_left₀ ht hu 3,
    mul_le_mul_of_nonneg_left hl (sq_nonneg p),mul_le_mul_of_nonneg_left hl hp,
    pow_nonneg hp 3,hp]

theorem cos_subset (d : Vec n) (s : Finset (Fin n)) (t : ℝ) :
    |cubeCos d t| ≤ ∏ i ∈ s, |cos (|d i| * t)| := by
  rw [cubeCos_prod,abs_prod,← prod_mul_prod_compl s]
  exact mul_le_of_le_one_right (by positivity)
    (prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _))

theorem twice_small (hs : ∀ i ∈ s, |d i| ≤ 1/8) :
    |twice d| ≤ exp (-8*π^2*∑ i ∈ s, d i^2) := by
  apply (cos_subset d s _).trans
  rw [mul_sum,exp_sum]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro i hi
  have ht : abs (|d i| * (4*π)) ≤ 11*π/20 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ |d i| * (4*π))]
    linarith only [mul_le_mul_of_nonneg_right (hs _ hi) pi_pos.le,pi_pos]
  apply (cos_gauss_abs ht).trans_eq
  rw [mul_pow,sq_abs];congr 1;ring

def big (d : Vec n) := univ.filter (fun i => 1/8 < |d i|)

theorem Tight.three (H : Tight d p) : 3 ≤ (big d).card := by
  by_contra! h
  have hb : (∑ i ∈ big d, d i^2) ≤ 1/8 := by
    have hx : (∑ i ∈ big d, d i^2) ≤ ∑ _i ∈ big d, (1/4:ℝ)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H.low i) 2
    rw [sum_const,nsmul_eq_mul] at hx
    have ht : ((big d).card:ℝ) ≤ 2 := by exact_mod_cast (show (big d).card ≤ 2 by omega)
    linarith only [hx,ht]
  have hs : 1/24 ≤ ∑ i ∈ (big d)ᶜ, d i^2 := by
    have he := H.narrow.1
    rw [normSq,← (big d).sum_add_sum_compl] at he
    linarith only [hb,he]
  have hv : |twice d| ≤ 1/2 := by
    have hh : ∀ i ∈ (big d)ᶜ, |d i| ≤ 1/8 := by simp [big]
    apply (twice_small hh).trans
    rw [neg_mul,neg_mul,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_le_mul (show (9:ℝ) ≤ π^2 by nlinarith [pi_gt_three])
      hs (by norm_num) (sq_nonneg _)]
  linarith only [(abs_le.mp hv).1,H.narrow.2,H.spectral.2]

theorem cos_large (hd : cap d (1/4)) (hi : i ∈ big d) :
    |cos (|d i| * (4*π))| = 1-2*|cos (|d i| * (2*π))|^2 := by
  have h₀ := (mem_filter.mp hi).2
  have hh : cos (|d i| * (4*π)) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
    (by linarith only [mul_lt_mul_of_pos_right h₀ pi_pos])
    (by linarith only [mul_le_mul_of_nonneg_right (hd i) pi_pos.le,pi_pos])
  rw [abs_of_nonpos hh,sq_abs,show |d i| * (4*π)=2*(|d i| * (2*π)) by ring,cos_two_mul]
  ring

theorem Tight.rigid (H : Tight d p) : freq d=0 ∧ twice d= -1 ∧ lossY d=1/16 := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq H.three
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  let c := fun l => |cos (|d l| * (2*π))|
  have hp : 0 ≤ freq d := by
    rw [freq,cubeCos_prod]
    refine prod_nonneg fun i _ => cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans (by positivity),?_⟩
    linarith only [mul_le_mul_of_nonneg_right (H.low i) pi_pos.le]
  have hf : freq d ≤ c i*c j*c k := by
    have hh := (le_abs_self _).trans (cos_subset d {i,j,k} (2*π))
    simpa [freq,c,hij,hik,hjk,mul_assoc] using hh
  have hg (l : Fin n) (hl : l ∈ ({i,j,k} : Finset (Fin n))) :
      |cos (|d l| * (4*π))| = 1-2*(c l)^2 := cos_large H.low (hs hl)
  have hg' (l : Fin n) (hl : l ∈ ({i,j,k} : Finset (Fin n))) : 0 ≤ 1-2*(c l)^2 :=
    (abs_nonneg _).trans_eq (hg _ hl)
  have hv := triple_cost hp H.narrow.2.le hf
    (hg' i (by simp)) (hg' j (by simp)) (hg' k (by simp))
  have hu := cos_subset d {i,j,k} (4*π)
  rw [prod_congr rfl hg] at hu
  simp [hij,hik,hjk,← mul_assoc] at hu
  have ht : |twice d| ≤ 1-14*freq d := hu.trans hv
  have he : freq d=0 := by linarith only [hp,(abs_le.mp ht).1,H.spectral.2]
  have hu' : twice d= -1 := by linarith only [he,(abs_le.mp ht).1,H.spectral.2]
  refine ⟨he,hu',H.price.antisymm ?_⟩
  have hx := freq_cost d
  rw [he,hu'] at hx
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hx]

end SmallCaps.Large

