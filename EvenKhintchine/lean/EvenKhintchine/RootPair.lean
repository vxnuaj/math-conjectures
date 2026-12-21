import EvenKhintchine.RootLocal

noncomputable section
namespace EK.SqrtChord
open Real Minor MeasureTheory Cert
variable {x y z c p s t : ℝ}

def distance (p s t : ℝ) := ∫ x, (wave s x-wave t x)^2 ∂nu p

private theorem pay (hp : 2 < p) (hq : p < 3) (hs : 1 ≤ s) (ht : 6 ≤ t)
    (hc : c ≤ ((6:ℝ)/5)^(-delta p)) (hc0 : 0 < c) :
    Paid (√s) (constant p*distance p s t/(c*(6:ℝ)^(-delta p))) := by
  have hd : 0 < c*(6:ℝ)^(-delta p) := by positivity
  refine ⟨div_nonneg (mul_nonneg (constant_pos hp hq).le (integral_nonneg fun x => sq_nonneg _))
    hd.le,?_⟩
  intro l h b k hl hh hx hx' hb hb' hk
  have hs0 : 0 < s := by linarith
  have hu : Block s l h b := by
    refine ⟨hl,hh,hx,hx',?_,hb',hs0⟩
    have he := pow_le_pow_left₀ (sqrt_nonneg s) hx' 2
    rw [sq_sqrt hs0.le] at he
    linarith
  rw [le_div_iff₀ hd]
  refine le_trans ?_ (dist_grid hp hq le_rfl hc hu hs ht)
  rw [mul_comm,mul_assoc _ (268/4000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hk' : (k:ℝ)*4000 ≤ 268*(total l h b 132:ℝ) := by exact_mod_cast hk
  unfold sc W; push_cast; linarith

private theorem base_chord (hp : 2 < p) (hq : p < 3) (hs : 7/4 ≤ s) (h : √s < √6)
    (h' : √6 < √t) :
    0 ≤ chord (√s) (√6) (√t) (score p (√s)) (score p (√6)) (score p (√t)) +
      mass (√s) (√6) (√t) * (constant p*distance p s t) := by
  have hs0 : 0 < s := by linarith
  have hx := sqrt_pos_of_pos hs0
  have hl : 1322/1000 ≤ √s := le_sqrt_of_sq_le (by linarith)
  have ht := (sqrt_lt_sqrt_iff (by norm_num : (0:ℝ) ≤ 6)).mp h'
  have hy := sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  obtain ⟨c,hcl,hcu,hm⟩ := scaled_major hp hq
  have hc0 := (hm 1 le_rfl).hc
  have hb := raw_chord hp hq (a:=1) le_rfl hcl (hm _ le_rfl) hx
    (by rw [sq_sqrt hs0.le]; linarith) h h' hy
  have hd := intervals hl h h' hy (pay hp hq (by linarith) ht.le hcu hc0)
  let C := c*(6:ℝ)^(-delta p)
  have hC : 0 < C := by unfold C; positivity
  have he := mul_nonneg hC.le hd
  rw [mul_add,mul_left_comm C (mass ..),mul_div_cancel₀ _ hC.ne'] at he
  simp only [one_mul] at hb
  unfold score C at *
  linarith only [he,hb]

private theorem lift_chord {l u m v r b : ℝ} (hx : x < b) (hb : b < y) (hz : y < z)
    (hr : 0 ≤ r) (h1 : 0 ≤ chord b y z u m v)
    (h2 : 0 ≤ chord x b z l u v + mass x b z*r) :
    0 ≤ chord x y z l m v + mass x y z*r := by
  have h3 : 0 < z-x := by linarith
  apply nonneg_of_mul_nonneg_left _ (show 0 < z-b by linarith)
  have h4 : 0 ≤ (z-y)*(z-b)*(y-b)*r/(z-x) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) hr) h3.le
  unfold chord at *
  unfold mass at *
  simp only [div_eq_mul_inv] at h2 h4 ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr hz.le) h2,mul_nonneg h3.le h1,h4]

theorem root_pair {n : ℕ} (hp : 2 < p) (hq : p < 3) (hn : 6 ≤ n) (hs : 7/4 ≤ s)
    (h : √s < √(n:ℝ)) (h' : √(n:ℝ) < √t) :
    0 ≤ (√t-√(n:ℝ))*cost n p (nu p) s+(√(n:ℝ)-√s)*cost n p (nu p) t+
      (√t-√(n:ℝ))*(√(n:ℝ)-√s)/(√t-√s)*distance p s t := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hy := sqrt_le_sqrt hn'
  have hy' := hy.trans_lt h'
  have ht := (sqrt_lt_sqrt_iff (by norm_num : (0:ℝ) ≤ 6)).mp hy'
  have hd : 0 ≤ constant p * distance p s t :=
    mul_nonneg (constant_pos hp hq).le (integral_nonneg fun _ => sq_nonneg _)
  have hg : 0 ≤ chord (√s) (√(n:ℝ)) (√t) (score p (√s)) (score p (√(n:ℝ))) (score p (√t)) +
      mass (√s) (√(n:ℝ)) (√t) * (constant p*distance p s t) := by
    rcases le_or_gt (√6) (√s) with hx|hx
    · exact add_nonneg (full_chord hp hq hx h h') (mul_nonneg
        (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hd)
    rcases hy.eq_or_lt with he|he
    · rw [← he]; exact base_chord hp hq hs hx hy'
    exact lift_chord hx he h' hd (full_chord hp hq le_rfl he h')
      (base_chord hp hq hs hx hy')
  unfold score chord mass at hg
  rw [sq_sqrt (show 0 ≤ s by linarith),sq_sqrt (show 0 ≤ t by linarith),
    sq_sqrt (Nat.cast_nonneg _),← cost_eq hp hq (by omega : 1 ≤ n) (by linarith : 1 ≤ s),
     ← cost_eq hp hq (by omega : 1 ≤ n) (by linarith : 1 ≤ t)] at hg
  apply nonneg_of_mul_nonneg_right _ (constant_pos hp hq)
  linarith only [hg]

end EK.SqrtChord
