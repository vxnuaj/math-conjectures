import EvenKhintchine.Moment
import EvenKhintchine.Two
noncomputable section
namespace EK
open Real Finset

def padded : Fin 4 → ℝ := ![√2/2, √2/2, 0, 0]

private theorem split_entropy {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    ∑ b, f b = (∑ b : Fin n → Bool, f (Fin.cons true b)) +
      (∑ b : Fin n → Bool, f (Fin.cons false b)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

set_option maxHeartbeats 1200000 in
theorem four_tie : (∑ i, padded i^2) = 1 ∧ defect padded = 1/4 ∧
    entropy padded = log 2 / 2 ∧ entropy (flat 4) = log 2 / 2 := by
  have hs : √4 = 2 := by rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)];norm_num
  have hh : √2 / 2 + √2 / 2 = √2 := by ring
  have hm : -(√2 / 2) + -(√2 / 2) = -√2 := by ring
  have hp : 0 < √2 := by positivity
  have h2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold entropy
  simp only [split_entropy]
  norm_num [defect,padded,Fin.sum_univ_succ,div_pow,h2,flat,hs,value,sign,hh,hm,
    abs_of_pos hp,log_sqrt]
  constructor <;> ring

theorem no_uniform_four : ¬ ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 2 < p → p < 3 →
    ∀ a : Fin 4 → ℝ, (∑ i, a i ^ 2) = 1 →
    moment a p + (p-2)*(c*defect a) ≤ moment (flat 4) p := by
  rintro ⟨c,hc,h⟩
  obtain ⟨ha,hb,hf,hg⟩ := four_tie
  have hh := endpoint (ha.trans (flat_unit (n:=4) (by decide)).symm)
    (c*defect padded) (fun p hp hq => h p hp hq _ ha)
  rw [hf,hg,hb] at hh
  linarith
end EK
