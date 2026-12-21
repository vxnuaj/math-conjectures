import EvenKhintchine.FiveEdges

noncomputable section
namespace EK.Five
open Real Finset Cube
variable {w : Vec} {p a b : ℝ}

theorem Frame.abs_bound (h : Frame w) (i : Fin 5) : |w i| ≤ 1 := by
  have hh := single_le_sum (s:=univ) (f:=fun i => w i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [h.sq] at hh
  nlinarith [sq_abs (w i)]

theorem Frame.vertex_abs (h : Frame w) : (∑ i, |w i|^3) + 0 ≤ 1 := by
  rw [add_zero,← h.sq]
  apply sum_le_sum
  intro i _
  rw [pow_succ,sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.abs_bound i)

theorem layer_estimate {n : ℕ} {v : Fin n → ℝ} {r c : ℝ}
    (hs : ∑ i, v i = r) (h2 : ∑ i,v i^2=r) (h3 : (∑ i,|v i|^3)+c ≤ r)
    (ha : 0 ≤ a) (hb : 0 < b) (hp : 2 < p) (hu : p < 3) :
    (∑ i, |a+b*v i|^p)+c*cubic p a b ≤ (n-r)*a^p+r*(a+b)^p := by
  have hh := sum_le_sum (s:=univ) fun i _ => shift_major ha hb hp hu (v i)
  simp only [major,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,hs,h2] at hh
  have h4 : 0 ≤ cubic p a b := by
    have hl : 0 ≤ b^3*p*(p-1)*(p-2)*(a+b)^(p-3) := by
      have : 0 < p-1 := by linarith
      have : 0 < p-2 := by linarith
      positivity
    linarith only [hl,cubic_lower ha hb hp hu]
  rw [← major_one p a b]
  linarith only [hh,mul_le_mul_of_nonneg_left h3 h4]

set_option maxHeartbeats 4500000 in
theorem layer_formula (v : Vec) (p : ℝ) :
    16*moment v p =
      |∑ i,v i|^p + (∑ i,|(∑ j,v j)-2*v i|^p) +
      ∑ e, |(∑ j,v j)-2*edge v e|^p := by
  rw [sum_edges (fun t => |(∑ j,v j)-2*t|^p),sum5 v,sum5]
  change 16 * avg (fun s => |value v s|^p) = _
  rw [avg_step,avg_step,avg_step,avg_step,avg_step]
  simp only [value_cons,sign,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg]
  norm_num [avg,value,drop,Fin.reduceFinMk,Fin.isValue]
  simp only [show (2:Fin 4).succ=(3:Fin 5) by rfl,show (2:Fin 3).succ.succ=(4:Fin 5) by rfl,abs_power_sq]
  ring_nf

def row (u : ℝ) (w : Vec) (i : Fin 5) := 1-u*w i

theorem row_formula (h : Frame w) (p u : ℝ) :
    16*moment (row u w) p = |5-u|^p +
      (∑ i, |(3-u)+(2*u)*w i|^p) + ∑ e, |(1-u)+(2*u)*edge w e|^p := by
  have h1 : ∑ i,row u w i = 5-u := by
    simp [row,sum_sub_distrib,← mul_sum,h.sum]
  have h2 (i) : (5-u)-2*row u w i = (3-u)+(2*u)*w i := by unfold row;ring
  have h3 (e) : (5-u)-2*edge (row u w) e = (1-u)+(2*u)*edge w e := by
    unfold edge row;ring
  rw [layer_formula,h1]
  simp only [h2,h3]

end EK.Five
