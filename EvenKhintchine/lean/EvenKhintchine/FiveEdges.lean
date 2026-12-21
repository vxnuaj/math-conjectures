import EvenKhintchine.ShiftMajorant

noncomputable section
namespace EK.Five
open Real Finset
abbrev Vec := Fin 5 → ℝ
variable {w : Vec}

structure Frame (w : Vec) : Prop where
  sum : ∑ i,w i = 1
  sq : ∑ i,w i^2 = 1

def loss (w : Vec) := 1-∑ i,w i^3
def left : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def right : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]
def edge (w : Vec) (e : Fin 10) := w (left e) + w (right e)
def err2 (x y : ℝ) := (x+y - (x^2+y^2+6/5*x*y))^2

theorem sum5 (f : Fin 5 → ℝ) :
    ∑ i,f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem sumEdges (f : ℝ → ℝ → ℝ) (w : Vec) :
    ∑ e, f (w (left e)) (w (right e)) =
      f (w 0) (w 1)+(f (w 0) (w 2)+(f (w 0) (w 3)+(f (w 0) (w 4)+
      (f (w 1) (w 2)+(f (w 1) (w 3)+(f (w 1) (w 4)+(f (w 2) (w 3)+
      (f (w 2) (w 4)+f (w 3) (w 4))))))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem sum_edges (f : ℝ → ℝ) (w : Vec) :
    ∑ e, f (edge w e) =
      f (w 0+w 1)+(f (w 0+w 2)+(f (w 0+w 3)+(f (w 0+w 4)+
      (f (w 1+w 2)+(f (w 1+w 3)+(f (w 1+w 4)+(f (w 2+w 3)+
      (f (w 2+w 4)+f (w 3+w 4))))))))) := sumEdges (fun x y => f (x+y)) w

theorem Frame.loss_nn (h : Frame w) : 0 ≤ loss w := by
  unfold loss
  rw [sub_nonneg,← h.sq]
  apply sum_le_sum
  intro i _
  have hh := single_le_sum (s:=univ) (f:=fun i => w i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [h.sq] at hh
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)

theorem Frame.edge_sum (h : Frame w) : ∑ e,edge w e = 4 := by
  rw [show (4:ℝ)=4*∑ i,w i by rw [h.sum,mul_one]]
  rw [sum_edges (fun x => x),sum5];ring

theorem Frame.edge_two (h : Frame w) : ∑ e,edge w e^2 = 4 := by
  rw [show (4:ℝ)=3*(∑ i,w i^2)+(∑ i,w i)^2 by rw [h.sum,h.sq];norm_num]
  rw [sum_edges (fun x => x^2),sum5,sum5];ring

theorem Frame.edge_three (h : Frame w) : ∑ e,edge w e^3 = 4-loss w := by
  rw [show 4-loss w=(∑ i,w i^3)+3*(∑ i,w i^2)*(∑ i,w i) by rw [h.sum,h.sq,loss];ring]
  rw [sum_edges (fun x => x^3),sum5,sum5,sum5];ring

theorem Frame.edge_error (h : Frame w) :
    ∑ e,err2 (w (left e)) (w (right e)) ≤ 36/25*loss w := by
  have h0 : ∑ e,err2 (w (left e)) (w (right e)) =
      3*(∑ i,w i^2*(1-w i)^2)+((∑ i,w i)-(∑ i,w i^2))^2-
      12/5*((∑ i,w i)*((∑ i,w i^2)-(∑ i,w i^3))-((∑ i,w i^3)-(∑ i,w i^4)))+
      18/25*((∑ i,w i^2)^2-(∑ i,w i^4)) := by
    rw [sumEdges err2]
    simp only [sum5,err2]
    ring
  have h1 : ∑ i,w i^2*(1-w i)^2 = 1-2*(∑ i,w i^3)+(∑ i,w i^4) := by
    have hh : ∑ i,w i^2*(1-w i)^2 = (∑ i,w i^2)-2*(∑ i,w i^3)+(∑ i,w i^4) := by
      simp only [sum5];ring
    rwa [h.sq] at hh
  have hn : 0 ≤ ∑ i,w i^2*(1-w i)^2 := by positivity
  rw [h0,h.sum,h.sq,loss]
  linarith only [h1,hn]

theorem absolute_cube (x y : ℝ) :
    |x+y|^3 ≤ (x+y)^3 + 5/8*err2 x y := by
  rcases le_or_gt 0 (x+y) with h|h
  · rw [abs_of_nonneg h];unfold err2;exact le_add_of_nonneg_right (by positivity)
  let v := -(x+y)
  have hv : 0 < v := neg_pos.mpr h
  have h1 : v+4/5*v^2 ≤ x^2+y^2+6/5*x*y-(x+y) := by
    unfold v;nlinarith [sq_nonneg (x-y)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← neg_sub (x+y),neg_sq] at h2
  rw [abs_of_neg h,err2]
  have hh := sq_nonneg (v-4/5*v^2)
  unfold v at h2 hh
  linarith only [hh,h2]

theorem Frame.edge_abs (h : Frame w) : (∑ e, |edge w e|^3) + loss w/10 ≤ 4 := by
  have hh := sum_le_sum (s:=univ) fun e _ => absolute_cube (w (left e)) (w (right e))
  rw [sum_add_distrib,← mul_sum] at hh
  unfold edge
  have he := h.edge_three
  unfold edge at he
  linarith only [hh,he,h.edge_error]

end EK.Five
