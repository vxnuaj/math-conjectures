import EvenKhintchine.LayerFrame

noncomputable section
namespace EK.Layer
open Real Finset Transition Lattice
variable {m : ℕ} {w a b : Fin (m+1) → ℝ} {s u : ℝ}

theorem Frame.scaled (h : Frame w) (hm : 0 < m) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hb : ∑ i,b i^2=1) (hs : √(m:ℝ) ≤ s) (ht : ∀ i,s*b i ∈ Set.Icc (0:ℝ) 1) :
    (m:ℝ)^2 * Transition.cost (vec u w) b ≤ 10 * ∑ i,(row u w i-s*b i)^2 := by
  let a := vec u w
  let r := scale m u
  have hr : 0 < r := scale_pos hm u
  have hm' : 0 < √(m:ℝ) := by positivity
  have hs' := hm'.trans_le hs
  have hr' : √(m:ℝ) ≤ r := scale_ge m u
  have ha : ∑ i,a i^2=1 := h.vec_unit hm u
  have he (i) : row u w i = r*a i := (mul_div_cancel₀ _ hr.ne').symm
  have hn (i) : 0 ≤ a i := div_nonneg (h.row_range hu i).1 hr.le
  have hn' (i) : 0 ≤ b i := nonneg_of_mul_nonneg_right (ht i).1 hs'
  have ht' (i) : (m:ℝ)*(a i^2-b i^2)^2 ≤ 9*(a i-b i)^2 := by
    have h0 : √(m:ℝ)*(a i+b i) ≤ 3 := by
      have h1 := (h.row_range hu i).2
      rw [he] at h1
      linarith only [h1,(ht i).2,mul_le_mul_of_nonneg_right hr' (hn i),
        mul_le_mul_of_nonneg_right hs (hn' i)]
    have h1 := pow_le_pow_left₀ (mul_nonneg hm'.le (add_nonneg (hn i) (hn' i))) h0 2
    rw [mul_pow,sq_sqrt (by positivity)] at h1
    rw [sq_sub_sq,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (a i-b i))]
  have hh : (∑ i,(row u w i-s*b i)^2) = (r-s)^2+r*s*(∑ i,(a i-b i)^2) := by
    have hx (i : Fin (m+1)) : (row u w i-s*b i)^2 =
        (r^2-r*s)*a i^2+(s^2-r*s)*b i^2+r*s*(a i-b i)^2 := by rw [he];ring
    simp only [hx,sum_add_distrib,← mul_sum,ha,hb]
    ring
  have hg : (m:ℝ) ≤ r*s := by
    simpa only [mul_self_sqrt (by positivity : 0 ≤ (m:ℝ))] using mul_le_mul hr' hs hm'.le hr.le
  have hg' := mul_le_mul_of_nonneg_right hg (show 0 ≤ ∑ i,(a i-b i)^2 by positivity)
  have hi := sum_le_sum (s:=univ) fun i _ => ht' i
  rw [← mul_sum,← mul_sum] at hi
  have hv : (m:ℝ)*((∑ i,(a i-b i)^2)/(↑(m+1:ℕ):ℝ)) ≤ ∑ i,(a i-b i)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast;linarith only [show 0 ≤ ∑ i,(a i-b i)^2 by positivity]
  change (m:ℝ)^2 * Transition.cost a b ≤ _
  simp only [Transition.cost,abs_of_nonneg (hn _)]
  linarith only [hh,hg',sq_nonneg (r-s),mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)]

theorem Frame.flat_bound (h : Frame w) (hm : 0 < m) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (m:ℝ)^2 * Transition.cost (vec u w) (flat (m+1)) ≤ 10*u^2 := by
  have he (i : Fin (m+1)) : √(↑(m+1:ℕ):ℝ) * flat (m+1) i = 1 :=
    mul_div_cancel₀ _ (by positivity)
  have hs : √(m:ℝ) ≤ √(↑(m+1:ℕ):ℝ) := by gcongr;omega
  have hh := h.scaled hm hu (flat_unit (by omega)) hs
    (by intro i;rw [he];exact ⟨zero_le_one,le_rfl⟩)
  simpa only [he,row,sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,neg_sq,mul_pow,← mul_sum,h.sq,mul_one]
    using hh

theorem Frame.pad_bound (h : Frame w) (hm : 0 < m) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (m:ℝ)^2 * padCost (vec u w) ≤ 90*(1-u)^2+80*u^3*loss w := by
  obtain ⟨j,hj⟩ := h.max_loss
  have he (i) : √(m:ℝ)*pad j i = if i=j then 0 else 1 := by
    unfold pad
    split
    · simp
    exact mul_div_cancel₀ _ (by positivity)
  have hi (i) : (row u w i-√(m:ℝ)*pad j i)^2 =
      u^2*w i^2 + if i=j then 1-2*u*w i else 0 := by
    rw [he,row]
    split <;> ring
  have hh := h.scaled hm hu (pad_unit hm j) le_rfl (fun i => by
    rw [he];split <;> constructor <;> norm_num)
  simp only [hi,sum_add_distrib,← mul_sum,h.sq,sum_ite_eq',mem_univ,if_true] at hh
  apply le_trans (mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ j)) (sq_nonneg _))
  apply hh.trans
  have h0 := hu.1
  have h2 := h.loss_nn
  rcases le_or_gt u (1/2) with h'|h'
  · have h3 : -1 ≤ w j := (abs_le.mp (h.abs_bound j)).1
    nlinarith [mul_nonneg (show 0 ≤ u^3 by positivity) h2,mul_le_mul_of_nonneg_left h3 h0]
  · have h3 : u ≤ 4*u^3 := by nlinarith [mul_nonneg h0 (sq_nonneg (u-1/2))]
    linarith only [mul_le_mul_of_nonneg_left hj h0,
      mul_le_mul_of_nonneg_right h3 h2,sq_nonneg (1-u)]

 

variable {p : ℝ}

def comparison (m : ℕ) (p : ℝ) : Prop :=
  ∀ (w : Fin (m+1) → ℝ), Frame w → ∀ u ∈ Set.Icc (0:ℝ) 1,
    moment (vec u w) p + (p-2)*(u^3*loss w/(40000*(m:ℝ)^2)) ≤ moment (oneSmall m (1-u)) p

theorem high (hm : 2 ≤ m) (he : Even m) (hp : 2 < p) (hv : p < 3)
    (hc : comparison m p) (ha : ∑ i,a i^2=1) (hl : √(m:ℝ) ≤ ∑ i,|a i|) :
    moment a p ≤ max (moment (flat (m+1)) p - (p-2)*(1/3600000*Transition.cost a (flat (m+1))))
      (moment (flat m) p - (p-2)*(1/3600000*padCost a)) := by
  have hm' : 0 < m := by omega
  let b := fun i => |a i|
  have hb : ∑ i,b i^2=1 := by simpa [b] using ha
  obtain ⟨u,hu,w,h,hb'⟩ := frame_exists hm' hb hl
  have hh := hc w h u hu
  have hf := h.flat_bound hm' hu
  have hg := h.pad_bound hm' hu
  rw [← hb'] at hh hf hg
  have hd (v) : Transition.cost b v=Transition.cost a v := by simp [b,Transition.cost]
  simp only [padCost,hd] at hf hg
  have h2 := (oneSmall_bounds he hm
    (show 1-u ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩)).1 p hp hv
  rw [sub_sub_cancel] at h2
  have hn : 0 ≤ u^3 * loss w := mul_nonneg (pow_nonneg hu.1 _) h.loss_nn
  rw [moment_moduli (b:=b) (fun i => rfl)]
  rcases le_max_iff.mp h2 with h4|h4
  · have ht : 1/3600000 * padCost a ≤
        (1-u)^2/(40000*(m:ℝ)^2)+u^3*loss w/(40000*(m:ℝ)^2) := by
      rw [← add_div,le_div_iff₀ (by positivity)]
      unfold padCost;linarith only [hg,hn]
    apply le_max_of_le_right
    linarith only [hh,h4,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp.le)]
  · have ht : 1/3600000 * Transition.cost a (flat (m+1)) ≤ u^2/(40000*(m:ℝ)^2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hf,sq_nonneg u]
    apply le_max_of_le_left
    linarith only [hh,h4,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp.le),
      mul_nonneg (sub_nonneg.mpr hp.le) (div_nonneg hn
        (show 0 ≤ 40000*(m:ℝ)^2 by positivity))]

end EK.Layer
