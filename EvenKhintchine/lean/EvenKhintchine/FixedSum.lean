import EvenKhintchine.AllOdd

/-! Equality at a prescribed absolute coordinate sum, including its logarithmic limit. -/
noncomputable section
namespace EK.Layer
open Real Finset Lattice
variable {m : ℕ} {p u : ℝ} {w a : Fin (m+1) → ℝ}

theorem all_compare (hm : 2 ≤ m) (he : Even m) (hp : 2 < p) (hr : p < 3) :
    comparison m p := by
  by_cases h : m=2
  · subst m; exact Three.compare hp hr
  by_cases h4 : m=4
  · subst m
    intro w hw u hu
    have hf : Five.Frame w := ⟨hw.sum,hw.sq⟩
    have hh := Five.vec_comparison hf hu hp hr
    have heq : Five.vec u w = vec u w := by
      funext i
      simp [Five.vec,Five.scale,Five.row,vec,scale,row]
    rw [heq,show Five.loss w=loss w from rfl] at hh
    push_cast
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hp.le)
      (mul_nonneg (pow_nonneg hu.1 3) hw.loss_nn)]
  exact Slice.compare (by obtain ⟨k,hk⟩ := he;omega) he hp hr

theorem all_compare_log (hm : 2 ≤ m) (he : Even m) (hw : Frame w)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    entropy (vec u w) + u^3*loss w/(40000*(m:ℝ)^2) ≤ entropy (oneSmall m (1-u)) :=
  endpoint ((hw.vec_unit (by omega) u).trans (oneSmall_unit (by omega) _).symm) _
    (fun _ hp hr => all_compare hm he hp hr w hw u hu)

def OnArc (u : ℝ) (a : Fin (m+1) → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin (m+1)), (fun i => |a i|) = oneSmall m (1-u) ∘ e

theorem OnArc.moment_eq (h : OnArc u a) (p : ℝ) :
    moment a p = moment (oneSmall m (1-u)) p := by
  obtain ⟨e,he⟩ := h
  rw [moment_moduli (b:=fun i => |a i|) (fun i => rfl),he,moment_perm]

theorem frame_zero (hw : Frame w) (hl : loss w = 0) :
    ∃ e : Equiv.Perm (Fin (m+1)), w = point m ∘ e := by
  obtain ⟨j,hj⟩ := hw.max_loss
  have ht := (le_abs_self _).trans (hw.abs_bound j)
  have hj' : w j=1 := by linarith
  have hh : ∑ i, (w i - if i=j then 1 else 0)^2 = 0 := by
    have he (i) : (w i - if i=j then 1 else 0)^2 = w i^2 + if i=j then 1-2*w i else 0 := by
      split <;> ring
    simp [he,sum_add_distrib,hw.sq,hj']
    norm_num
  refine ⟨Equiv.swap j 0,?_⟩
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
    (w i - if i=j then 1 else 0))).mp hh i (mem_univ i)
  have he : Equiv.swap j 0 i = 0 ↔ i = j := by
    rw [← Equiv.eq_symm_apply]
    simp
  simpa only [sq_eq_zero_iff,sub_eq_zero,Function.comp_apply,point,he] using hi

theorem arc_of_zero (hw : Frame w) (he : (fun i => |a i|) = vec u w)
    (hz : u^3*loss w = 0) : OnArc u a := by
  rw [mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at hz
  rcases hz with rfl|hz
  · refine ⟨Equiv.refl _,?_⟩
    rw [he,← point_vec]
    funext i
    simp [vec,row]
  obtain ⟨e,rfl⟩ := frame_zero hw hz
  refine ⟨e,?_⟩
  rw [he,← point_vec]
  rfl

theorem fixed_sum (hm : 2 ≤ m) (he : Even m) (ha : ∑ i,a i^2=1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hs : ∑ i,|a i|=((m:ℝ)+1-u)/scale m u)
    (hp : 2 < p) (hr : p < 3) :
    moment a p ≤ moment (oneSmall m (1-u)) p ∧
    (moment a p = moment (oneSmall m (1-u)) p ↔ OnArc u a) := by
  obtain ⟨w,hw,heq⟩ := frame_at (a:=fun i => |a i|) (by omega)
    (by simpa using ha) hu hs.symm
  have h := all_compare hm he hp hr w hw u hu
  rw [← moment_moduli (a:=a) (congrFun heq)] at h
  have h0 := sub_pos.mpr hp
  have ht := mul_nonneg (pow_nonneg hu.1 3) hw.loss_nn
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h,?_,fun e => e.moment_eq p⟩
  intro he'
  apply arc_of_zero hw heq
  by_contra hn
  have := ht.lt_of_ne (Ne.symm hn)
  linarith only [h,he',show 0 < (p-2)*(u^3*loss w/(40000*(m:ℝ)^2)) by positivity]

theorem fixed_sum_log (hm : 2 ≤ m) (he : Even m) (ha : ∑ i,a i^2=1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hs : ∑ i,|a i|=((m:ℝ)+1-u)/scale m u) :
    entropy a ≤ entropy (oneSmall m (1-u)) ∧
    (entropy a = entropy (oneSmall m (1-u)) ↔ OnArc u a) := by
  obtain ⟨w,hw,heq⟩ := frame_at (a:=fun i => |a i|) (by omega)
    (by simpa using ha) hu hs.symm
  have h := all_compare_log hm he hw hu
  have hd := deriv_moment a
  rw [show moment a = moment (vec u w) from funext (moment_moduli (congrFun heq))] at hd
  rw [← hd.unique (deriv_moment _)] at h
  have ht := mul_nonneg (pow_nonneg hu.1 3) hw.loss_nn
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h,?_,?_⟩
  · intro he'
    apply arc_of_zero hw heq
    by_contra hn
    have := ht.lt_of_ne (Ne.symm hn)
    linarith only [h,he',show 0 < u^3*loss w/(40000*(m:ℝ)^2) by positivity]
  intro e
  have h' := deriv_moment a
  rw [funext e.moment_eq] at h'
  exact h'.unique (deriv_moment _)

end EK.Layer
