import Extension.Layer
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : Law V)

theorem deleted_proj (h : full w) (g : J → Point V) (c : Law.Code g) (i : I) :
    ∑ j, wt w (g j) / w.p i (g j i) ≤ 1 := by
  let f : J × V i → Point V := fun x => update (g x.1) i x.2
  have hf : Injective f := by
    rintro ⟨j,a⟩ ⟨l,b⟩ e
    have ab : a = b := by simpa [f] using congrFun e i
    have jl : j = l := c i (by
      funext k;simpa [f,k.property,Law.line] using congrFun e k.val)
    rw [ab,jl]
  have e (j) (a) : wt w (f (j,a)) = wt w (g j) / w.p i (g j i) * w.p i a := by
    unfold wt f
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun k => w.p k (g j k)) (mem_univ i)]
    simp only [update_self,mul_div_cancel_left₀ _ (w.pos _ _).ne',mul_comm (w.p i a)]
    congr 1
    exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
  calc
    _ = ∑ x, wt w (f x) := by simp only [Fintype.sum_prod_type,e,← mul_sum,h i,mul_one]
    _ = ∑ x ∈ univ.image f, wt w x := (sum_image hf.injOn).symm
    _ ≤ ∑ x, wt w x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => wt_nn _ _
    _ = 1 := sum_wt w h

theorem packing (h : full w) (g : J → Point V) (c : Law.Code g) :
    (∑ j, wt w (g j))^(Fintype.card I + 1) ≤ ∑ j, wt w (g j)^2 := by
  let v := fun j => wt w (g j)
  let a := ∑ j, v j
  have hv (j) : 0 < v j := prod_pos fun _ _ => w.pos _ _
  by_cases ha : 0 < a
  swap
  · have az : a = 0 := le_antisymm (le_of_not_gt ha) (sum_nonneg fun j _ => (hv j).le)
    change a ^ (_+1) ≤ _
    rw [az,zero_pow (by omega)]
    exact sum_nonneg fun j _ => sq_nonneg _
  have l (i) : ∑ j, v j * Real.log (a / w.p i (g j i)) ≤ 0 := by
    calc
      _ ≤ ∑ j, (a * (v j / w.p i (g j i)) - v j) := by
        refine sum_le_sum fun j _ => ?_
        apply (mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos ha (w.pos _ _))) (hv j).le).trans_eq
        ring
      _ ≤ 0 := by
        rw [sum_sub_distrib,← mul_sum,sub_nonpos]
        exact mul_le_of_le_one_right ha.le (deleted_proj w h g c i)
  let b := a ^ Fintype.card I
  have hb : 0 < b := pow_pos ha _
  have lg (j) : ∑ i, Real.log (a / w.p i (g j i)) = -Real.log (v j / b) := by
    rw [← Real.log_prod (fun i _ => (div_pos ha (w.pos i (g j i))).ne'),prod_div_distrib,
      prod_const,card_univ]
    change Real.log (b / v j) = _
    rw [Real.log_div hb.ne' (hv j).ne',Real.log_div (hv j).ne' hb.ne']
    ring
  have bound := sum_nonpos (s := univ) (fun i _ => l i)
  rw [sum_comm] at bound
  simp only [← mul_sum,lg,mul_neg,sum_neg_distrib,neg_nonpos] at bound
  have e : 0 ≤ ∑ j, (v j^2 / b - v j) := by
    refine bound.trans (sum_le_sum fun j _ => ?_)
    apply (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hv j) hb)) (hv j).le).trans_eq
    ring
  rw [sum_sub_distrib,← sum_div,sub_nonneg,le_div_iff₀ hb] at e
  rw [pow_succ',show ∑ j, wt w (g j) = a from rfl]
  exact e
end Ferrers.Stab
