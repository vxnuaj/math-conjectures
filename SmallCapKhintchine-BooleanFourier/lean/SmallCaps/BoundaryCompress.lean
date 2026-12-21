import SmallCaps.BoundaryDual

/-! Strip zero-charge entries, preserving linear response. The first moment
does not increase, even in the presence of an arbitrary constant shift. -/
noncomputable section
namespace SmallCaps.Grid
open Real Finset
variable {n : ℕ} {β : Fin n → ℕ} {v w : Vec n}

def shifted (w : Vec n) (t : ℝ) := E fun x => |t+lin w x|

theorem shifted_cons (w : Vec n) (t a : ℝ) :
    shifted (Fin.cons a w) t = (shifted w (t+a)+shifted w (t-a))/2 := by
  have ht (x : Cube n) :
      t+lin (Fin.cons a w) (prepend true x) = (t+a)+lin w x := by
    simp [lin,Fin.sum_univ_succ,X,prepend,add_assoc]
  have hf (x : Cube n) :
      t+lin (Fin.cons a w) (prepend false x) = (t-a)+lin w x := by
    simp [lin,Fin.sum_univ_succ,X,prepend,sub_eq_add_neg,add_assoc]
  rw [shifted,E_prepend]
  simp_rw [ht,hf]
  rw [shifted,shifted,← E_add,E,E,← sum_div]
  ring

theorem shifted_mono (w : Vec n) (t a : ℝ) :
    2*shifted w t ≤ shifted w (t+a)+shifted w (t-a) := by
  rw [shifted,shifted,shifted,← E_mul,← E_add]
  apply E_le
  intro x
  have he := abs_add_le (t+a+lin w x) (t-a+lin w x)
  rw [show t+a+lin w x+(t-a+lin w x)=2*(t+lin w x) by ring,abs_mul,abs_of_pos
    (show (0:ℝ)<2 by norm_num)] at he
  exact he

theorem strip (β : Fin n → ℕ) (w : Vec n) :
    ∃ (m : ℕ) (γ : Fin m → ℕ) (v : Vec m),
      (∀ i, 2 ≤ γ i) ∧ H γ = H β ∧ linearTerm γ v = linearTerm β w ∧
      normSq v ≤ normSq w ∧ ∀ t, shifted v t ≤ shifted w t := by
  induction n with
  | zero => exact ⟨_,β,w,fun i => Fin.elim0 i,rfl,rfl,le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨j,β,rfl⟩ : ∃ j : ℕ, ∃ β' : Fin n → ℕ, β = Fin.cons j β' := by
      exact ⟨_,_,(Fin.cons_self_tail β).symm⟩
    obtain ⟨a,w,rfl⟩ : ∃ a : ℝ, ∃ w' : Vec n, w = Fin.cons a w' := by
      exact ⟨_,_,(Fin.cons_self_tail w).symm⟩
    obtain ⟨m,γ,v,hg,hH,hL,hN,hM⟩ := ih β w
    rcases le_or_gt 2 j with hj|hj
    · refine ⟨m+1,Fin.cons j γ,Fin.cons a v,?_,?_,?_,?_,?_⟩
      · simp [Fin.forall_fin_succ,hj,hg]
      · simpa [H,excess,Fin.sum_univ_succ] using congrArg (charge j+·) hH
      · simpa [linearTerm,Fin.sum_univ_succ] using hL
      · simpa [normSq,Fin.sum_univ_succ] using add_le_add_right hN (a^2)
      intro t
      rw [shifted_cons,shifted_cons]
      exact div_le_div_of_nonneg_right (add_le_add (hM _) (hM _)) (by norm_num)
    refine ⟨m,γ,v,hg,?_,?_,?_,?_⟩
    · rw [hH]
      interval_cases j <;> simp [H,excess,Fin.sum_univ_succ,charge]
    · rw [hL]
      interval_cases j <;> simp [linearTerm,Fin.sum_univ_succ]
    · apply hN.trans
      simpa [normSq,Fin.sum_univ_succ] using (show normSq w ≤ a^2+normSq w from le_add_of_nonneg_left (sq_nonneg a))
    intro t
    rw [shifted_cons]
    linarith only [hM t,shifted_mono w t a]

theorem label_bound (β : Fin n → ℕ) (hg : ∀ i, 2 ≤ β i) :
    12*n ≤ H β ∧ ∀ i, (β i:ℝ) ≤ H β := by
  constructor
  · have ht := sum_le_sum (s:=univ) (fun i _ => (lever_bounds (hg i)).1)
    simpa [H,excess,mul_comm] using ht
  intro i
  have hi : (2:ℝ) ≤ β i := by exact_mod_cast hg i
  have hb := (lever_bounds (hg i)).2
  apply le_trans _ (single_le_sum (f:=fun j => charge (β j)) (fun _ _ => charge_nn _) (mem_univ i))
  rw [charge]
  unfold leverage at hb
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (β i:ℝ) by positivity),hi]

end SmallCaps.Grid
