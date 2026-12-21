import SmallCaps.InverseMeans

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

def parity (o : Bool) (k : ℕ) : Prop := if o then Odd k else Even k
def ones (k : ℕ) : Vec k := fun _ => 1

theorem parity_cos (ho : parity o k) : cubeCos (ones k) π = sign o := by
  unfold ones
  rw [cubeCos_ones,cos_pi]
  cases o
  · exact (show Even k from ho).neg_one_pow
  exact (show Odd k from ho).neg_one_pow

theorem gap_contact (o : Bool) (hx : osc o x = 0) : gap o x = 0 := by
  rcases eq_or_ne x 0 with h|h
  · rw [h] at hx ⊢
    rw [gap_zero,hx,mul_zero]
  have hp : 0 < denom o x := by
    have := abs_pos.mpr h
    unfold denom
    split <;> positivity
  exact le_antisymm (nonpos_of_mul_nonpos_right ((contact o x).2.trans_eq hx) hp)
    (gap_nonneg _ _)

theorem mean_ones (ho : parity o k) :
    mean o (ones k) = E (fun x : Cube k => |walk x|) := by
  have he : E (fun x => osc o (lin (ones k) x)) = 0 := by
    have hh : 1-sign o*cubeCos (ones k) π = 0 := by
      rw [parity_cos ho,← sq,sign_sq,sub_self]
    rw [cubeCos,← E_const k 1,← E_mul,← E_sub] at hh
    simpa only [osc,mul_comm π] using hh
  have hh := E_zero (fun x => (osc_bound o (lin (ones k) x)).1) he
  unfold mean
  congr 1
  funext x
  have hg := gap_contact o (hh x)
  have hn : sign o ≠ 0 := by cases o <;> norm_num [sign]
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hn)
  simpa only [ones,lin,one_mul,walk] using hp.symm

theorem abs_pivot (l j : ℕ) :
    let x := 2*j-((2*l:ℕ):ℝ)
    |x+1| + |x-1| = 2*|x| + 2*pivot x := by
  dsimp only
  rw [pivot_at]
  push_cast
  rcases lt_trichotomy j l with h|h|h
  · have he : (j:ℝ)+1 ≤ l := by exact_mod_cast h
    rw [if_neg h.ne,abs_of_nonpos (by linarith : 2*(j:ℝ)-2*l+1 ≤ 0),
      abs_of_nonpos (by linarith : 2*(j:ℝ)-2*l-1 ≤ 0),
      abs_of_nonpos (by linarith : 2*(j:ℝ)-2*l ≤ 0)]
    ring
  · subst j; norm_num
  have he : (l:ℝ)+1 ≤ j := by exact_mod_cast h
  rw [if_neg h.ne',abs_of_nonneg (by linarith : 0 ≤ 2*(j:ℝ)-2*l+1),
    abs_of_nonneg (by linarith : 0 ≤ 2*(j:ℝ)-2*l-1),
    abs_of_nonneg (by linarith : 0 ≤ 2*(j:ℝ)-2*l)]
  ring

theorem even_mean (ho : Even k) :
    E (fun x : Cube k => |walk x|) = (k:ℝ)*SmallCaps.u (k+1) := by
  obtain ⟨l,rfl⟩ := ho
  rw [← two_mul]
  let k := 2*l
  have hh : Odd (k+1) := ⟨l,rfl⟩
  have hv : E (fun x : Cube k => pivot (walk x)) = SmallCaps.u (k+1) := by
    simp_rw [walk_eq]
    exact pivot_mean _ (by simp) hh
  have hm := walk_mean hh
  change E (fun x : Cube k => |walk x|) = _
  rw [walk_law _ (fun x => |x|),bin_step,pow_succ] at hm
  rw [walk_law _ pivot] at hv
  rw [walk_law _ (fun x => |x|)]
  have he : bin k (fun x => |x+1| + |x-1|) = 2*bin k (fun x => |x|) + 2*bin k pivot := by
    unfold bin
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only [k]
    rw [abs_pivot l j]
    ring
  rw [he] at hm
  change bin k _ / _ = (k:ℝ)*SmallCaps.u (k+1)
  push_cast at hm
  field_simp at hm hv ⊢
  linarith only [hm,hv]

end SmallCaps.QI

