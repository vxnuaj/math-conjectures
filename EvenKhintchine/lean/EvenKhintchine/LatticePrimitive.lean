import EvenKhintchine.LatticeError

/-! The integral identity on each side of a nonzero lattice point. -/
noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory
variable {k q t a b : ℝ}

def v0 (a t : ℝ) := t/12-t^3/6+a*t^4/12
def v1 (a t : ℝ) := 1/12-t^2/2+a*t^3/3
def v2 (a t : ℝ) := -t+a*t^2
def v3 (a t : ℝ) := -1+2*a*t

private theorem jet (a t : ℝ) :
    HasDerivAt (v0 a) (v1 a t) t ∧ HasDerivAt (v1 a) (v2 a t) t ∧
      HasDerivAt (v2 a) (v3 a t) t ∧ HasDerivAt (v3 a) (2*a) t := by
  have h := hasDerivAt_id' t
  refine ⟨?_,?_,?_,?_⟩
  · convert! ((h.div_const 12).sub ((h.pow 3).div_const 6)).add
      (((h.pow 4).const_mul a).div_const 12) using 1
    unfold v1;norm_num;ring
  · convert! (((h.pow 2).div_const 2).const_sub (1/12)).add
      (((h.pow 3).const_mul a).div_const 3) using 1
    unfold v2;norm_num;ring
  · convert! h.neg.add ((h.pow 2).const_mul a) using 1
    unfold v3;norm_num;ring
  · simpa only [mul_one] using! (h.const_mul (2*a)).const_add (-1)

def antideriv (k q a t : ℝ) :=
  (q-1)*(k+t)^(q-2)*v0 a t - (k+t)^(q-1)*v1 a t + (k+t)^q/q*v2 a t -
    (k+t)^(q+1)/(q*(q+1))*v3 a t + (k+t)^(q+2)/(q*(q+1)*(q+2))*(2*a)

private theorem shifted_pow (h : 0 < k+t) (p : ℝ) :
    HasDerivAt (fun s => (k+s)^p) (p*(k+t)^(p-1)) t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).const_add k).rpow_const (p:=p) (.inl h.ne')

theorem antideriv_slope (h : 0 < k+t) (hq : 0 < q) (a : ℝ) :
    HasDerivAt (antideriv k q a) ((1-q)*(2-q)*(v0 a t*(k+t)^(q-3))) t := by
  obtain ⟨j0,j1,j2,j3⟩ := jet a t
  have h0 := ((shifted_pow h (q-2)).const_mul (q-1)).mul j0
  have h1 := (shifted_pow h (q-1)).mul j1
  have h2 : HasDerivAt (fun x => (k+x)^q/q) ((k+t)^(q-1)) t := by
    convert! (shifted_pow h q).div_const q using 1
    field_simp
  have h3 : HasDerivAt (fun x => (k+x)^(q+1)/(q*(q+1))) ((k+t)^q/q) t := by
    convert! (shifted_pow h (q+1)).div_const (q*(q+1)) using 1
    rw [add_sub_cancel_right];field_simp
  have h4 : HasDerivAt (fun x => (k+x)^(q+2)/(q*(q+1)*(q+2))) ((k+t)^(q+1)/(q*(q+1))) t := by
    convert! (shifted_pow h (q+2)).div_const (q*(q+1)*(q+2)) using 1
    rw [show q+2-1=q+1 by ring];field_simp
  convert! (((h0.sub h1).add (h2.mul j2)).sub (h3.mul j3)).add (h4.mul_const (2*a)) using 1
  rw [show q-2-1=q-3 by ring,show q-1-1=q-2 by ring]
  ring

theorem antideriv_int (hk : 2 ≤ k) (hq : 0 < q) {x y : ℝ} (hxy : x ≤ y)
    (hx : -1 ≤ x) (hy : y ≤ 1) (ha : ∀ t ∈ Icc x y, v0 a t = V t) :
    (∫ t in x..y, (1-q)*(2-q)*(V t*(k+t)^(q-3))) = antideriv k q a y - antideriv k q a x := by
  have hi := (cell_int (rem_cont hk q) hx hy hxy).const_mul ((1-q)*(2-q))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  rw [uIcc_of_le hxy] at ht
  rw [← ha t ht]
  exact antideriv_slope (cell_pos hk (Icc_subset_Icc hx hy ht)) hq a

theorem R_explicit (hk : 2 ≤ k) (hq : 0 < q) :
    R q k = ((k+1)^(q-1)-(k-1)^(q-1))/12 -
      ((k+1)^(q+1)-(k-1)^(q+1))/(q*(q+1)) +
      2*((k+1)^(q+2)+(k-1)^(q+2)-2*k^(q+2))/(q*(q+1)*(q+2)) := by
  have hi {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :=
    (cell_int (rem_cont hk q) ha hb hab).const_mul ((1-q)*(2-q))
  rw [R,remainder,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi (a:=-1) (b:=0) le_rfl (by norm_num) (by norm_num))
      (hi (b:=1) (by norm_num) le_rfl (by norm_num)),
    antideriv_int hk hq (a:=-1) (by norm_num) le_rfl (by norm_num) (by
      intro t ht;rw [v0,V,abs_of_nonpos ht.2];ring),
    antideriv_int hk hq (a:=1) (by norm_num) (by norm_num) le_rfl (by
      intro t ht;rw [v0,V,abs_of_nonneg ht.1];ring)]
  norm_num [antideriv,v0,v1,v2,v3,← sub_eq_add_neg]
  ring

end EK.Lattice
