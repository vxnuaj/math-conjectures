import EvenKhintchine.LocalLimit

noncomputable section
namespace EK.Transition
open Real MeasureTheory Finset
variable {m j : ℕ} {p : ℝ}

def stretch (m j : ℕ) := √(↑(m+j:ℕ):ℝ)/√m

theorem stretch_sq (hm : 0 < m) (j : ℕ) :
    (m:ℝ)*stretch m j^2 = ↑(m+j:ℕ) := by
  rw [stretch,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp

theorem stretch_range (hm : 32 ≤ m) (hj : j ≤ 2) :
    0 ≤ stretch m j - 1 ∧ stretch m j - 1 ≤ 4/↑(m+j:ℕ) ∧
      |stretch m j - 1| ≤ 1/16 := by
  have hm' : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have hs : 1 ≤ stretch m j := by
    rw [stretch,one_le_div (by positivity)]
    exact sqrt_le_sqrt (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hh : (m:ℝ)*(stretch m j - 1) ≤ j := by
    have h := stretch_sq (by omega : 0 < m) j
    rw [Nat.cast_add] at h
    linarith only [h,mul_le_mul_of_nonneg_left (show stretch m j ≤ stretch m j ^ 2 by
      nlinarith) (Nat.cast_nonneg (α:=ℝ) m)]
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  refine ⟨sub_nonneg.mpr hs,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),Nat.cast_add]
    nlinarith
  · nlinarith

def droppedD (m j : ℕ) : Fin (m+j) → ℝ :=
  Fin.append (fun _ : Fin m => stretch m j - 1) (fun _ : Fin j => -1)

private theorem dropped_bal (hm : 0 < m) (j : ℕ) :
    (∑ i, droppedD m j i) = -(mass (droppedD m j) + (0:ℝ)^2)/2 := by
  simp only [mass,droppedD,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := stretch_sq hm j
  rw [Nat.cast_add] at h
  linarith only [h]

def dropped (m j : ℕ) : Pattern (m+j) :=
  if hm : 0 < m then ⟨droppedD m j,0,dropped_bal hm j⟩ else blank _

theorem dropped_P (hm : 0 < m) (j : ℕ) (u : ℝ) :
    (dropped m j).P u = cos (stretch m j * u)^m := by
  simp only [Pattern.P,dropped,dif_pos hm,droppedD,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    prod_const,card_univ,Fintype.card_fin]
  simp

theorem dropped_model (hm : 0 < m) (j : ℕ) : (dropped m j).model (flat m) := by
  refine ⟨flat_unit hm, fun x => ?_⟩
  rw [dropped_P hm]
  simp only [cf,flat,prod_const,card_univ,Fintype.card_fin,stretch]
  ring_nf

theorem dropped_C (hm : 0 < m) (j : ℕ) :
    (dropped m j).C = (j:ℝ) + (j:ℝ)^2/m := by
  rw [← Pattern.fourth]
  simp only [dropped,dif_pos hm,droppedD,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_sub_cancel]
  have h := congrArg (fun x : ℝ => x^2) (stretch_sq hm j)
  push_cast at *
  field_simp
  linarith only [h]

theorem dropped_bounds (hm : 32 ≤ m) (hj : j ≤ 2) :
    (dropped m j).w ≤ 4 ∧ |(dropped m j).C| ≤ 4 := by
  have hm' : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have h : 0 < m := by omega
  have hC : |(dropped m j).C| ≤ 4 := by
    rw [dropped_C h,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+(j:ℝ)^2/m),← le_sub_iff_add_le',
      div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨le_trans ?_ (le_trans (le_abs_self _) hC),hC⟩
  have hh (i : Fin (m+j)) : -1 ≤ droppedD m j i := by
    cases i using Fin.addCases with
    | left i => rw [droppedD,Fin.append_left];linarith [(stretch_range hm hj).1]
    | right i => rw [droppedD,Fin.append_right]
  simpa [dropped,h,Pattern.C,Pattern.w] using mass_le_quartic (droppedD m j) hh

def delConst := 20000 + 100*budget
theorem delConst_pos : 0 < delConst := by unfold delConst;linarith [budget_nn]

theorem dropped_tail (hm : 32 ≤ m) (he : Even m) (hj : j ≤ 2) (hp : p ∈ Set.Icc (2:ℝ) 3) :
    |(dropped m j).excess 0 p| ≤ delConst/↑(m+j:ℕ) := by
  have h : 0 < m := by omega
  have hf : (dropped m j).P = power m (stretch m j) := by
    ext x;rw [dropped_P h,power,he.pow_abs]
  let N := (m+j:ℕ)
  have hn : 0 < (N:ℝ) := by unfold N;positivity
  let B := outer N 0 p (power N 1)
  have hB : |B| ≤ budget := (packed_unit (by unfold N;omega : 0 < N)).outer_le _ hp.1
  obtain ⟨hl,hu,ht⟩ := stretch_range hm hj
  let d := stretch m j-1
  have hh := outer_power_approx (by unfold N;omega : 8 ≤ N) (by unfold N;omega)
    (by unfold N;omega : m ≤ N) ht hp (Nat.zero_le 1)
  have h1 : |p * B * d| ≤ 12 * budget / (N:ℝ) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_pos (by linarith [hp.1] : 0 < p)]
    exact (mul_le_mul (mul_le_mul hp.2 hB (abs_nonneg _) (by norm_num)) hu hl
      (mul_nonneg (by norm_num) budget_nn)).trans_eq (by unfold N;ring)
  have h2 : d^2 ≤ 1/(N:ℝ) := by
    have h3 : d ≤ 1/16 := le_trans (le_abs_self _) ht
    have h4 : d ≤ 4/(N:ℝ) := hu
    have h5 : 0 ≤ d := hl
    rw [show (4:ℝ)/N = 4*(1/N) by ring] at h4
    linarith only [mul_le_mul_of_nonneg_right h3 h5,h4,one_div_pos.mpr hn]
  have he' : (N:ℝ)-m ≤ 2 := by unfold N;push_cast;linarith [show (j:ℝ) ≤ 2 by exact_mod_cast hj]
  rw [Pattern.excess,hf,abs_sub_comm]
  refine (abs_sub_le _ (B+p*B*d) _).trans ?_
  change |outer N 0 p (power m (stretch m j)) - (B+p*B*d)| + |B+p*B*d-B| ≤ delConst/(N:ℝ)
  rw [add_sub_cancel_left]
  have ha : (8*((N:ℝ)-m)/N)*budget ≤ 16*budget/N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_right he' budget_nn]) hn.le
  have hb := mul_le_mul_of_nonneg_left h2 (by linarith [budget_nn] : 0 ≤ 1152+9*budget)
  dsimp only at hh
  change |_ - (B+p*B*d)| ≤ _ + (1152+9*budget)*d^2 at hh
  unfold delConst
  have hn' : 0 ≤ budget/N := div_nonneg budget_nn hn.le
  simp only [div_eq_mul_inv] at hh ha hb h1 hn' ⊢
  linarith only [hh,ha,hb,h1,hn',inv_pos.mpr hn]
end EK.Transition
