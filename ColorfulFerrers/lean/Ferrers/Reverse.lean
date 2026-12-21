import Ferrers.Deficit
open Finset Matrix
noncomputable section
namespace Ferrers
def psi (x : ℝ) := Real.log (1-x) + x + 2*x^2
def rise (x : ℝ) := 1 + 4*x - 1/(1-x)

theorem rise_mono {a b : ℝ} (_ha : 0 ≤ a) (hb : b ≤ 1/2) (le : a ≤ b) : rise a ≤ rise b := by
  have pa : 0 < 1-a := by linarith
  have pb : 0 < 1-b := by linarith
  have h : 0 ≤ 4*(1-a)*(1-b)-1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ 1/2-b by linarith)]
  unfold rise
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr le) h]

theorem psi_rise {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/2) (lt : a < b) :
    rise a * (b-a) ≤ psi b - psi a ∧ psi b - psi a ≤ rise b * (b-a) := by
  have hd (x : ℝ) (hx : x < 1) : HasDerivAt psi (rise x) x := by
    have l := (hasDerivAt_id' x).const_sub 1
    have r := ((hasDerivAt_id' x).pow 2).const_mul 2
    convert (((l.log (sub_pos.mpr hx).ne').add (hasDerivAt_id' x)).add r) using 1 <;> try rfl
    unfold rise
    ring
  obtain ⟨c,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope psi rise lt
    (fun z hz => (hd z (by linarith [hz.2])).continuousAt.continuousWithinAt)
    (fun z hz => hd z (by linarith [hz.2]))
  have d := sub_pos.mpr lt
  rw [← le_div_iff₀ d,← div_le_iff₀ d,← e]
  exact ⟨rise_mono ha (r.le.trans hb) l.le,rise_mono (ha.trans l.le) hb r.le⟩

theorem psi_tangent {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    rise a * (b-a) ≤ psi b - psi a := by
  rcases lt_trichotomy a b with l|e|r
  · exact (psi_rise ha hb' l).1
  · simp [e]
  · linarith only [(psi_rise hb ha' r).2]

variable {m : ℕ}
theorem psi_sum (b z : Fin m → ℝ) (ord : Antitone b)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1/2) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1/2)
    (a : Fin m → Fin m → ℝ) (nn : ∀ i j, 0 ≤ a i j)
    (rows : ∀ i, ∑ j, a i j = 1) (cols : ∀ j, ∑ i, a i j = 1)
    (dom : Dominates (fun i => ∑ j, a i j * z j) b) :
    ∑ i, psi (b i) ≤ ∑ i, psi (z i) := by
  have d := dom (fun i => rise (b i))
    (fun i j h => rise_mono (hb j).1 (hb i).2 (ord h))
    (fun i => (show 0 ≤ rise 0 by norm_num [rise]).trans
      (rise_mono le_rfl (hb i).2 (hb i).1))
  have h (i) : rise (b i) * (∑ j, a i j * z j - b i) ≤ ∑ j, a i j * psi (z j) - psi (b i) := by
    have ineq := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
      (psi_tangent (hb i).1 (hb i).2 (hz j).1 (hz j).2) (nn i j)
    simp only [mul_left_comm (a i _) (rise (b i)),mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
      rows,one_mul] at ineq
    rw [mul_sub]
    exact ineq
  have res := d.trans (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib,sum_comm] at res
  simpa only [← sum_mul,cols,one_mul] using sub_nonneg.mp res


theorem trace_upper {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (h : M.PosSemidef) (h' : (1-M).PosSemidef) :
    (1-M).det * (1 + M.trace) ≤ 1 := by
  obtain ⟨z,_,hz,_,_,_,_,ed,_,et,_⟩ := spectrum_data M h h'
  rw [ed,et]
  suffices ∀ s : Finset X, (∏ i ∈ s, (1-z i)) * (1 + ∑ i ∈ s, z i) ≤ 1 from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,mul_comm (1-z i),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun j _ => sub_nonneg.mpr (hz j).2)) ih
    have nn := sum_nonneg (s := s) (fun j _ => (hz j).1)
    nlinarith only [mul_nonneg (hz i).1 nn,sq_nonneg (z i)]

theorem moment_reverse {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : M.PosSemidef) (h' : (1-M).PosSemidef) (h2 : (1-(2:ℝ) • M).PosSemidef)
    (b : Fin n → ℝ) (ord : Antitone b) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1/2)
    (total : M.trace = ∑ i, b i) (dom : Dominates (fun i => M i i) b) :
    Real.exp (-2*((M*M).trace - ∑ i, b i ^ 2)) ≤ (1-M).det / (∏ i, (1-b i)) := by
  have pb (i) : 0 < 1-b i := by linarith [(hb i).2]
  have hp : 0 < ∏ i, (1-b i) := prod_pos fun i _ => pb i
  obtain ⟨z,a,hz,nn,rows,cols,d,ed,et,tr,hz'⟩ := spectrum_data M h h'
  have z' (i) : 0 ≤ z i ∧ z i ≤ 1/2 := ⟨(hz i).1,hz' h2 i⟩
  have pz (i) : 0 < 1-z i := by linarith [(z' i).2]
  have pos := prod_pos (s := univ) fun i _ => pz i
  simp only [d] at dom
  have l := psi_sum b z ord hb z' a nn rows cols dom
  simp only [psi,sum_add_distrib,← mul_sum] at l
  rw [ed,et,← Real.log_le_log_iff (Real.exp_pos _) (div_pos pos hp),Real.log_exp,
    Real.log_div pos.ne' hp.ne',Real.log_prod (fun i _ => (pz i).ne'),
    Real.log_prod (fun i _ => (pb i).ne')]
  linarith only [l,tr,total]
end Ferrers
