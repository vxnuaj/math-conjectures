import SmallCaps.GridProfiles

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

def spike (k j : ℕ) : Fin (k+1) → ℕ := Fin.cons j (fun _ => 1)
def axis (k : ℕ) : Vec (k+1) := Fin.cons 1 (fun _ => 0)

theorem spike_size (k j : ℕ) : size (spike k j) = j^2+k := by
  simp [size,spike,Fin.sum_univ_succ]

theorem spike_H (k j : ℕ) : H (spike k j) = charge j := by
  simp [H,excess,spike,Fin.sum_univ_succ,charge]

theorem spike_par (hp : QI.parity o k) (he : Even j) :
    phaseParity o (lift (spike k j)) := by
  have hh : ∑ i, lift (spike k j) i = (j:ℤ)+k := by
    simp [spike,lift,Fin.sum_univ_succ]
  have hj := (Int.even_coe_nat j).mpr he
  rw [phaseParity,hh]
  cases o
  · exact hj.add ((Int.even_coe_nat k).mpr hp)
  exact hj.add_odd ((Int.odd_coe_nat k).mpr hp)

theorem axis_norm (k : ℕ) : normSq (axis k) = 1 := by simp [normSq,axis,Fin.sum_univ_succ]

theorem axis_moment (k : ℕ) : moment (axis k) = 1 := by
  have hh (x : Cube (k+1)) : |lin (axis k) x| = 1 := by
    simp [lin,axis,Fin.sum_univ_succ,X]
    split <;> norm_num
  simp_rw [moment,hh,E_const]

theorem axis_orth (k : ℕ) : QI.orth (coeffs (spike k 0)) (axis k) := by
  simp [QI.orth,coeffs,spike,axis,Fin.sum_univ_succ]

theorem spike_flat (k : ℕ) : theta (spike k 0) = 0 := by simp [theta,spike_H,charge]

theorem spike_abs (ha : 0 ≤ a) (k : ℕ) :
    unitRow (spike k 0) a (axis k)=(fun i => |unitRow (spike k 0) a (axis k) i|) := by
  ext i
  have hr : 0 ≤ radius (spike k 0) a := by unfold radius; positivity
  have hw : 0 ≤ axis k i := by cases i using Fin.cases <;> simp [axis]
  exact (abs_of_nonneg (by rw [unitRow,addRow,coeffs]; positivity)).symm

theorem axis_chart (o : Bool) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hl : Tendsto t atTop (𝓝 0)) :
    Chart o (fun j => unitRow (spike (QI.widths o j) 0) (t j) (axis (QI.widths o j)))
      (fun j => spike (QI.widths o j) 0) t (fun j => axis (QI.widths o j)) atTop where
  grow := by simpa [spike_size] using QI.widths_tend o
  load := Eventually.of_forall fun _ => by rw [spike_flat]; exact zero_le_one
  unit := Eventually.of_forall fun _ => (axis_norm _).le
  ortho := Eventually.of_forall fun _ => axis_orth _
  parity := Eventually.of_forall fun j => spike_par (QI.widths_parity o j) Even.zero
  light := by simp [spike_flat]
  small := hl
  nn := Eventually.of_forall ht
  length := Eventually.of_forall fun _ => Or.inr (axis_norm _)
  eq := Eventually.of_forall fun i => spike_abs (ht i) _

theorem upper_attained (o : Bool) : Attained o (upper o) := by
  let t := fun j : ℕ => (1:ℝ)/(j+1)
  have hp (j) : 0 < t j := by unfold t; positivity
  apply attained (axis_chart o (fun j => (hp j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · filter_upwards with i
    cases o <;> simp [scale,spike_flat,QI.power] <;> positivity
  · have he (k : ℕ) : rebate o (spike k 0) = 0 := by simp [rebate,spike_H,charge]
    simp [he]
  filter_upwards with i
  cases o <;> simp [lead,scale,upper,QI.power,spike_flat,axis_moment]

end SmallCaps.Grid

