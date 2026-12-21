import SmallCaps.BoundaryCube

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def stepSq (d : ℝ) := max (d/2) (-d/4)
def pick (d : ℝ) : ℕ := if 0 ≤ d then 0 else 1
def orient (d : ℝ) : ℝ := if 0 ≤ d then 1 else -1
def driftRate (d : ℝ) : ℝ := if 0 ≤ d then 2 else -4
def tiedCost (o : Bool) (x d : ℝ) : ℝ :=
  if o then 2*x*stepSq d else 4*x*√(stepSq d)/√2

theorem stepSq_nn (x : ℝ) : 0 ≤ stepSq x :=
  (le_total 0 x).elim (fun h => le_max_of_le_left (by linarith))
    (fun h => le_max_of_le_right (by linarith))

theorem stepShift (x : ℝ) : driftRate x*stepSq x=x := by
  unfold driftRate stepSq
  split
  · rw [max_eq_left (by linarith)]; ring
  rw [max_eq_right (by linarith)]; ring

theorem rate_abs (x : ℝ) : 2 ≤ |driftRate x| := by unfold driftRate; split <;> norm_num

def lengthPair (k : ℕ) (d : ℝ) := k-2*pick d
def pair (k : ℕ) (d : ℝ) : Fin (lengthPair k d+2) → ℕ :=
  Fin.cons (pick d) (Fin.cons (pick d) (fun _ => 1))
def duo (k : ℕ) (d : ℝ) : Vec (lengthPair k d+2) :=
  Fin.cons (1/√2) (Fin.cons (orient d/√2) (fun _ => 0))

theorem pair_size (hk : 2 ≤ k) (x : ℝ) : size (pair k x)=k := by
  simp [size,pair,Fin.sum_univ_succ]
  simp [lengthPair,pick]
  split <;> omega

theorem pair_excess (k : ℕ) (x : ℝ) : H (pair k x)=0 := by
  simp [H,excess,pair,Fin.sum_univ_succ,charge,pick]

theorem pair_parity (hk : 2 ≤ k) (hp : QI.parity o k) (x : ℝ) :
    phaseParity o (lift (pair k x)) := by
  have hh : ∑ i, lift (pair k x) i=(k:ℤ) := by
    simp [pair,lift,Fin.sum_univ_succ]
    simp [lengthPair,pick]
    split <;> omega
  rw [phaseParity,hh]
  cases o
  · exact (Int.even_coe_nat _).mpr hp
  exact (Int.odd_coe_nat _).mpr hp

theorem duo_unit (k : ℕ) (x : ℝ) : normSq (duo k x)=1 := by
  simp [normSq,duo,Fin.sum_univ_succ,div_pow,sq_sqrt,orient]
  norm_num

theorem duo_perp (k : ℕ) (x : ℝ) : QI.orth (coeffs (pair k x)) (duo k x) := by
  simp [QI.orth,coeffs,pair,duo,Fin.sum_univ_succ,pick,orient]
  split <;> norm_num
  ring

theorem duo_moment (k : ℕ) (x : ℝ) : moment (duo k x)=1/√2 := by
  have hh (y : Cube (lengthPair k x+2)) : lin (duo k x) y^2 = √2*|lin (duo k x) y| := by
    have he : lin (duo k x) y=(X y 0+orient x*X y (Fin.succ 0))/√2 := by
      simp [lin,duo,Fin.sum_univ_succ]
      ring
    have hf : X y 0+orient x*X y (Fin.succ 0)=0 ∨
        X y 0+orient x*X y (Fin.succ 0)=2 ∨ X y 0+orient x*X y (Fin.succ 0)= -2 := by
      unfold X orient
      split_ifs <;> norm_num
    rw [he,div_pow,sq_sqrt (by norm_num),abs_div,abs_of_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)),
      mul_div_cancel₀ _ (by positivity)]
    rcases hf with h|h|h <;> rw [h] <;> norm_num
  have hm := mean_square (duo k x)
  simp_rw [hh,E_mul,duo_unit] at hm
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hm)

theorem duo_four (k : ℕ) (x a : ℝ) :
    fourth (addRow (pair k x) a (duo k x))=(size (pair k x):ℝ)+(2-driftRate x)*a^2+a^4/2 := by
  simp [fourth,addRow,coeffs,pair,duo,size,Fin.sum_univ_succ,orient,driftRate,pick]
  have he : √(2:ℝ)^4 = 4 := by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by norm_num)]; norm_num
  split <;> norm_num <;> field_simp <;> ring_nf <;> norm_num [he]
  ring

end SmallCaps.Grid

