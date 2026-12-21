import SmallCaps.GridHarmonics

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}

theorem parity_of_sign {l : ℤ} (h : (-1:ℝ)^l = QI.sign o) : color o l := by
  cases o
  · change Even l
    by_contra hn
    rw [(Int.not_even_iff_odd.mp hn).neg_one_zpow] at h
    norm_num [QI.sign] at h
  change Odd l
  by_contra hn
  rw [(Int.not_odd_iff_even.mp hn).neg_one_zpow] at h
  norm_num [QI.sign] at h

theorem nonnegative {l : ℤ} (hc : color o l) (hl : 0 ≤ l) :
    Law (magnitude o l) |(l:ℝ)| ∧ Law (sine o l) (polarity l) := by
  have h : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  rw [abs_of_nonneg h]
  cases o
  · obtain ⟨j,hj⟩ := (show Even l from hc)
    have he : (l:ℝ) = 2*(j.toNat:ℝ) := by exact_mod_cast (show l = 2*(j.toNat:ℤ) by omega)
    rw [he]
    refine ⟨even_mag _,?_⟩
    cases j.toNat with
    | zero => exact (constant 0).congr (fun _ _ => by simp [sine]) (by simp [polarity])
    | succ k =>
      rw [Nat.cast_succ,polarity,if_pos (by positivity)]
      exact even_sine k
  obtain ⟨j,hj⟩ := (show Odd l from hc)
  have he : (l:ℝ) = 2*(j.toNat:ℝ)+1 := by exact_mod_cast (show l=2*(j.toNat:ℤ)+1 by omega)
  rw [he,polarity,if_pos (by positivity)]
  exact ⟨odd_mag _,odd_sine _⟩

theorem integral_integer {l : ℤ} (hc : color o l) :
    Law (magnitude o l) |(l:ℝ)| ∧ Law (sine o l) (polarity l) := by
  rcases le_or_gt 0 l with h|h
  · exact nonnegative hc h
  have he : color o (-l) := by cases o <;> simpa [color] using hc
  obtain ⟨hm,hs⟩ := nonnegative he (by omega)
  have hh : (l:ℝ)<0 := by exact_mod_cast h
  exact ⟨hm.congr (fun t _ => by simp [magnitude]) (by simp),
    (hs.mul (-1)).congr (fun t _ => by simp [sine,neg_div]) (by
      rw [Int.cast_neg,polarity,if_pos (by linarith),polarity,if_neg (by linarith),if_pos hh]
      norm_num)⟩

def row (p : Fin n → ℤ) : Vec n := fun i => p i

theorem integral_value (hp : phaseParity o p) (x : Cube n) :
    ∃ l : ℤ, lin (row p) x = (l:ℝ) ∧ color o l := by
  obtain ⟨l,hl,h⟩ := QI.dev_lin hp (fun _ => 0) 0 x
  refine ⟨l,?_,parity_of_sign h⟩
  simpa [QI.dev,lin,row,neg_mul,sum_neg_distrib] using hl

theorem row_magnitude (hp : phaseParity o p) :
    Law (fun t => (1-tilt o t*cubeCos (row p) t)/sin t^2) (moment (row p)) := by
  have h (x : Cube n) :
      Law (magnitude o (lin (row p) x)) |lin (row p) x| := by
    obtain ⟨l,hl,hc⟩ := integral_value hp x
    rw [hl]
    exact (integral_integer hc).1
  apply (Law.cube _ _ h).congr _ rfl
  intro t _
  simp only [magnitude,cubeCos,div_eq_mul_inv]
  rw [← E_mul,← E_const n 1,← E_sub]
  simp [E,← sum_mul,div_mul_eq_mul_div]


theorem atom_zero {l : ℤ} (he : Even l) :
    Law (fun t => cos ((l:ℝ)*t)) (if (l:ℝ)=0 then 1 else 0) := by
  obtain ⟨j,rfl⟩ := he
  by_cases hj : j=0
  · simpa [hj] using constant 1
  have h : ((j+j:ℤ):ℝ) ≠ 0 := by exact_mod_cast (show j+j ≠ 0 by omega)
  rw [if_neg h,Int.cast_add,← two_mul]
  exact integer_cos j hj

theorem atom (hp : phaseParity false p) (F : Cube n → ℝ) :
    Law (fun t => E (fun x => cos (lin (row p) x*t)*F x))
      (E (fun x => if lin (row p) x=0 then F x else 0)) := by
  apply Law.cube (fun x t => cos (lin (row p) x*t)*F x) _
  intro x
  obtain ⟨l,hl,hc⟩ := integral_value hp x
  rw [hl]
  exact ((atom_zero hc).mul (F x)).congr (fun _ _ => mul_comm _ _) (by split <;> ring)

theorem polarity_row (hp : phaseParity o p) (F : Cube n → ℝ) :
    Law (fun t => tilt (!o) t*(E (fun x => sin (lin (row p) x*t)*F x))/sin t)
      (E (fun x => polarity (lin (row p) x)*F x)) := by
  have h (x : Cube n) :
      Law (fun t => F x*sine o (lin (row p) x) t) (polarity (lin (row p) x)*F x) := by
    obtain ⟨l,hl,hc⟩ := integral_value hp x
    rw [hl]
    exact ((integral_integer hc).2.mul (F x)).congr (fun _ _ => rfl) (mul_comm _ _)
  apply (Law.cube _ _ h).congr _ rfl
  intro t _
  rw [← E_mul,div_eq_inv_mul,← E_mul]
  congr 1
  funext x
  unfold sine
  ring

end SmallCaps.Grid

