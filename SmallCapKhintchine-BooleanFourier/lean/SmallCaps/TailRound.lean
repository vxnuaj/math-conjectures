import SmallCaps.TailOptimize

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

/-! Rounding above a real level. The starting parameter c can also
be chosen to fit a prescribed order of dimension. -/

theorem crossing (F : ℕ → ℝ) (h0 : F 0 ≤ 0)
    (k : ℕ) (hk : 0 < F k) (hstep : ∀ i : ℕ, i < k → F (i+1) - F i ≤ b) :
    ∃ i ≤ k, 0 < F i ∧ F i ≤ b := by
  have he : ∃ i, 0 < F i := ⟨k,hk⟩
  have hi := Nat.find_spec he
  have hj := Nat.find_min' he hk
  have hz : Nat.find he ≠ 0 := by intro h; rw [h] at hi; exact hi.not_ge h0
  obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hm := Nat.find_min he (show j < Nat.find he by omega)
  rw [hj'] at hi hj
  exact ⟨j+1,hj,hi,by linarith only [le_of_not_gt hm,hstep j hj]⟩

theorem cross_parabola (ht : 1000 ≤ t) {J M z : ℝ} (hl : M*t^2 ≤ 4*J)
    (hu : 4*J ≤ M*t^2+4) (hz : -t^2 ≤ 2*J^2-t^2*z) (hz' : 2*J^2-t^2*z ≤ 0) :
    ∃ i : ℕ, (i:ℝ) ≤ t+1 ∧
      0 < 2*(J+i)^2 - t^2*(z+M*i) ∧ 2*(J+i)^2 - t^2*(z+M*i) ≤ 8*t := by
  let F := fun i : ℕ => 2*(J+i)^2-t^2*(z+M*i)
  have ht' : 0 < t := by linarith only [ht]
  have hh : 0 < F ⌈t⌉₊ := by
    unfold F
    linarith only [hz,pow_le_pow_left₀ ht'.le (Nat.le_ceil t) 2,
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) ⌈t⌉₊),
      pow_pos ht' 2]
  have hstep (i : ℕ) (hi : i < ⌈t⌉₊) : F (i+1)-F i ≤ 8*t := by
    have hi' : (i:ℝ) < ⌈t⌉₊ := by exact_mod_cast hi
    unfold F
    push_cast
    linarith only [hi',Nat.ceil_lt_add_one ht'.le,hu,ht]
  obtain ⟨i,hi,hi'⟩ := crossing F (by simpa only [F,Nat.cast_zero,mul_zero,add_zero] using hz')
    ⌈t⌉₊ hh hstep
  exact ⟨i,(Nat.cast_le.mpr hi).trans (Nat.ceil_lt_add_one ht'.le).le,hi'⟩

theorem rounding (ht : 1000 ≤ t) {c : ℝ} (hc : 0 ≤ c) :
    ∃ j N : ℕ, t^4*c ≤ j ∧ (j:ℝ) ≤ t^4*c+t^2 ∧
      0 < 2*(j:ℝ)^2-t^2*N ∧ 2*(j:ℝ)^2-t^2*N ≤ 8*t := by
  have ht' : 0 < t := by linarith only [ht]
  let m := ⌈4*t^2*c⌉₊
  let k := ⌈t^2*m/4⌉₊
  let l := ⌊2*(k:ℝ)^2/t^2⌋₊
  have hm : 4*t^2*c ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < 4*t^2*c+1 := Nat.ceil_lt_add_one (by positivity)
  have hk : t^2*m/4 ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < t^2*m/4+1 := Nat.ceil_lt_add_one (by positivity)
  have hl : (l:ℝ) ≤ 2*(k:ℝ)^2/t^2 := Nat.floor_le (by positivity)
  have hl' : 2*(k:ℝ)^2/t^2 < (l:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity)] at hl'
  obtain ⟨i,hi,h₁,h₂⟩ := cross_parabola ht (J := (k:ℝ)) (M := (m:ℝ)) (z := (l:ℝ)+1)
    (by linarith only [hk]) (by linarith only [hk']) (by linarith only [hl]) (by linarith only [hl'])
  refine ⟨k+i,l+1+m*i,?_,?_,?_,?_⟩ <;> push_cast
  · linarith only [hk,mul_le_mul_of_nonneg_left hm (sq_nonneg t),Nat.cast_nonneg (α := ℝ) i]
  · linarith only [hi,hk',mul_le_mul_of_nonneg_left hm'.le (sq_nonneg t),
      show t+2 ≤ t^2/2 by nlinarith only [ht],sq_nonneg t]
  · exact h₁
  exact h₂

theorem flat_align {N j : ℕ} (hn : 0 < n) (he : n = 2*N) :
    aligned (equalRow n) (2*j/√(n:ℝ)) (1/√n) := by
  intro x
  have hl : lin (equalRow n) x = 1/√(n:ℝ) * walk x := by
    simp only [lin,walk,equalRow,mul_sum]
  obtain ⟨l,hx⟩ := block_parity univ (fun _ => 1) x
  rw [← walk_eq,Finset.card_univ,Fintype.card_fin] at hx
  have hp : 0 < √(n:ℝ) := by positivity
  rw [hl,hx,show (1/√(n:ℝ)*(2*l-n)-2*j/√(n:ℝ))/(2*(1/√(n:ℝ))) =
    (l:ℝ)-N-j by field_simp; rw [show (n:ℝ)=2*N by exact_mod_cast he]; ring,
    numerator_sub,numerator_sub,numerator_nat]

end SmallCaps.GV

