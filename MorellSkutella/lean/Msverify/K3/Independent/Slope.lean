/- Integer tests in two parameters. Only the second coefficient
   needs a size bound. -/
import Msverify.K3.Independent.Amplify

namespace Msverify.K3.Compress

open Finset

structure Gauge (D b : ℝ) (M s q p : ℤ) : Prop where
  pos : 0 < p
  le : p ≤ q
  weak : ∀ i j : ℤ, -M ≤ j → j ≤ M → 0 ≤ i * D + j * b → 0 ≤ i*q+j*p
  gap : ∀ i j : ℤ, -M ≤ j → j ≤ M → 0 < i * D + j * b → M*s ≤ i*q+j*p

variable {D b : ℝ} {M : ℤ}

def Closed (t : ℝ) (M q p : ℤ) : Prop :=
  ∀ i j : ℤ, -M ≤ j → j ≤ M → 0 ≤ (i : ℝ) + j*t → 0 ≤ i*q+j*p

/-- The greatest lower approximation with denominator at most M. -/
theorem below {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 1 ≤ M) :
    ∃ q p : ℤ, 1 ≤ q ∧ q ≤ M ∧ 0 ≤ p ∧ p ≤ q ∧
      (p : ℝ) / q ≤ t ∧ Closed t M q p := by
  let f (k : ℤ) := (⌊k*t⌋ : ℝ) / k
  obtain ⟨q,hq,best⟩ := exists_max_image (Icc 1 M) f ⟨1,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  obtain ⟨h,h'⟩ := mem_Icc.mp hq
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have lim : f q ≤ t := (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact Int.floor_le _)
  refine ⟨q,⌊q*t⌋,h,h',Int.floor_nonneg.mpr (by positivity),?_,lim,?_⟩
  · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [mul_le_mul_of_nonneg_left ht' pos.le]))
  intro i j hj hj' hold
  change (⌊q*t⌋ : ℝ) / q ≤ t at lim
  have step : 0 ≤ (i:ℝ)+j*((⌊q*t⌋:ℝ)/q) := by
    rcases le_or_gt j 0 with neg|hp
    · have hneg : (j:ℝ) ≤ 0 := by exact_mod_cast neg
      linarith [mul_le_mul_of_nonpos_left lim hneg]
    have jp : (0:ℝ) < j := by exact_mod_cast hp
    have lower : -i ≤ ⌊j*t⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have hle : -(i:ℝ)/j ≤ (⌊q*t⌋:ℝ)/q := by
      apply le_trans _ (best j (mem_Icc.mpr ⟨by omega,hj'⟩))
      apply div_le_div_of_nonneg_right _ jp.le
      exact_mod_cast lower
    linarith [(div_le_iff₀ jp).mp hle]
  field_simp at step
  rw [zero_mul] at step
  exact_mod_cast step

theorem above {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 1 ≤ M) :
    ∃ q p : ℤ, 1 ≤ q ∧ q ≤ M ∧ 0 ≤ p ∧ p ≤ q ∧
      t ≤ (p : ℝ) / q ∧ Closed t M q p := by
  obtain ⟨q,p,h,h',hp,hle,limit,c⟩ := below (t:=1-t) (by linarith) (by linarith) hm
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨q,q-p,h,h',by omega,by omega,?_,?_⟩
  · rw [le_div_iff₀ pos]
    push_cast
    linarith [(div_le_iff₀ pos).mp limit]
  intro i j a b hj
  have w := c (i+j) (-j) (by omega) (by omega) (by push_cast; linarith)
  linarith

theorem normalize (hD : 0 < D) (i j : ℤ) :
    ((i:ℝ)+j*(b/D))*D = i*D+j*b := by field_simp

theorem linear (hb : 0 < b) (hd : b ≤ D) (hm : 1 ≤ M) :
    ∃ q p : ℤ, q ≤ M ∧ Gauge D b M 0 q p := by
  have hD := hb.trans_le hd
  have ht := div_pos hb hD
  obtain ⟨q,p,h,h',_,hle,lim,c⟩ := above ht.le ((div_le_one hD).mpr hd) hm
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have pp := (lt_div_iff₀ pos).mp (ht.trans_le lim)
  rw [zero_mul] at pp
  have ok (i j : ℤ) (a : -M ≤ j) (d : j ≤ M) (l : 0 ≤ i * D + j * b) :
      0 ≤ i*q+j*p := by
    rw [← normalize hD] at l
    exact c i j a d (nonneg_of_mul_nonneg_left l hD)
  refine ⟨q,p,h',by exact_mod_cast pp,hle,ok,?_⟩
  intro i j a d l
  rw [mul_zero]
  exact ok i j a d l.le

theorem interior (hb : 0 < b) (hd : b ≤ D) (hm : 1 ≤ M) :
    ∃ q p : ℤ, q ≤ 2*M ∧ Gauge D b M 0 q p ∧
      ∀ i j : ℤ, -M ≤ j → j ≤ M → 0 < i * D + j * b → 0 < i*q+j*p := by
  have hD := hb.trans_le hd
  have ht := div_pos hb hD
  obtain ⟨q,p,h,h',hp,hle,lim,c⟩ := above ht.le ((div_le_one hD).mpr hd) hm
  obtain ⟨Q,P,H,H',hP,hLe,Lim,C⟩ := below ht.le ((div_le_one hD).mpr hd) hm
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have Pos : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have pp := (lt_div_iff₀ pos).mp (ht.trans_le lim)
  rw [zero_mul] at pp
  have ppos : 0 < p := by exact_mod_cast pp
  have ok (i j : ℤ) (a : -M ≤ j) (d : j ≤ M) (l : 0 ≤ i * D + j * b) :
      0 ≤ i*(q+Q)+j*(p+P) := by
    rw [← normalize hD] at l
    have s := nonneg_of_mul_nonneg_left l hD
    linarith [c i j a d s, C i j a d s]
  refine ⟨q+Q,p+P,by omega,⟨by omega,by omega,ok,?_⟩,?_⟩
  · intro i j a d l
    rw [mul_zero]
    exact ok i j a d l.le
  intro i j a d l
  rw [← normalize hD] at l
  have s := pos_of_mul_pos_left l hD.le
  rcases le_total 0 j with hj|hj
  · have nonneg : (0:ℝ) ≤ j := by exact_mod_cast hj
    have h1 : 0 < (i:ℝ)+j*(p/q) := by linarith [mul_le_mul_of_nonneg_left lim nonneg]
    field_simp at h1
    rw [zero_mul] at h1
    have h2 : 0 < i*q+j*p := by exact_mod_cast h1
    linarith [C i j a d s.le]
  have neg : (j:ℝ) ≤ 0 := by exact_mod_cast hj
  have h1 : 0 < (i:ℝ)+j*(P/Q) := by linarith [mul_le_mul_of_nonpos_left Lim neg]
  field_simp at h1
  rw [zero_mul] at h1
  have h2 : 0 < i*Q+j*P := by exact_mod_cast h1
  linarith [c i j a d s.le]

theorem quadratic (hb : 0 < b) (hd : b ≤ D) (hm : 1 ≤ M) :
    ∃ q p : ℤ, q ≤ 2*M*M ∧ Gauge D b M 1 q p := by
  obtain ⟨q,p,bound,g,good⟩ := interior hb hd hm
  have pos : 0 < M := by omega
  refine ⟨q*M,p*M,mul_le_mul_of_nonneg_right bound pos.le,
    mul_pos g.pos pos,mul_le_mul_of_nonneg_right g.le pos.le,?_,?_⟩
  · intro i j a d h
    linarith [mul_nonneg (g.weak i j a d h) pos.le]
  intro i j a d h
  have hh : 1 ≤ i*q+j*p := good i j a d h
  linarith [mul_le_mul_of_nonneg_right hh pos.le]

end Msverify.K3.Compress
