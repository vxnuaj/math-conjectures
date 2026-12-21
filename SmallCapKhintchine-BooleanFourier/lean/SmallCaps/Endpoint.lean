import SmallCaps.Geometry
import SmallCaps.WalkBounds

noncomputable section
namespace SmallCaps
open Real Finset
variable {n m : ℕ} {a : Vec n} {B r : ℝ}

def fourth (a : Vec n) := ∑ i, a i ^ 4
def normalizedError (y : ℝ) := 4 * (y / √(2 / Real.pi) - 1)

/-- Uniform upper endpoint with necessary phase condition after reflection. The scale r is π/v in the paper. -/
def PositiveEndpoint : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    (∀ {n : ℕ} (a : Vec n), normSq a = 1 → fourth a ≤ δ →
      normalizedError (moment a) ≤ (1+ε)*fourth a ∧
      ((1-δ)*fourth a ≤ normalizedError (moment a) →
        ∃ r : ℝ, 0 < r ∧ fourth a ≤ (1+ε)*r^2 ∧
          ∃ p : Fin n → ℤ, Odd (∑ i, p i) ∧
            (∑ i, (|a i| - r*p i)^2) ≤ ε*r^2))

theorem odd_lower {k : ℕ} (ho : Odd k) : 1/(k:ℝ) ≤ normalizedError (M k) := by
  have h := (walk_enclosure ho).1
  rw [mul_comm] at h
  have h' := (le_div_iff₀ (by positivity : 0 < √(2/Real.pi))).mpr h
  unfold lowWalk at h'
  unfold normalizedError
  rw [show (1:ℝ) / 4 / k = (1/k)/4 by ring] at h'
  linarith only [h']

theorem fourth_cap (ha : normSq a = 1) (hc : cap a B) : fourth a ≤ B^2 := by
  calc
    _ ≤ ∑ i, (a i)^2 * B^2 := by
      apply sum_le_sum
      intro i _
      rw [show a i ^ 4 = (a i)^2 * (a i)^2 by ring]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hc i).trans (le_abs_self _))) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,show ∑ i, a i ^ 2 = 1 from ha,one_mul]

theorem round_block (hc : cap a B) (hr : 0 < r) (hb : B^2 ≤ 2*r^2)
    (p : Fin n → ℤ) (ho : Odd (∑ i, p i))
    (hd : (∑ i, (|a i| - r*p i)^2) ≤ 1/1000000*r^2) :
    ∃ s h, Near a s h := by
  have hb' : B ≤ 3*r/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb,sq_nonneg r]
  have hi (i : Fin n) : |(|a i| - r*p i)| ≤ r/4 := by
    rw [← abs_of_pos (by positivity : 0 < r/4),← sq_le_sq]
    have h := single_le_sum (s := univ) (f := fun i => (|a i| - r*p i)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    linarith only [h,hd,sq_nonneg r]
  have hp (i : Fin n) : p i = 0 ∨ p i = 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hi i)
    have h1 : (-1:ℝ) < p i := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hu,abs_nonneg (a i),hr]
    have h2 : (p i:ℝ) < 2 := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hl,hb',hc i,hr]
    have : -1 < p i := by exact_mod_cast h1
    have : p i < 2 := by exact_mod_cast h2
    omega
  let s := univ.filter (fun i => p i = 1)
  have he (i : Fin n) : p i = if i ∈ s then 1 else 0 := by
    rcases hp i with h|h <;> simp [s,h]
  have hs : Odd s.card := by
    have hh : ∑ i, p i = (s.card : ℤ) := by
      conv_lhs => arg 2; ext i; rw [he i]
      simp
    rw [hh] at ho
    exact_mod_cast ho
  have hk : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.pos
  let h := mass s a / s.card
  have hm : mass s a = s.card*h := (mul_div_cancel₀ _ hk.ne').symm
  have hh : r/2 ≤ h := by
    apply le_of_mul_le_mul_left _ hk
    rw [← hm]
    unfold mass
    have hj : ∀ i ∈ s, r/2 ≤ |a i| := by
      intro i his
      have hl := (abs_le.mp (hi i)).1
      rw [he i,if_pos his] at hl
      push_cast at hl
      linarith
    simpa using sum_le_sum hj
  refine ⟨s,h,hs,by linarith,hm,?_⟩
  have hd' : normSq (remainder a s r) ≤ 1/1000000*r^2 := by
    convert hd using 1
    unfold normSq
    apply sum_congr rfl
    intro i _
    rw [he i]
    simp [remainder]
  have hbest : normSq (remainder a s h) ≤ normSq (remainder a s r) := by
    simp only [normSq,remainder,sub_sq,sq_abs,mul_ite,mul_zero,ite_pow,
      zero_pow (by decide : 2 ≠ 0),sum_add_distrib,sum_sub_distrib,sum_ite_mem,
      univ_inter,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
    unfold mass at hm
    rw [hm]
    linarith only [mul_nonneg hk.le (sq_nonneg (r-h))]
  linarith only [hd',hbest,sq_nonneg r,pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hh 2]

theorem cap_asymptotic (ho : Odd m) {ε : ℝ} (he : 3 ≤ ε*m) :
    (u m / M (m+2))^2 ≤ (1+ε)/((m:ℝ)+2) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast ho.pos
  have hm' : 0 < (m:ℝ) := by linarith
  have hu := u_pos ho.pos
  have heq : (u m / M (m+2))^2 = ((m:ℝ)+1)^2 / ((m+2:ℝ)*m^2) := by
    rw [div_pow,← V,V_formula]
    push_cast
    have hp := u_pos (show 0 < m+2 by omega)
    field_simp
    have h := congrArg (fun x : ℝ => x^2) (u_step ho)
    linarith only [h]
  rw [heq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hm'.le,hm]

theorem rigidity_of_endpoint (h : PositiveEndpoint) : Rigidity := by
  obtain ⟨δ,hd,hpeak⟩ := h (1/1000000) (by norm_num)
  let ε := min (δ/2) (1/100)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have he' : ε ≤ 1/100 := min_le_right _ _
  have he'' : ε ≤ δ/2 := min_le_left _ _
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (max (3/ε) (2/δ))
  refine ⟨m₀,?_⟩
  intro m hm ho n a ha hc hv
  have hm' := hm₀.le.trans (show (m₀:ℝ) ≤ m by exact_mod_cast hm)
  obtain ⟨h1,h2⟩ := max_le_iff.mp hm'
  have hB := cap_asymptotic ho (by rw [mul_comm]; exact (div_le_iff₀ he).mp h1 : 3 ≤ ε*m)
  let b := (u m / M (m+2))^2
  have hq : fourth a ≤ b := fourth_cap ha hc
  have hn : 0 < (m:ℝ)+2 := by positivity
  have hb : b ≤ δ := by
    refine hB.trans ((div_le_iff₀ hn).mpr ?_)
    linarith only [(div_le_iff₀ hd).mp h2,he',hd]
  have hom : Odd (m+2) := by obtain ⟨l,rfl⟩ := ho; exact ⟨l+1,by omega⟩
  have hl := odd_lower hom
  push_cast at hl
  have hL : (1-2*ε)*b ≤ normalizedError (moment a) := by
    apply le_trans _ (hl.trans (show normalizedError (M (m+2)) ≤ normalizedError (moment a) by
      unfold normalizedError
      gcongr))
    apply le_trans (mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ 1-2*ε))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hn.le
  obtain ⟨hu,hi⟩ := hpeak a ha (hq.trans hb)
  have hq0 : 0 ≤ fourth a := by unfold fourth; positivity
  have hb0 := hq0.trans hq
  have hδ : (1-δ)*fourth a ≤ normalizedError (moment a) := by
    apply le_trans _ hL
    gcongr <;> linarith
  obtain ⟨r,hr,hr',p,hp,hd'⟩ := hi hδ
  have hb' : b ≤ 2*r^2 := by
    linarith only [hL,hu,hr',sq_nonneg r,mul_le_mul_of_nonneg_right he' hb0]
  exact round_block hc hr hb' p hp hd'

end SmallCaps
