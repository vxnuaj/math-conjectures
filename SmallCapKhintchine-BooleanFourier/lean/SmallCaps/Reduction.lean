import SmallCaps.Cube

noncomputable section
open Finset Real
namespace SmallCaps
variable {n m k : ℕ} {a : Vec n} {s : Finset (Fin n)} {f : Cube n → ℝ}

/-- A local fourth moment test. The last field is a bound on a nonnegative
quartic average. No bound on the first absolute moment is included. -/
structure Test (a : Vec n) (s : Finset (Fin n)) (k : ℕ) (h : ℝ) : Prop where
  card : s.card = k
  odd : Odd k
  hh : 0 < h
  fourth : E (fun x => cost h (block s a x) (lin a x)) ≤
    (M k - mass s a * u k) / 2

theorem tested {h : ℝ} (ht : Test a s k h) (hf : bounded f) :
    2 * E (fun x => f x * lin a x) +
      h * E (fun x => |f x - sg (block s a x)|) ≤ M k + mass s a * u k := by
  have l := local_stability (S := lin a) ht.hh (block_gap (ht.card.symm ▸ ht.odd) a) hf
  linarith only [l, block_correlation a ht.card ht.odd, ht.fourth]

def cutoff (m : ℕ) := (2 * M (m+2) - M m) / u m

/-- Uniform localization task for both problems, in a common cap. -/
def Locate (m : ℕ) : Prop :=
  ∀ {n : ℕ} (a : Vec n), normSq a = 1 → cap a (u m / M (m+2)) →
    M (m+2) ≤ moment a →
    ∃ (s : Finset (Fin n)) (k : ℕ) (h : ℝ), Test a s k h ∧
      (k = m ∨ m+2 ≤ k)

theorem separate (hl : Locate m) (hd : Decrease m)
    (ha : normSq a = 1) (hc : cap a (u m / M (m+2)))
    (hf : bounded f) (hp : M (m+2) ≤ E (fun x => f x * lin a x)) :
    (flat (m+2) a ∧ majority (m+2) f ∧ E (fun x => f x * lin a x) = M (m+2)) ∨
    ∃ s : Finset (Fin n), s.card = m ∧ cutoff m ≤ mass s a := by
  have hh := support_le a hf
  rw [← support_identity] at hh
  obtain ⟨s,k,h,ht,he⟩ := hl a ha hc (hp.trans hh)
  have l := tested ht hf
  have hz : 0 ≤ E (fun x => |f x - sg (block s a x)|) := by
    unfold E
    positivity
  have hmul := mul_nonneg ht.hh.le hz
  rcases he with rfl|he
  · right
    refine ⟨s, ht.card, (div_le_iff₀ (u_pos ht.odd.pos)).mpr ?_⟩
    linarith only [l, hp, hmul]
  have ha' : mass s a ≤ √(k:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← ht.card]
    exact active_norm _ ha
  have hu : mass s a * u k ≤ M k := mul_le_mul_of_nonneg_right ha' (u_pos ht.odd.pos).le
  obtain ⟨hd',hd''⟩ := hd k ht.odd he
  have ek := hd'' (by linarith only [l,hp,hmul,hu])
  have em : mass s a = √(k:ℝ) := by
    apply mul_right_cancel₀ (u_pos ht.odd.pos).ne'
    change mass s a * u k = M k
    linarith only [l,hp,hmul,hu,hd']
  have heq := flat_of_mass ha ht.card (Nat.cast_pos.mpr ht.odd.pos) em
  have hflat : flat (m+2) a := ⟨s, ht.card.trans ek, by rw [← ek]; exact heq⟩
  left
  refine ⟨hflat, ⟨a,hflat,?_⟩,by linarith only [l,hp,hmul,hu,hd']⟩
  have hm : h * E (fun x => |f x - sg (block s a x)|) = 0 := by
    linarith only [l,hp,hmul,hu,hd']
  have he' := E_zero (fun x => abs_nonneg (f x - sg (block s a x)))
    ((mul_eq_zero.mp hm).resolve_left ht.hh.ne')
  intro x
  rw [lin_flat (Nat.cast_pos.mpr ht.odd.pos) heq]
  exact sub_eq_zero.mp (abs_eq_zero.mp (he' x))

/-- The direction of the coefficient vector recovers its original block mass. -/
theorem scale_mass (s : Finset (Fin n)) (hw : 0 < W f) :
    mass s (coeff f) = mass s (direction f) * √(W f) := by
  simp only [mass, direction, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← sum_div]
  rw [div_mul_cancel₀ _ (Real.sqrt_pos_of_pos hw).ne']

def tail (a : Vec n) (s : Finset (Fin n)) := √(∑ i ∈ sᶜ, a i ^ 2)
def probe (a : Vec n) (s : Finset (Fin n)) (t : ℝ) : Vec n :=
  fun i => if i ∈ s then t * sg (a i) else a i / tail a s

theorem probe_le (s : Finset (Fin n)) (t : ℝ) (hf : bounded f) :
    tail (coeff f) s + t * mass s (coeff f) ≤ moment (probe (coeff f) s t) := by
  apply le_trans _ (support_le _ hf)
  rw [← s.sum_add_sum_compl, add_comm]
  apply le_of_eq
  congr 1
  · unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [probe, if_pos hi, mul_assoc, sg_mul]
  · have he : ∑ i ∈ sᶜ, probe (coeff f) s t i * coeff f i =
        (∑ i ∈ sᶜ, coeff f i ^ 2) / tail (coeff f) s := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      rw [probe, if_neg (mem_compl.mp hi), div_mul_eq_mul_div, sq]
    rw [he]
    unfold tail
    generalize hx : (∑ i ∈ sᶜ, coeff f i ^ 2) = z
    have hz : 0 ≤ z := by rw [← hx]; positivity
    rcases hz.eq_or_lt with h|h
    · simp [← h]
    · symm
      rw [div_eq_iff (Real.sqrt_pos_of_pos h).ne', ← sq, Real.sq_sqrt hz]

end SmallCaps
