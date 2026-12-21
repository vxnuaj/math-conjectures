import SmallCaps.Gaussian

noncomputable section
namespace SmallCaps
open Finset Real
variable {n m : ℕ} {a : Vec n} {s : Finset (Fin n)}

/-- Scale invariant, signed form of eventual stop-loss. The threshold
may be lowered from |d| to c only in the excess over |d|. -/
def Stop (Λ : ℝ) : Prop :=
  ∀ {n : ℕ} (a : Vec n) (r c d : ℝ), normSq a = r^2 → 0 < r →
    Λ*r ≤ c → c ≤ |d| →
    E (fun x => |d + lin a x|) <
      |d| + r*(2*φ (c/r)) - c*(1-response (c/r))

def part (s : Finset (Fin n)) (a : Vec n) (i : Fin n) := if i ∈ s then a i else 0

theorem lin_part (s : Finset (Fin n)) (a : Vec n) (x : Cube n) :
    lin (part s a) x = ∑ i ∈ s, a i * X x i := by
  simp [lin,part,ite_mul,sum_ite_mem]

def join (s : Finset (Fin n)) (x y : Cube n) : Cube n :=
  fun i => if i ∈ s then x i else y i

def exchange (s : Finset (Fin n)) : Equiv.Perm (Cube n × Cube n) where
  toFun xy := (join s xy.1 xy.2, join s xy.2 xy.1)
  invFun xy := (join s xy.1 xy.2, join s xy.2 xy.1)
  left_inv xy := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [join,hi]
  right_inv xy := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [join,hi]

theorem split_E (a : Vec n) (s : Finset (Fin n)) :
    moment a = E (fun x => E (fun y => |lin (part s a) x + lin (part sᶜ a) y|)) := by
  have h := Equiv.sum_comp (exchange s) (fun xy => |lin a xy.1|)
  have e : ∀ x y, lin a (join s x y) = lin (part s a) x + lin (part sᶜ a) y := by
    intro x y
    rw [lin_part,lin_part,lin,← s.sum_add_sum_compl]
    congr 1
    · apply sum_congr rfl; intro i hi; simp [X,join,hi]
    · apply sum_congr rfl; intro i hi; simp [X,join,mem_compl.mp hi]
  simp only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk, e, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum] at h
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat] at h
  unfold moment E
  rw [← sum_div,h]
  field_simp

theorem block_base {b : ℝ} (hc : ∀ i ∈ s, |a i| ≤ b) (hs : s.card = m)
    (ho : Odd m) (x : Cube n) :
    (b - (m*b-mass s a)) * |block s a x| ≤ sg (block s a x) * lin (part s a) x := by
  have h1 : |b * block s a x - lin (part s a) x| ≤ m*b-mass s a := by
    rw [block,lin_part,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have he : (m:ℝ)*b - mass s a = ∑ i ∈ s, (b - |a i|) := by
      simp [sum_sub_distrib,hs,mass]
    rw [he]
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc,← sub_mul,abs_mul]
    have hx : |X x i| = 1 := by unfold X; split <;> simp
    rw [hx,mul_one]
    unfold sg
    specialize hc i hi
    split
    · rename_i ha
      rw [abs_of_nonneg ha] at hc ⊢
      rw [mul_one,abs_of_nonneg (sub_nonneg.mpr hc)]
    · rename_i ha
      rw [abs_of_neg (lt_of_not_ge ha)] at hc ⊢
      rw [abs_of_nonpos (by linarith)]
      linarith
  have h2 := block_gap (hs.symm ▸ ho) a x
  have hp := mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans h1)
  have h3 := mul_le_of_le_one_left (abs_nonneg (b * block s a x - lin (part s a) x))
    (sg_bound (block s a x))
  rw [← abs_mul] at h3
  have h4 := (le_abs_self _).trans (h3.trans h1)
  rw [mul_sub,mul_left_comm,sg_mul] at h4
  linarith only [hp,h4]

theorem tail_sq (s : Finset (Fin n)) (a : Vec n) :
    normSq (part sᶜ a) = tail a s ^ 2 := by
  unfold tail
  rw [sq_sqrt (by positivity)]
  simp only [normSq,part,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_mem,univ_inter]

def excess (m : ℕ) (b r : ℝ) :=
  r * R m (b/r) - b * (m*u m - corr m (b/r))

theorem compare_block {Λ b r : ℝ} (hΛ : 1 ≤ Λ) (hstop : Stop Λ)
    (ho : Odd m) (hs : s.card = m) (hc : ∀ i ∈ s, |a i| ≤ b)
    (hr : 0 < r) (he : tail a s = r) (hw : Λ ≤ (b - (m*b-mass s a))/r) :
    moment a < mass s a * u m + excess m (b - (m*b-mass s a)) r := by
  let d := b - (m*b-mass s a)
  have hd : Λ*r ≤ d := (le_div_iff₀ hr).mp hw
  have hp : 0 < d := (mul_pos (by linarith : 0 < Λ) hr).trans_le hd
  let F := fun w => r*(2*φ (d/r*w)) - d*|w| * (1-response (d/r*|w|))
  have hF : E (fun x => F (block s a x)) = excess m d r := by
    rw [block_law,hs,← walk_law]
    have he' : ∀ w, F w = r*(2*φ (d/r*w)) + (-d) * (|w| + (-1)*(|w| * response (d/r*|w|))) :=
      fun w => by unfold F; ring
    simp only [he',E_add,E_mul,walk_mean ho,excess,R,corr]
    ring
  rw [split_E a s]
  change _ < mass s a * u m + excess m d r
  rw [← hF, ← block_correlation a hs ho, ← E_add]
  have hp' : E (fun x => sg (block s a x) * lin a x) =
      E (fun x => sg (block s a x) * lin (part s a) x) := by
    rw [support_identity a (fun x => sg (block s a x)),
      support_identity (part s a) (fun x => sg (block s a x))]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [part,hi]
    · simp [part,hi,majority_coeff a hs ho]
  rw [E_add,hp',← E_add]
  unfold E
  apply div_lt_div_of_pos_right _ (by positivity)
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro x _
  have h1 : Λ*r ≤ d*|block s a x| :=
    hd.trans (le_mul_of_one_le_right hp.le (block_gap (hs.symm ▸ ho) a x))
  have h2 := block_base hc hs ho x
  have h3 : sg (block s a x) * lin (part s a) x = |lin (part s a) x| := by
    have ha : 0 ≤ sg (block s a x) * lin (part s a) x :=
      (mul_pos (by linarith : 0 < Λ) hr).le.trans (h1.trans h2)
    unfold sg at *
    split at ha <;> rename_i hh
    · rw [if_pos hh,one_mul,abs_of_nonneg (by linarith)]
    · rw [if_neg hh,neg_one_mul,abs_of_nonpos (by linarith)]
  rw [h3] at h2 ⊢
  have hz := hstop (part sᶜ a) r _ _ ((tail_sq s a).trans (by rw [he])) hr h1 h2
  have he'' : φ (d/r * |block s a x|) = φ (d/r * block s a x) := by simp [φ,mul_pow]
  rw [mul_div_right_comm,he'',add_sub_assoc] at hz
  exact hz


theorem probe_at {Λ x : ℝ} (hΛ : 1 ≤ Λ) (hstop : Stop Λ)
    (ho : Odd m) (hs : s.card = m) (hr : 0 < tail a s)
    (hx : Λ ≤ x) :
    moment (probe a s x) < R m x + x * corr m x := by
  have hp : 0 < x := lt_of_lt_of_le (by linarith) hx
  have hc : ∀ i ∈ s, |probe a s x i| = x := by
    intro i hi
    rw [probe,if_pos hi,abs_mul,abs_of_pos hp]
    unfold sg
    split <;> simp
  have hm : mass s (probe a s x) = m*x := by
    rw [mass, sum_congr rfl hc, sum_const,nsmul_eq_mul,hs]
  have ht : tail (probe a s x) s = 1 := by
    have hn : ∑ i ∈ sᶜ, (probe a s x i)^2 = 1 := by
      have e : ∑ i ∈ sᶜ, (probe a s x i)^2 = (∑ i ∈ sᶜ, a i ^ 2) / tail a s ^ 2 := by
        rw [sum_div]
        apply sum_congr rfl
        intro i hi
        rw [probe, if_neg (mem_compl.mp hi), div_pow]
      rw [e,div_eq_iff (sq_pos_of_pos hr).ne',one_mul,tail,sq_sqrt (by positivity)]
    rw [tail,hn,sqrt_one]
  have h := compare_block hΛ hstop ho hs (fun i hi => (hc i hi).le) zero_lt_one ht
    (by simpa only [hm,sub_self,sub_zero,div_one] using hx)
  simp only [hm,sub_self,sub_zero,excess,div_one,one_mul] at h
  linarith only [h]

theorem probe_compare {Λ x : ℝ} (hΛ : 1 ≤ Λ) (hstop : Stop Λ)
    (ho : Odd m) (hs : s.card = m) (hr : 0 < tail a s)
    (hx : Λ ≤ x) (he : corr m x = mass s a) :
    moment (probe a s x) < R m x + x * mass s a := by
  rw [← he]
  exact probe_at hΛ hstop ho hs hr hx

end SmallCaps
