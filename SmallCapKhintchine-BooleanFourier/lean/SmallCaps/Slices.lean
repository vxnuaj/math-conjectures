import SmallCaps.Hybrid

noncomputable section
namespace SmallCaps
open Finset Real
variable {n : ℕ}

theorem exchange_moment (W S : Cube n → ℝ) (hW : ∀ x, 0 ≤ W x)
    (p : Equiv.Perm (Cube n)) (hi : ∀ x, p (p x) = x) (he : ∀ x, W (p x) = W x)
    (c : ℝ) (hc : ∀ x, (S x - S (p x))^2 ≤ 4*c^2) :
    E (fun x => W x*S x^3*(S x-S (p x))) ≤ 6*c^2 * E (fun x => W x*S x^2) := by
  let f := fun x => W x*S x^3*(S x-S (p x))
  let g := fun x => W x*S x^2
  have h : E (fun x => f x + f (p x)) ≤ 6*c^2 * E (fun x => g x + g (p x)) := by
    rw [← E_mul]
    apply E_le
    intro x
    unfold f g
    rw [hi,he]
    have h1 : 0 ≤ S x ^ 2 + S x*S (p x) + S (p x)^2 := by
      nlinarith [sq_nonneg (S x+S (p x)),sq_nonneg (S x),sq_nonneg (S (p x))]
    have h2 := mul_le_mul_of_nonneg_right (hc x) (mul_nonneg (hW x) h1)
    have h3 := mul_nonneg (mul_nonneg (hW x) (sq_nonneg c)) (sq_nonneg (S x-S (p x)))
    linarith only [h2,h3]
  have hper : ∀ A : Cube n → ℝ, E (fun x => A (p x)) = E A :=
    fun A => by unfold E; rw [Equiv.sum_comp]
  rw [E_add,E_add,hper f,hper g] at h
  change E f ≤ 6*c^2 * E g
  linarith only [h]

def transposition (i j : Fin n) : Equiv.Perm (Cube n) :=
  (Equiv.swap i j).arrowCongr (Equiv.refl Bool)

theorem trans_invol (i j : Fin n) (x : Cube n) :
    transposition i j (transposition i j x) = x := by
  funext k
  change x ((Equiv.swap i j).symm ((Equiv.swap i j).symm k)) = _
  simp

theorem trans_lin (a : Vec n) (i j : Fin n) (x : Cube n) :
    lin a x - lin a (transposition i j x) = (a i - a j)*(X x i - X x j) := by
  rw [lin,lin,← sum_sub_distrib]
  have h : ∀ k, a k * X x k - a k * X (transposition i j x) k =
      (if k = i then a i*(X x i-X x j) else 0) +
      (if k = j then a j*(X x j-X x i) else 0) := by
    intro k
    have hx : X (transposition i j x) k = X x ((Equiv.swap i j) k) := by
      change (if x ((Equiv.swap i j).symm k) then (1:ℝ) else -1) = _
      simp [X]
    rw [hx]
    by_cases e : i = j
    · subst j; simp
    by_cases h1 : k = i
    · subst k; simp [e,mul_sub]
    by_cases h2 : k = j
    · subst k; simp [h1,mul_sub]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [h1,h2]
  simp_rw [h]
  rw [sum_add_distrib]
  simp
  ring

theorem flip_lin (a : Vec n) (i : Fin n) (x : Cube n) :
    lin a x - lin a (flip i x) = 2*a i*X x i := by
  rw [lin,lin,← sum_sub_distrib]
  have h : ∀ k, a k * X x k - a k * X (flip i x) k =
      if k = i then 2*a i*X x i else 0 := by
    intro k
    by_cases h : k = i
    · subst k; rw [X_flip,if_pos rfl]; ring
    · simp [X,flip,h]
  simp [h]

def plain (s : Finset (Fin n)) (x : Cube n) := ∑ i ∈ s, X x i
theorem plain_eq (s : Finset (Fin n)) (x : Cube n) :
    plain s x = lin (part s (fun _ => 1)) x := by simp [lin_part,plain]

theorem exchange_second (W S : Cube n → ℝ) (hW : ∀ x, 0 ≤ W x)
    (p : Equiv.Perm (Cube n)) (hi : ∀ x, p (p x) = x) (he : ∀ x, W (p x) = W x)
    (c : ℝ) (hc : ∀ x, (S x - S (p x))^2 ≤ 4*c^2) :
    E (fun x => W x*S x^1*(S x-S (p x))) ≤ 2*c^2 * E (fun x => W x*S x^0) := by
  let f := fun x => W x*S x^1*(S x-S (p x))
  have h : E (fun x => f x + f (p x)) ≤ 4*c^2 * E W := by
    rw [← E_mul]
    apply E_le
    intro x
    unfold f
    rw [hi,he,pow_one,pow_one]
    linarith only [mul_le_mul_of_nonneg_left (hc x) (hW x)]
  have he' : E (fun x => f (p x)) = E f := by unfold E; rw [Equiv.sum_comp]
  rw [E_add,he'] at h
  simp only [pow_zero,mul_one,pow_one]
  simp only [f,pow_one] at h
  linarith only [h]

theorem weighted_transfer {k l : ℕ} {C : ℝ} (hEven : Even l) (hC : 0 ≤ C)
    (exchange : ∀ (W S : Cube n → ℝ), (∀ x, 0 ≤ W x) →
      ∀ p : Equiv.Perm (Cube n), (∀ x, p (p x) = x) → (∀ x, W (p x) = W x) →
      ∀ c : ℝ, (∀ x, (S x - S (p x))^2 ≤ 4*c^2) →
        E (fun x => W x*S x^k*(S x-S (p x))) ≤ C*c^2 * E (fun x => W x*S x^l))
    (s : Finset (Fin n)) (hs : 0 < s.card)
    (d : Vec n) (hd : ∑ i ∈ s, d i = 0) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    E (fun x => F (plain s x) * (lin d x)^(k+1)) ≤
      C * normSq d * E (fun x => F (plain s x) * (lin d x)^l) := by
  let W := fun x => F (plain s x)
  let S := lin d
  let f := fun x => W x*S x^k
  let b := coeff f
  let V := E fun x => W x*S x^l
  have hp : ∀ x, 0 ≤ W x := fun _ => hF _
  have hv : 0 ≤ V := by
    unfold V E
    exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (hp x) (hEven.pow_nonneg _)) (by positivity)
  have hpair : ∀ i ∈ s, ∀ j ∈ s, (d i-d j)*(b i-b j) ≤ C*(d i-d j)^2*V := by
    intro i hi j hj
    have he : ∀ x, W (transposition i j x) = W x := by
      intro x
      unfold W
      rw [plain_eq,plain_eq]
      congr 1
      apply sub_eq_zero.mp
      rw [← neg_sub,trans_lin]
      simp [part,hi,hj]
    have hD : ∀ x, S x - S (transposition i j x) = (d i-d j)*(X x i-X x j) :=
      trans_lin d i j
    have h := exchange W S hp _ (trans_invol i j) he (d i-d j) (fun x => by
      rw [hD,mul_pow,mul_comm (4:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold X; split <;> split <;> norm_num)
    have he' : E (fun x => W x*S x^k*(S x-S (transposition i j x))) =
        (d i-d j)*(b i-b j) := by
      change _ = _ * (coeff f i - coeff f j)
      unfold coeff
      have he'' : ∀ x, W x*S x^k*(S x-S (transposition i j x)) =
          (d i-d j)*(f x * X x i) + (-(d i-d j))*(f x * X x j) := by
        intro x
        rw [hD]
        unfold f
        ring
      simp only [he'',E_add,E_mul]
      ring
    exact he' ▸ h
  have ht : ∀ i ∈ sᶜ, d i*b i ≤ C*(d i)^2*V := by
    intro i hi
    have he : ∀ x, W (flip i x) = W x := by
      intro x
      unfold W
      rw [plain_eq,plain_eq]
      congr 1
      apply sub_eq_zero.mp
      rw [← neg_sub, flip_lin]
      simp [part, mem_compl.mp hi]
    have hin : ∀ x : Cube n, flip i (flip i x) = x := by
      intro x
      funext j
      by_cases h : j = i <;> simp [flip,h]
    have h := exchange W S hp _ hin he (d i) (fun x => by
      unfold S
      rw [flip_lin, mul_pow, mul_pow, show X x i ^ 2 = 1 by simp [X]]
      norm_num)
    have he' : E (fun x => W x*S x^k*(S x-S (flip i x))) = 2*d i*b i := by
      change _ = 2*d i*coeff f i
      rw [coeff,← E_mul]
      congr 1
      funext x
      unfold f S
      rw [flip_lin]
      ring
    rw [he'] at h
    change 2*d i*b i ≤ C*(d i)^2*V at h
    linarith only [h,mul_nonneg (mul_nonneg hC (sq_nonneg (d i))) hv]
  have hpairs : ∀ g : Vec n, ∑ i ∈ s, ∑ j ∈ s, (d i-d j)*(g i-g j) =
      2*s.card * ∑ i ∈ s, d i*g i := by
    intro g
    simp only [sub_mul, mul_sub,sum_sub_distrib, sum_const,nsmul_eq_mul, ← mul_sum,← sum_mul,
      hd,zero_mul]
    ring
  have ha := sum_le_sum (fun i hi => sum_le_sum (hpair i hi))
  simp only [sq,← sum_mul,← mul_sum,hpairs] at ha
  have ha' : ∑ i ∈ s, d i*b i ≤ C * (∑ i ∈ s, d i ^ 2) * V := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(s.card:ℝ) by positivity)
    simp only [sq]
    linarith only [ha]
  have ht' := sum_le_sum ht
  rw [← sum_mul,← mul_sum] at ht'
  have hf : E (fun x => W x*S x^(k+1)) ≤ C * normSq d * V := by
    have he : E (fun x => W x*S x^(k+1)) = ∑ i, d i * b i := by
      unfold b
      rw [← support_identity]
      congr 1
      funext x
      unfold f S
      rw [pow_succ]
      ring
    rw [he,normSq,← s.sum_add_sum_compl,← s.sum_add_sum_compl (fun i => d i^2)]
    linarith only [ha',ht']
  exact hf

theorem second_weighted (s : Finset (Fin n)) (hs : 0 < s.card)
    (d : Vec n) (hd : ∑ i ∈ s, d i = 0) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    E (fun x => F (plain s x) * (lin d x)^2) ≤
      2 * normSq d * E (fun x => F (plain s x)) := by
  simpa using weighted_transfer (by decide) (by norm_num) exchange_second s hs d hd F hF

theorem fourth_weighted (s : Finset (Fin n)) (hs : 0 < s.card)
    (d : Vec n) (hd : ∑ i ∈ s, d i = 0) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    E (fun x => F (plain s x) * (lin d x)^4) ≤
      12 * normSq d ^ 2 * E (fun x => F (plain s x)) := by
  have h := weighted_transfer (by decide) (by norm_num) exchange_moment s hs d hd F hF
  exact h.trans ((mul_le_mul_of_nonneg_left (second_weighted s hs d hd F hF)
    (by unfold normSq; positivity : 0 ≤ 6 * normSq d)).trans (le_of_eq (by ring)))

end SmallCaps
